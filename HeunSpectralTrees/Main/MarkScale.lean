module

public import HeunSpectralTrees.Main.MarkFibre
public import HeunSpectralTrees.Selection.JointScale
import Mathlib.Tactic.FieldSimp

/-! # Translation and complex scaling preserve marked ratios -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Energy Set Filter Topology Complex MeasureTheory
variable {k : ℕ} {p : Marked k} {a b : ℂ} {γ δ ε : ℝ → ℂ} {s : ℝ}

def imageRay (a b : ℂ) (γ : ℝ → ℂ) : ℝ → ℂ := fun r => a+b*γ r

theorem imageRay_angle {t : ℂ} (hb : b ≠ 0) (a : ℂ) (hs : Starts γ t s) :
    Starts (imageRay a b γ) (a+b*t) (s+b.arg) := by
  unfold Starts
  rw [phase_add,phase_arg hb]
  refine (hs.mul_const (unitDirection b)).congr' (Eventually.of_forall fun r => ?_)
  dsimp only [imageRay]
  rw [add_sub_add_left_eq_sub,← mul_sub,unitDirection_mul,mul_comm]

theorem imageRay_moment (a b t : ℂ) (γ : ℝ → ℂ) :
    rayMoment (imageRay a b γ) (a+b*t) = b⁻¹ * rayMoment γ t := by
  rw [rayMoment,rayMoment,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  dsimp only [imageRay]
  rw [add_sub_add_left_eq_sub,← mul_sub,one_div,one_div,mul_inv]

theorem imageRay_ratio (hb : b ≠ 0) (a t : ℂ) (γ δ ε : ℝ → ℂ) :
    periodRatio (imageRay a b γ) (imageRay a b δ) (imageRay a b ε) (a+b*t) =
      periodRatio γ δ ε t := by
  rw [periodRatio,periodRatio,imageRay_moment,imageRay_moment,imageRay_moment,
    ← mul_sub,← mul_sub,mul_div_mul_left _ _ (inv_ne_zero hb)]

theorem LongTriple.image {t : ℂ} (hb : b ≠ 0) (a : ℂ) (h : LongTriple k t γ δ ε) :
    LongTriple k (a+b*t) (imageRay a b γ) (imageRay a b δ) (imageRay a b ε) := by
  obtain ⟨x,y,z,hx,hy,hz,h₁,h₂,h₃,hh⟩ := h
  refine ⟨_,_,_,imageRay_angle hb a hx,imageRay_angle hb a hy,imageRay_angle hb a hz,
    by linarith,by linarith,by linarith,?_⟩
  rwa [add_sub_add_right_eq_sub]

theorem similar_periods (hk : 0 < k) (hr : RegularMark p)
    (hb : b ≠ 0) (a : ℂ) : periodSet p ⊆ periodSet (similar a b p) := by
  rintro _ ⟨γ,δ,ε,hγ,hδ,hε,hL,rfl⟩
  exact ⟨_,_,_,similar_ray hγ hk hr.1 hb a,similar_ray hδ hk hr.1 hb a,
    similar_ray hε hk hr.1 hb a,hL.image hb a,imageRay_ratio hb a _ _ _ _⟩

theorem scale_periods (hk : 2 ≤ k) {X : Fin (k+1) → ℂ} (hx : divisorProduct X ≠ 0)
    (hb : b ≠ 0) : periodSet (X,(0:ℂ)) ⊆ periodSet (b • X,0) := by
  have hr : RegularMark (X,(0:ℂ)) :=
    ⟨regular_multiplicity hk (divisor_ne_zero.mp hx).2,divisor_nonroot hx⟩
  have h := similar_periods (by omega) hr hb 0
  have e : similar 0 b (X,(0:ℂ)) = (b • X,0) := by
    apply Prod.ext
    · funext j
      simp [similar]
    · simp [similar]
  rwa [e] at h

end HeunSpectralTrees.Transfer
