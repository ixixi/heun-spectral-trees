module

public import HeunSpectralTrees.Main.CornerAngle
import Mathlib.Tactic.Linarith

/-! # The side test agrees with the next counterclockwise terminal direction -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real
variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {i j l : LocalRay k Q t}
    {F : LocalRay k Q t → ℂ → ℂ}

def Consecutive (i j : LocalRay k Q t) : Prop :=
  i ≠ j ∧ ∀ l, l ≠ i → l ≠ j → exitAngle i j < exitAngle i l

variable (hk : 3 ≤ k) (hf : FullOrientation k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (ht : Q.eval t ≠ 0)

include hk hd hQ hm

theorem angle_bound (hij : i ≠ j) : exitAngle i j ∈ Ioo 0 (2*π) := by
  have hk' : 0 < k := by omega
  exact gapAngle_bounds (i.property.terminal_directions hk' hd hQ hm).1
    (j.property.terminal_directions hk' hd hQ hm).1
    (fun h ↦ hij (Subtype.ext (i.property.eq_of_terminal j.property hk' hd hQ hm h)))

theorem exitAngle_inj (i : LocalRay k Q t) : Function.Injective (exitAngle i) := by
  have hk' : 0 < k := by omega
  have hu (v : LocalRay k Q t) := (v.property.terminal_directions hk' hd hQ hm).1
  exact fun j l h ↦ Subtype.ext (j.property.eq_of_terminal l.property hk' hd hQ hm
    (gapAngle_injective (hu i) (hu j) (hu l) h))

include ht hf

theorem corner_order (hv : ∀ i, HasDerivAt (F i) ((k:ℂ)⁻¹*rayMoment i.val t) t)
    (hij : i ≠ j) (h : exitAngle i j < exitAngle i l) (hli : l ≠ i) :
    signedArea (deriv (F i) t) (deriv (F j) t) (deriv (F l) t) < 0 := by
  have hu (v : LocalRay k Q t) :=
    (v.property.terminal_directions (by omega) hd hQ hm).1
  have h₁ := (unit_phase (hu i)).symm
  have h₂ := advance_angle h₁ (hu j)
  have h₃ := advance_angle h₁ (hu l)
  have h₄ := (angle_bound hk hd hQ hm hij).1
  have h₅ := (angle_bound hk hd hQ hm hli.symm).2
  rw [(hv i).deriv,(hv j).deriv,(hv l).deriv,orientation_scale
    (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega : k ≠ 0)))]
  exact orientation_terminal hk hf hd hQ hm ht i.property j.property l.property h₁ h₂ h₃
    (lt_add_of_pos_right _ h₄) (add_lt_add_right h _) (add_lt_add_right h₅ _)

theorem corner_regular (ha : ∀ i, AnalyticAt ℂ (F i) t)
    (h₀ : ∀ i, (F i t).re = metricHeight k Q t)
    (hv : ∀ i, HasDerivAt (F i) ((k:ℂ)⁻¹*rayMoment i.val t) t) :
    RegularCorner F t ∧ ∀ i j, IsSide F t i j ↔ Consecutive i j := by
  have ho := fun {i j l : LocalRay k Q t} ↦
    corner_order (i := i) (j := j) (l := l) hk hf hd hQ hm ht hv
  have hc (i j l : LocalRay k Q t) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
      signedArea (deriv (F i) t) (deriv (F j) t) (deriv (F l) t) ≠ 0 ∧
      (signedArea (deriv (F i) t) (deriv (F j) t) (deriv (F l) t) < 0 ↔
        exitAngle i j < exitAngle i l) := by
    rcases lt_or_gt_of_ne ((exitAngle_inj hk hd hQ hm i).ne hlj.symm) with h|h
    · exact ⟨(ho hij h hli).ne, iff_of_true (ho hij h hli) h⟩
    · have h' := ho hli.symm h hij.symm
      rw [signedArea_swap] at h'
      exact ⟨(neg_neg_iff_pos.mp h').ne',iff_of_false (neg_neg_iff_pos.mp h').not_gt h.not_gt⟩
  refine ⟨⟨ha,fun i j ↦ (h₀ i).trans (h₀ j).symm,?_,
    fun i j l hij hli hlj ↦ (hc i j l hij hli hlj).1⟩,?_⟩
  · intro i j h
    dsimp only at h
    rw [(hv i).deriv,(hv j).deriv] at h
    by_contra hn
    exact Energy.distinct_rayMoment i.property j.property (by omega) hd hQ hm ht
      (Subtype.val_injective.ne hn) (mul_left_cancel₀
        (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega : k ≠ 0))) h)
  intro i j
  exact ⟨fun h ↦ ⟨h.1,fun l hl hl' ↦ (hc i j l h.1 hl hl').2.mp (h.2 l hl hl')⟩,
    fun h ↦ ⟨h.1,fun l hl hl' ↦ (hc i j l h.1 hl hl').2.mpr (h.2 l hl hl')⟩⟩

end HeunSpectralTrees.Planar
