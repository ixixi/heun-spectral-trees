module

public import HeunSpectralTrees.Selection.SectorCut
public import HeunSpectralTrees.Geometry.TurnGap
import Mathlib.Tactic.Linarith

/-!
# The index of an oriented pair of shortest rays is zero or one
-/

@[expose] public section

open Polynomial Filter Topology Set
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {ι : Type*} [Finite ι] [Nonempty ι]
    {Γ : ι → ℝ → ℂ} {a b c d : ℝ}

theorem turnDifference_bound (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hinj : Function.Injective Γ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hw : w ∈ rayComplement Γ) (i j : ι) :
    turnValue (Γ i) w - turnValue (Γ j) w ∈ Ioo (-(2*π)) (2*π) := by
  obtain ⟨U,R,hR,hu,_,hc,he,hrep⟩ := sector_exterior hγ hinj hk hd hQ hm
  obtain ⟨z,hz,hzw⟩ := hrep w hw
  rw [end_cut hγ hk hd hQ hm hR hu hc he hw hz hzw i j]
  have h (l : ι) := (cutAngle_spec ((hγ l).terminal_directions hk hd hQ hm).1
    (direction_norm_one (norm_pos_iff.mp (hR.trans hz)))
    ((he z hz).mp (connectedComponentIn_subset _ _ hzw) l)).2.1
  constructor <;> linarith [(h i).1,(h i).2,(h j).1,(h j).2]

theorem oriented_phase_gap (ha : a ∈ Ioo 0 (2*π)) (hb : b ∈ Ioo (-(2*π)) (2*π))
    (he : phase a = phase b) : b = a ∨ b = a - 2*π := by
  rcases lt_or_ge 0 b with h|h
  · exact Or.inl (phase_inj_of_Ioo ⟨h,hb.2⟩ ha he.symm)
  have h' : b ≠ 0 := fun hz ↦ (phase_gap_ne
    (show a-0 ∈ Ioo 0 (2*π) by simpa using ha)) (he.trans (congrArg phase hz))
  have hp : phase (b+2*π) = phase a := by
    rw [two_mul,phase_add,phase_add,phase_pi,neg_mul_neg,one_mul,mul_one,he]
  exact Or.inr (eq_sub_iff_add_eq.mpr (phase_inj_of_Ioo
    ⟨by linarith [hb.1],by linarith [h.lt_of_ne h']⟩ ha hp))

theorem turnDifference_cases (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hinj : Function.Injective Γ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hw : w ∈ rayComplement Γ) {i j : ι}
    (hA : RadialAngles (Γ i) t a b) (hC : RadialAngles (Γ j) t c d)
    (h : a-c ∈ Ioo 0 (2*π)) :
    turnValue (Γ i) w - turnValue (Γ j) w = b-d ∨
    turnValue (Γ i) w - turnValue (Γ j) w = b-d - 2*π := by
  apply oriented_phase_gap (hA.order hC (hγ i) (hγ j) hk hd hQ hm h)
    (turnDifference_bound hγ hinj hk hd hQ hm hw i j)
  have ht : t-w ≠ 0 := sub_ne_zero.mpr fun e ↦ hw i ⟨0,((hγ i).1 0 le_rfl).trans e⟩
  have hn : unitDirection (t-w) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [direction_norm_one ht]; exact one_ne_zero)
  rw [phase_sub,phase_sub,hA.terminal (hγ i) hk hd hQ hm,hC.terminal (hγ j) hk hd hQ hm,
    turnValue_phase (hγ i) hk hd hQ hm (hw i),turnValue_phase (hγ j) hk hd hQ hm (hw j),
    div_div_div_cancel_right₀ hn]

end HeunSpectralTrees.Selection
