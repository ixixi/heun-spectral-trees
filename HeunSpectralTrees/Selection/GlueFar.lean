module

public import HeunSpectralTrees.Selection.GlueEndFlat
public import HeunSpectralTrees.Selection.GlueWidth
import Mathlib.Tactic.Linarith

/-!
# The far strip of the chosen complementary component
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Bornology
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t b : ℂ} {Γ : Bool → ℝ → ℂ} {P U : ℂ → ℂ}

theorem AdjacentPair.far (h : AdjacentPair ξ t Γ)
    (hc : CylinderChart k (rootPolynomial ξ) t P U) :
    ∀ᶠ z in cobounded ℂ, U z ∈ pairSector Γ ↔
      (∀ i, unitDirection z ≠ terminalDirection (Γ i)) ∧
        arcParam (terminalDirection (Γ false)) (unitDirection z) < seamWidth Γ := by
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have hr : ∀ᶠ z in cobounded ℂ, ∀ i,
      U z ∈ range (Γ i) ↔ unitDirection z = terminalDirection (Γ i) := by
    rw [eventually_all]
    exact fun i ↦ end_radial_iff (h.ray i) h.pos hd hQ h.mult hc.escape_inv
      (hc.inverse.mono fun _ h ↦ h.2) (hc.ray _ (h.ray i))
  obtain ⟨R,_,hR⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp (hc.inverse.and hr)
  have hh (z : ℂ) (hz : max R 1 < ‖z‖) := hR (show z ∈ norm ⁻¹' Ioi R from
    (max_lt_iff.mp hz).1)
  have he (z : ℂ) (hz : max R 1 < ‖z‖) :
      U z ∈ rayComplement Γ ↔ ∀ i, unitDirection z ≠ terminalDirection (Γ i) :=
    forall_congr' fun i ↦ not_congr ((hh z hz).2 i)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (max R 1))]
    with z hz
  have hm : 0 < max R 1 := lt_max_of_lt_right zero_lt_one
  have hv := direction_norm_one (norm_pos_iff.mp (hm.trans hz))
  rw [pairSector,mem_ofPred_eq,he _ hz]
  apply and_congr_right
  intro hn
  have hx := (he z hz).mpr hn
  have hy := end_cut h.ray h.pos hd hQ h.mult hm hc.normalization
    (fun w hw ↦ (hh w hw).1.1.continuousAt) he hx hz
    (mem_connectedComponentIn hx) true false
  rw [← h.width_iff hv hn,← sub_neg,hy,sub_neg]

theorem endParameter_direction (b w : ℂ) :
    unitDirection (endParameter b w) = phase w.im * unitDirection b := by
  have he : Complex.exp w = (Real.exp w.re:ℂ) * phase w.im := by
    rw [phase,Complex.ofReal_exp,← Complex.exp_add,Complex.re_add_im]
  rw [endParameter,unitDirection_mul,he,direction_real_mul _ (Real.exp_pos _),
    show unitDirection (phase w.im) = phase w.im by
      rw [unitDirection,phase_one,Complex.ofReal_one,div_one],mul_comm]

theorem AdjacentPair.far_maps (h : AdjacentPair ξ t Γ)
    (hc : CylinderChart k (rootPolynomial ξ) t P U) :
    ∀ᶠ w in rightEnd, w.im ∈ Ioo 0 (seamWidth Γ) →
      cylinderInverse U (terminalCoefficient (Γ false)) w ∈ pairSector Γ := by
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have hb := ((h.ray false).terminal_directions h.pos hd hQ h.mult).1
  have hn := ((h.ray false).terminal_limit h.pos hd hQ h.mult).1
  filter_upwards [(endParameter_limit hn).eventually (h.far hc)] with w hw hi
  apply hw.mpr
  rw [endParameter_direction,← terminalDirection]
  have hθ : w.im ∈ Ioo 0 (2*π) := ⟨hi.1,hi.2.trans h.width.1.2⟩
  obtain ⟨hh,hparam⟩ := arcParam_phase hb hθ
  refine ⟨?_,hparam.trans_lt hi.2⟩
  intro i
  cases i
  · exact hh
  · intro he
    rw [he] at hparam
    exact hi.2.ne hparam.symm

end HeunSpectralTrees.Selection
