module

public import HeunSpectralTrees.Geometry.HighLevel
public import HeunSpectralTrees.Geometry.Proper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform bounds beyond the fixed starting radius of the end -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial MeasureTheory Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}

def endRadius (Q : Polynomial ℂ) (t : ℂ) : ℝ :=
  1 + ‖t‖ + (Q.roots.map fun ξ => ‖ξ‖).sum

theorem sum_norm_nonneg (s : Multiset ℂ) : 0 ≤ (s.map fun ξ => ‖ξ‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simpa using add_nonneg (norm_nonneg a) ih

theorem one_le_endRadius (Q : Polynomial ℂ) (t : ℂ) : 1 ≤ endRadius Q t :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (sum_norm_nonneg _))

theorem eval_ne_zero_outside (hQ : Q ≠ 0) {t z : ℂ} (hz : endRadius Q t ≤ ‖z‖) :
    Q.eval z ≠ 0 := by
  intro he
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ((mem_roots hQ).mpr (show Q.IsRoot z from he))
  unfold endRadius at hz
  rw [hs, Multiset.map_cons, Multiset.sum_cons] at hz
  linarith [sum_norm_nonneg s, norm_nonneg t]

/-- Even where the principal root might meet its branch cut, its modulus
has a continuous majorant on the compact intermediate annulus. -/
theorem endFactor_bound_all (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (t : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, endRadius Q t ≤ ‖z‖ →
      ‖endFactor k Q t z⁻¹ - 1‖ ≤ C / ‖z‖ := by
  obtain ⟨C,R,hC,_,h⟩ := endFactor_bound k hQ t
  let K := closedBall (0:ℂ) R \ ball 0 (endRadius Q t)
  have hc : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hr (z : ℂ) (hz : z ∈ K) : endRadius Q t ≤ ‖z‖ := by
    have := not_lt.mp (mt mem_ball.mpr hz.2)
    simpa using this
  have hcont : ContinuousOn (density k Q t) K := by
    have hnum : ContinuousOn (fun z : ℂ => z-t) K :=
      (continuous_id.sub continuous_const).continuousOn
    have hden : ContinuousOn (fun z : ℂ => Q.eval z) K := Q.continuous.continuousOn
    exact (hnum.div hden (fun z hz => eval_ne_zero_outside hQ.ne_zero (hr z hz))).norm.rpow_const
      (fun _ _ => Or.inr (by positivity))
  let g := fun z => (‖z‖ * density k Q t z + 1) * ‖z‖
  have hg : ContinuousOn g K :=
    ((continuous_norm.continuousOn.mul hcont).add continuousOn_const).mul
      continuous_norm.continuousOn
  obtain ⟨B,hB⟩ := (hc.image_of_continuousOn hg).bddAbove
  refine ⟨max C B, lt_of_lt_of_le hC (le_max_left _ _),fun z hz => ?_⟩
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le ((one_le_endRadius Q t).trans hz)
  rcases lt_or_ge R ‖z‖ with hlarge | hsmall
  · exact (h z hlarge).trans (div_le_div_of_nonneg_right (le_max_left _ _) hp.le)
  have hm : z ∈ K := by
    exact ⟨mem_closedBall.mpr (by simpa using hsmall),
      fun h' => hz.not_gt (by simpa using mem_ball.mp h')⟩
  rw [le_div_iff₀ hp]
  have he := norm_sub_le (endFactor k Q t z⁻¹) 1
  rw [norm_endFactor hk hd t (norm_pos_iff.mp hp), norm_one] at he
  exact (mul_le_mul_of_nonneg_right he hp.le).trans
    ((hB (mem_image_of_mem g hm)).trans (le_max_right _ _))

theorem endHeight_bound_all (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (t : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, endRadius Q t ≤ ‖z‖ →
      |endHeight k Q t z - Real.log ‖z‖| ≤ C / ‖z‖ := by
  obtain ⟨C,hC,h⟩ := endFactor_bound_all hk hd hQ t
  refine ⟨C,hC,fun z hz => ?_⟩
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le ((one_le_endRadius Q t).trans hz)
  have hgi : IntegrableOn (fun u : ℝ => C / ‖z‖ * u ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  have hfg : ∀ᵐ u ∂volume.restrict (Ioi (1 : ℝ)),
      ‖heightCorrection k Q t z u‖ ≤ C / ‖z‖ * u ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact correction_bound h hz hp hu
  rw [endHeight_formula hd t (norm_pos_iff.mp hp), sub_right_comm, sub_self, zero_sub,
    abs_neg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hgi hfg).trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

end HeunSpectralTrees.Geometry
