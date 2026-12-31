module

public import HeunSpectralTrees.WidthClosure.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Uniform escape without a multiplicity bound at the limit -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Real

variable {k : ℕ} {X : Fin (k+1) → ℂ} {γ : ℝ → ℂ} {s t M r : ℝ}

theorem last_exit (hc : Continuous γ) (h₀ : γ 0 = 0)
    (hM : 0 < r) (hs : 0 ≤ s) (hst : s ≤ t) (hl : ‖γ s‖ ≤ r) (he : r < ‖γ t‖) :
    ∃ a ∈ Ico s t, 0 < a ∧ ‖γ a‖ = r ∧ ∀ x ∈ Icc a t, r ≤ ‖γ x‖ := by
  obtain ⟨a,ha,ha',h⟩ := last_sublevel (hs.trans hst) hc.norm
    (by rw [h₀,norm_zero];exact hM.le) he
  have hh : s ≤ a := not_lt.mp fun e => hl.not_gt (h s ⟨e,hst⟩)
  refine ⟨a,⟨hh,ha.2⟩,ha.1.lt_of_ne ?_,ha',?_⟩
  · intro e
    rw [← e,h₀,norm_zero] at ha'
    exact hM.ne ha'
  · intro x hx
    rcases hx.1.eq_or_lt with e|e
    · exact (e ▸ ha').ge
    · exact (h x ⟨e,hx.2⟩).le

theorem growth_bound (hk : 2 ≤ k) (h : X ∈ normalizedTies k)
    (hr : RayAt (X,(0:ℂ)) γ) (hm : ∀ i, ‖X i‖ ≤ M) (hM : 0 < M)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : max ‖γ s‖ M < ‖γ t‖) :
    ‖γ t‖ / exp t ≤ (‖γ s‖ + 4*M) / exp s := by
  obtain ⟨a,ha,hap,ha',h'⟩ := last_exit hr.2.1 (hr.1 0 le_rfl)
    (lt_max_of_lt_right hM) hs hst (le_max_left _ _) ht
  have hd (x) (hx : x ∈ Ico a t) : HasDerivWithinAt γ (deriv γ x) (Ici x) x :=
    (hr.differentiableAt (by omega) (natDegree_rootPolynomial X) (regular hk h)
      (hap.trans_le hx.1)).hasDerivAt.hasDerivWithinAt
  have hb (x) (hx : x ∈ Ico a t) : ‖deriv γ x‖ ≤ 1 * ‖γ x‖ + 3*M := by
    rw [one_mul]
    exact speed_far hk h hr (hap.trans_le hx.1) hm hM
      ((le_max_right _ _).trans (h' x ⟨hx.1,hx.2.le⟩))
  have hu := norm_le_gronwallBound_of_norm_deriv_right_le hr.2.1.continuousOn hd
    ha'.le hb t (right_mem_Icc.mpr ha.2.le)
  simp only [gronwallBound_of_K_ne_0 one_ne_zero,one_mul,div_one] at hu
  rw [div_le_iff₀ (exp_pos t),div_mul_eq_mul_div,mul_div_assoc,
    ← exp_sub]
  have hm' : max ‖γ s‖ M ≤ ‖γ s‖ + M := max_le (by linarith) (by linarith [norm_nonneg (γ s)])
  have h₁ := mul_le_mul_of_nonneg_right hm' (exp_pos (t-a)).le
  have h₂ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_left ha.1 t))
    (show 0 ≤ ‖γ s‖ + 4*M by positivity)
  linarith

theorem uniform_growth (hk : 2 ≤ k) (h : X ∈ normalizedTies k)
    (hr : RayAt (X,(0:ℂ)) γ) (hm : ∀ i, ‖X i‖ ≤ M) (hM : 0 < M)
    (hs : 0 ≤ s) : exp s ≤ ‖γ s‖ + 4*M := by
  have hd := natDegree_rootPolynomial X
  have hQ := monic_rootPolynomial X
  have hk' : 0 < k := by omega
  have hl := (hr.terminal_limit hk' hd hQ (regular hk h)).2.1.norm
  rw [terminal_unit hk h hr] at hl
  rw [← one_le_div (exp_pos s)]
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop s,
    (hr.escape hk' hd hQ (regular hk h)).eventually (eventually_gt_atTop (max ‖γ s‖ M))]
      with t ht h'
  simpa [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos t)]
    using growth_bound hk h hr hm hM hs ht h'

end HeunSpectralTrees.WidthClosure
