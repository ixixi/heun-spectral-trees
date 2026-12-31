module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith

/-! # A continuous choice of root and the derivative of a regular lift -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Filter
open scoped Topology

variable {k : ℕ} {v : ℂ} {ι : Type*} {L : Filter ι} {u : ι → ℂ}

/-- The local branch through v. -/
def selectRoot (k : ℕ) (v z : ℂ) := v * ((z/v^k)^((k:ℂ)⁻¹))

theorem select_pow (hk : k ≠ 0) (hv : v ≠ 0) (z : ℂ) :
    selectRoot k v z ^ k = z := by
  rw [selectRoot,mul_pow,Complex.cpow_nat_inv_pow _ hk,mul_div_cancel₀ _ (pow_ne_zero k hv)]

theorem select_near (hk : k ≠ 0) (hv : v ≠ 0) (h : Tendsto u L (𝓝 v)) :
    ∀ᶠ i in L, selectRoot k v (u i ^ k) = u i := by
  have ht := h.div_const v
  rw [div_self hv] at ht
  have ha := (Complex.continuousAt_arg (by simp : (1:ℂ) ∈ Complex.slitPlane)).tendsto.comp ht
  rw [Complex.arg_one] at ha
  have hp : 0 < π/k := div_pos pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
  filter_upwards [ha.eventually (lt_mem_nhds (neg_neg_of_pos hp)),
    ha.eventually (gt_mem_nhds hp)] with i h₁ h₂
  rw [selectRoot,← div_pow,Complex.pow_cpow_nat_inv hk h₁ (le_of_lt h₂),mul_div_cancel₀ _ hv]

theorem select_self (hk : k ≠ 0) (hv : v ≠ 0) : selectRoot k v (v^k) = v := by
  obtain ⟨_,h⟩ := (select_near hk hv (tendsto_const_nhds (x := v) (f := 𝓝 v))).exists
  exact h

theorem select_diff {z : ℂ} (hz : z/v^k ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (selectRoot k v) z :=
  differentiableAt_const v |>.mul (((hasDerivAt_id' z).differentiableAt.div_const _).cpow_const hz)

theorem select_diff_at (k : ℕ) (hv : v ≠ 0) :
    DifferentiableAt ℂ (selectRoot k v) (v^k) :=
  select_diff (by rw [div_self (pow_ne_zero k hv)];simp)

theorem diff_power {t : ℝ} {f : ℝ → ℂ} (hk : k ≠ 0) (h : ContinuousAt f t) (hf : f t ≠ 0)
    (hd : DifferentiableAt ℝ (fun x => f x ^ k) t) : DifferentiableAt ℝ f t := by
  have hv := ((select_diff_at k hf).restrictScalars ℝ).comp t hd
  exact hv.congr_of_eventuallyEq ((select_near hk hf h).mono fun _ e => e.symm)

theorem power_zero (_hk : k ≠ 0)
    (h : Tendsto (fun i => u i ^ k) L (𝓝 0)) : Tendsto u L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h (ε^k) (pow_pos hε _)] with i hi
  rw [dist_zero_right,norm_pow] at hi
  rw [dist_zero_right]
  exact lt_of_not_ge fun he => hi.not_ge (pow_le_pow_left₀ hε.le he k)

end HeunSpectralTrees.LowContact.Motion
