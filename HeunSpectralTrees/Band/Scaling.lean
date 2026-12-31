module

public import HeunSpectralTrees.Setup.Eigen
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The scaling limit of the falling factorials -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Polynomial

variable {k : ℕ} {N i : ℕ → ℕ} {τ : ℂ}

theorem falling_step (m n j : ℕ) :
    ((m.descFactorial (j+1) : ℂ) / (n : ℂ)^(j+1)) =
      ((m : ℂ) / n - (j : ℂ) / n) * (m.descFactorial j / (n : ℂ)^j) := by
  have h : (m.descFactorial j : ℂ) * m = (m.descFactorial (j+1) : ℂ)
      + (j : ℂ) * m.descFactorial j := by
    exact_mod_cast Nat.descFactorial_mul_self m j
  rw [eq_sub_iff_add_eq.mpr h.symm, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem falling_tendsto (hN : Tendsto N atTop atTop)
    (hi : Tendsto (fun r => (i r : ℂ) / N r) atTop (𝓝 τ)) (j : ℕ) :
    Tendsto (fun r => ((i r).descFactorial j : ℂ) / (N r : ℂ)^j)
      atTop (𝓝 (τ^j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := (hi.sub ((tendsto_const_div_atTop_nhds_zero_nat (j : ℂ)).comp hN)).mul ih
    rw [show τ^(j+1) = τ * τ^j by rw [pow_succ']]
    simpa only [Function.comp_def, falling_step, sub_zero] using h

theorem falling_tendsto_of_lt (hN : Tendsto N atTop atTop)
    (hi : Tendsto (fun r => (i r : ℂ) / N r) atTop (𝓝 τ)) {j : ℕ} (hj : j < k) :
    Tendsto (fun r => ((i r).descFactorial j : ℂ) / (N r : ℂ)^k)
      atTop (𝓝 0) := by
  have hz : Tendsto (fun r => ((N r : ℂ)⁻¹)^(k-j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_pow (show k-j ≠ 0 by omega)] using
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp hN).pow (k-j)
  have ht := (falling_tendsto hN hi j).mul hz
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow, mul_assoc, ← mul_inv, ← pow_add,
    Nat.add_sub_of_le hj.le]

/-- The lower coefficients may move independently with the degree. -/
theorem lambda_tendsto {B : ℕ → Operator k} (hN : Tendsto N atTop atTop)
    (hB : ∀ j ∈ Finset.Ico 1 k, ∃ c : ℂ,
      Tendsto (fun r => ((B r).Q j).coeff (j+1)) atTop (𝓝 c)) :
    Tendsto (fun r => (B r).lambda (N r) / (N r : ℂ)^k) atTop (𝓝 1) := by
  have hdiag : Tendsto (fun r => (N r : ℂ) / N r) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with r hr
    exact (div_self (Nat.cast_ne_zero.mpr hr.ne' : (N r : ℂ) ≠ 0)).symm
  let s := (Finset.Icc 1 k).erase k
  have hrest : Tendsto (fun r => ∑ j ∈ s,
      ((B r).Q j).coeff (j+1) * ((N r).descFactorial j / (N r : ℂ)^k)) atTop (𝓝 0) := by
    have hz : (∑ _j ∈ s, (0 : ℂ)) = 0 := by simp
    rw [← hz]
    apply tendsto_finsetSum
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
    have hlt := lt_of_le_of_ne h2 hne
    obtain ⟨c,hc⟩ := hB j (Finset.mem_Ico.mpr ⟨h1,hlt⟩)
    simpa only [mul_zero] using hc.mul (falling_tendsto_of_lt hN hdiag hlt)
  have h := hrest.add (falling_tendsto hN hdiag k)
  rw [one_pow, zero_add] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  have hk : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨(B r).pos, le_rfl⟩
  rw [lambda, ← Finset.sum_erase_add _ _ hk, top_coeff, one_mul, add_div]
  simp only [s, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

end HeunSpectralTrees.Operator
