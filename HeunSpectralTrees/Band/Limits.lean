module

public import Mathlib.Algebra.BigOperators.Field
public import HeunSpectralTrees.Band.Scaling
public import HeunSpectralTrees.Band.Symbol

/-! # Uniformity through moving columns and moving operators -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial Filter Topology

variable {k : ℕ} {N j : ℕ → ℕ} {A : ℕ → Operator k} {B : Operator k} {τ : ℝ}

def CoefficientsTendsto (A : ℕ → Operator k) (B : Operator k) : Prop :=
  ∀ r ∈ Finset.Icc 1 k, ∀ l ≤ r+1,
    Tendsto (fun a => ((A a).Q r).coeff l) atTop (𝓝 ((B.Q r).coeff l))

theorem CoefficientsTendsto.signedCoeff (hA : CoefficientsTendsto A B)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 k) (i : ℤ) :
    Tendsto (fun a => coeffZ ((A a).Q r) i) atTop (𝓝 (coeffZ (B.Q r) i)) := by
  by_cases hi : 0 ≤ i
  · simp only [HeunSpectralTrees.coeffZ, ite_eq_left hi]
    by_cases hd : i.toNat ≤ r + 1
    · exact hA r hr i.toNat hd
    have hc (D : Operator k) : (D.Q r).coeff i.toNat = 0 :=
      coeff_eq_zero_of_natDegree_lt ((D.degree_le r hr).trans_lt (by omega))
    simp only [hc]
    exact tendsto_const_nhds
  · simp [HeunSpectralTrees.coeffZ, hi]

theorem CoefficientsTendsto.lambda (hA : CoefficientsTendsto A B)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun r => (A r).lambda (N r) / (N r : ℂ)^k) atTop (𝓝 1) := by
  apply lambda_tendsto hN
  intro r hr
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hr
  exact ⟨_, hA r (Finset.mem_Icc.mpr ⟨hl,hu.le⟩) _ le_rfl⟩

theorem CoefficientsTendsto.separated (hA : CoefficientsTendsto A B)
    (hN : Tendsto N atTop atTop) :
    ∀ᶠ a in atTop, (A a).lambda (N a) ≠ 0 ∧
      ∀ m < N a, ((A a).lambda m).re < ((A a).lambda (N a)).re := by
  have hc : Tendsto (fun a => (A a).separationCost) atTop (𝓝 B.separationCost) := by
    unfold separationCost
    refine tendsto_finsetSum _ fun j hj => ?_
    exact (Complex.continuous_re.continuousAt.tendsto.comp
      (hA j (Finset.mem_erase.mp hj).2 _ le_rfl)).abs
  filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one B.separationCost)),
    hN.eventually (uniform_separation (k := k) (B.separationCost+1))] with a ha hb
  exact hb (A a) ha.le

theorem shifted_site (hN : Tendsto N atTop atTop)
    (hj : Tendsto (fun a => (j a : ℝ) / N a) atTop (𝓝 τ)) (d : ℤ) :
    Tendsto (fun a => (((j a : ℤ) + d).toNat : ℝ) / N a) atTop (𝓝 τ) := by
  have hz := (tendsto_const_div_atTop_nhds_zero_nat (d.natAbs : ℝ)).comp hN
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [Function.comp_def, sub_zero] using hj.sub hz)
    (by simpa only [Function.comp_def, add_zero] using hj.add hz) ?_ ?_
  · intro a
    dsimp only
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [sub_le_iff_le_add]
    exact_mod_cast (show j a ≤ ((j a : ℤ) + d).toNat + d.natAbs by omega)
  · intro a
    dsimp only
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (show ((j a : ℤ) + d).toNat ≤ j a + d.natAbs by omega)

theorem CoefficientsTendsto.entry (hA : CoefficientsTendsto A B)
    (hN : Tendsto N atTop atTop)
    (hj : Tendsto (fun a => (j a : ℝ) / N a) atTop (𝓝 τ)) (d : ℤ) :
    Tendsto (fun a => (A a).entry (N a) (j a) d) atTop (𝓝 (B.symbolEntry τ d)) := by
  have hτ : Tendsto (fun a => (j a : ℂ) / N a) atTop (𝓝 (τ : ℂ)) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using hj.ofReal
  have hk : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨B.pos, le_rfl⟩
  let s := (Finset.Icc 1 k).erase k
  let u (r a : ℕ) := HeunSpectralTrees.coeffZ ((A a).Q r) (d+r) *
    (((j a).descFactorial r : ℂ) / (N a : ℂ)^k)
  have hu : Tendsto (fun a => ∑ r ∈ s, u r a) atTop (𝓝 0) := by
    have hz : (∑ _r ∈ s, (0 : ℂ)) = 0 := by simp
    rw [← hz]
    refine tendsto_finsetSum _ fun r hr => ?_
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    have hlt := lt_of_le_of_ne (Finset.mem_Icc.mp hr).2 hne
    simpa only [u, mul_zero] using
      (hA.signedCoeff hr (d+r)).mul (falling_tendsto_of_lt hN hτ hlt)
  have ht := (hu.add ((hA.signedCoeff hk (d+k)).mul (falling_tendsto hN hτ k))).div
    (hA.lambda hN) one_ne_zero
  rw [zero_add, div_one] at ht
  refine ((tendsto_const_nhds (x := if d = 1 then (1 : ℂ) else 0)).sub ht).congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with a ha
  have hn : (N a : ℂ)^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr ha.ne')
  simp only [Pi.div_apply, Operator.entry, s, u, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
  rw [div_div_div_cancel_right₀ hn, ← Finset.sum_erase_add _ _ hk, div_eq_inv_mul]

theorem CoefficientsTendsto.iterates (hA : CoefficientsTendsto A B)
    (hN : Tendsto N atTop atTop)
    (hj : Tendsto (fun a => (j a : ℝ) / N a) atTop (𝓝 τ)) (m : ℕ) (d : ℤ) :
    Tendsto (fun a => coeffZ (((A a).action (N a))^[m] (X ^ j a)) (j a + d : ℤ))
      atTop (𝓝 ((B.symbol τ ^ m).coeff (-d))) := by
  induction m generalizing d with
  | zero =>
    simp only [Function.iterate_zero_apply, coeffZ_X_pow, pow_zero, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hd : d = 0 <;> simp [hd, eq_comm]
  | succ m ih =>
    simp only [Function.iterate_succ_apply', coeffZ_action, symbol_pow_coeff_succ, add_sub_assoc]
    exact tendsto_finsetSum _ fun e _ =>
      (hA.entry hN (shifted_site hN hj (d-e)) e).mul (ih (d-e))

theorem CoefficientsTendsto.diagonal (hA : CoefficientsTendsto A B)
    (hN : Tendsto N atTop atTop) (x : ∀ a, Fin (N a+1))
    (hx : Tendsto (fun a => ((x a).val : ℝ) / N a) atTop (𝓝 τ)) (m : ℕ) :
    Tendsto (fun a => ((A a).matrix (N a) ^ m) (x a) (x a))
      atTop (𝓝 ((B.symbol τ ^ m).coeff 0)) := by
  have h := hA.iterates hN (j := fun a => (x a).val) hx m 0
  rw [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [hA.separated hN] with a ha
  simpa only [add_zero] using ((A a).matrix_pow_entry ha.1 m (x a) (x a)).symm

end HeunSpectralTrees.Operator
