module

public import HeunSpectralTrees.Finite.LowSides
public import HeunSpectralTrees.Finite.LowDecay

@[expose] public section

/-! # The two boundary traces, including their complete phase counts -/

namespace HeunSpectralTrees.Finite.Low

open HeunSpectralTrees.LowRadial Filter Set Topology Complex

noncomputable section

variable {k : ℕ}

theorem phase_power (k : ℕ) (m : ℤ) (n : ℕ) : phase k m ^ n = phase k (n*m) := by
  induction n with
  | zero => simp [phase_zero]
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,phase_add]

theorem phase_count {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (k : ℕ) (m : ℤ) :
    (∏ j, if P j then phase k m else 1) =
      phase k (((Finset.univ.filter P).card:ℤ)*m) := by
  rw [← Finset.prod_filter (s := Finset.univ) P (fun _ => phase k m),
    Finset.prod_const,phase_power]

theorem positive_trace (X : Fin (k+1) → ℝ) (hn : ∀ j, X j ≠ 0)
    {t : ℝ} (ht : 0 < t) (hne : ∀ j, t ≠ X j) :
    Tendsto (fun A : ℝ => upperForm X (t+A*I)) (𝓝[>] 0)
      (𝓝 (phase k (positiveCount X t)*axisDensity X t)) := by
  have h := (edge_positive ht (vertical_limit t) ((k:ℝ)⁻¹-1)).mul
    (tendsto_finsetProd Finset.univ fun j _ => positive_factor k ht (hn j) (hne j))
  rw [Finset.prod_mul_distrib, phase_count (fun j => 0 < X j ∧ X j < t),mul_one] at h
  unfold upperForm positiveCount axisDensity
  rw [ofReal_mul,ofReal_prod,mul_left_comm]
  exact h

theorem negative_trace (X : Fin (k+1) → ℝ) (hn : ∀ j, X j ≠ 0)
    {t : ℝ} (ht : t < 0) (hne : ∀ j, t ≠ X j) :
    Tendsto (fun A : ℝ => upperForm X (t+A*I)) (𝓝[>] 0)
      (𝓝 (-(phase k (1-(negativeCount X (-t):ℤ))*axisDensity X t))) := by
  have h := (negative_origin k ht).mul
    (tendsto_finsetProd Finset.univ fun j _ => negative_factor k ht (hn j) (hne j))
  rw [Finset.prod_mul_distrib, phase_count (fun j => X j < 0 ∧ -X j < -t),
    mul_neg_one] at h
  unfold upperForm negativeCount axisDensity
  rw [ofReal_mul,ofReal_prod,sub_eq_add_neg (1:ℤ),phase_add]
  convert h using 2
  ring

end
end HeunSpectralTrees.Finite.Low
