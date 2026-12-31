module

public import HeunSpectralTrees.Selection.ZeroMeasures
public import HeunSpectralTrees.Selection.Balance

/-!
# Simultaneous limits off a single null set

Here the convergence hypotheses are for the integral kernels themselves.
No equality between their limits at different derivative orders is assumed.
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {A : ℕ → Operator k} {B : Operator k}
  {S : ℕ → ℂ[X]} {t : ℕ → ℂ} {z w : ℂ} {σ : ℕ → ProbabilityMeasure ℂ}

theorem tendsto_zeroTransform_of_cauchy
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    {c : ℂ} (hc : Tendsto (fun i ↦ cauchy (zeroMeasure (S i)) z) atTop (𝓝 c)) :
    Tendsto (fun i ↦ zeroTransform (S i) z) atTop (𝓝 c) := by
  refine hc.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with i hi
  exact cauchy_zeroMeasure hi z

theorem tendsto_zeroLog_of_logKernel
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    {u : ℝ} (hu : Tendsto (fun i ↦ logKernel (zeroMeasure (S i)) z) atTop (𝓝 u)) :
    Tendsto (fun i ↦ zeroLog (S i) z) atTop (𝓝 u) := by
  refine hu.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with i hi
  exact logKernel_zeroMeasure hi z

theorem ae_product_and_logKernel_eq {μ : Measure ℂ} [NullSingletonClass μ]
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) =
      (A i).lambda (S i).natDegree • ((X - C (t i)) * S i))
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (hlam : Tendsto (fun i ↦ (A i).lambda (S i).natDegree / ((S i).natDegree : ℂ)^k)
      atTop (𝓝 1))
    (ht : Tendsto t atTop (𝓝 w))
    (hc : ∀ᵐ z ∂μ, ∀ l < k,
      Tendsto (fun i ↦ cauchy (zeroMeasure (jet (S i) l)) z) atTop (𝓝 (cauchy (σ l) z)))
    (hu : ∀ᵐ z ∂μ, ∀ l ≤ k,
      Tendsto (fun i ↦ logKernel (zeroMeasure (jet (S i) l)) z) atTop (𝓝 (logKernel (σ l) z))) :
    ∀ᵐ z ∂μ, (B.Q k).eval z * (∏ l ∈ Finset.range k, cauchy (σ l) z) = z-w ∧
      ∀ l ≤ k, logKernel (σ l) z = logKernel (σ 0) z := by
  filter_upwards [ae_jet_ne_zero μ S, μ.ae_ne w, hc, hu] with z hz hw hcz huz
  have hc' (l : ℕ) (hl : l < k) := tendsto_zeroTransform_of_cauchy
    (tendsto_natDegree_jet hd l) (hcz l hl)
  have hu' (l : ℕ) (hl : l ≤ k) := tendsto_zeroLog_of_logKernel
    (tendsto_natDegree_jet hd l) (huz l hl)
  have hz' : ∀ᶠ i in atTop, ∀ l < k, (jet (S i) l).eval z ≠ 0 := by
    filter_upwards [hd.eventually (eventually_ge_atTop k)] with i hi
    exact fun l hl ↦ hz i l (hl.trans_le hi)
  have hprod := limit_product (c := fun l ↦ cauchy (σ l) z) hd he ha hlam ht hz' hc'
  refine ⟨hprod, ?_⟩
  intro l hl
  induction l with
  | zero => rfl
  | succ l ih =>
    have hnon := factors_ne_zero hw hprod l hl
    apply Eq.trans _ (ih (by omega))
    have hzpair : ∀ᶠ i in atTop, (jet (S i) l).eval z ≠ 0 ∧
        (jet (S i) l).derivative.eval z ≠ 0 := by
      filter_upwards [hd.eventually (eventually_gt_atTop k)] with i hi
      exact ⟨hz i l (by omega), by rw [← jet_succ]; exact hz i (l+1) (by omega)⟩
    exact adjacent_log_limits (tendsto_natDegree_jet hd l) hzpair (hc' l hl) hnon
      (hu' l (by omega)) (by simpa only [jet_succ] using hu' (l+1) hl)

/-- Collapse the product once the limiting probabilities have been identified. -/
theorem ae_power_of_ae_product {μ : Measure ℂ}
    (h : ∀ᵐ z ∂μ, (B.Q k).eval z * (∏ l ∈ Finset.range k, cauchy (σ l) z) = z-w)
    (hσ : ∀ l < k, σ l = σ 0) :
    ∀ᵐ z ∂μ, (B.Q k).eval z * cauchy (σ 0) z ^ k = z-w := by
  filter_upwards [h] with z hz
  have hp : ∏ l ∈ Finset.range k, cauchy (σ l) z = cauchy (σ 0) z ^ k := by
    calc
      _ = ∏ _l ∈ Finset.range k, cauchy (σ 0) z :=
        Finset.prod_congr rfl fun l hl ↦ by rw [hσ l (Finset.mem_range.mp hl)]
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  rwa [hp] at hz

end HeunSpectralTrees.Selection
