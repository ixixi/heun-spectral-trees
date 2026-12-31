module

public import HeunSpectralTrees.Periods.Differentiate
public import HeunSpectralTrees.Periods.Ends
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integrating the finite differential operator on a fixed path
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {R : ℝ} {t : ℂ} {z B : ℝ → ℂ}

def pathOperator (k : ℕ) (Q : ℂ[X]) (t u v : ℂ) :=
  (((k : ℂ) + 1) * Q.eval u - (u - t) * Q.derivative.eval u) * v / (u - t) ^ k

def pfWeight (k : ℕ) (Q : ℂ[X]) (t : ℂ) (j : ℕ) :=
  ((k : ℂ) + 1 - j) / ((j.factorial : ℂ) * rising (alpha k) (k - j)) *
      (derivative^[j] Q).eval t

def invGap (t : ℂ) (z : ℝ → ℂ) (x : ℝ) := (z x - t)⁻¹

theorem pathOperator_expansion (hk : 2 ≤ k) (hQ : Q.natDegree ≤ k + 1) (B : ℝ → ℂ)
    (x : ℝ) (hxt : z x - t ≠ 0) :
    pathOperator k Q t (z x) (B x) =
      ∑ j ∈ Finset.range (k+1), pfWeight k Q t j *
        transportTerm (alpha k) (k-j) t (invGap t z) B t x := by
  unfold pathOperator
  rw [← weighted_taylor hQ, Finset.sum_mul, div_eq_mul_inv (∑ _ ∈ _, _), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hr := rising_alpha_ne_zero hk (k - j)
  have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hpow : (z x - t) ^ k = (z x - t) ^ (k - j) * (z x - t) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  simp only [transportTerm, transportFactor, sub_self, zero_mul, sub_zero, Complex.one_cpow,
    mul_one, invGap, pfWeight]
  rw [iterDerivative_eval, hpow, inv_pow]
  field_simp

theorem pathOperator_integral (hk : 2 ≤ k) (hQ : Q.natDegree ≤ k + 1) (hR : 0 < R)
    (hz : ∀ x ∈ Ioo (0 : ℝ) 1, z x - t ≠ 0)
    (hc : ContinuousOn (invGap t z) (Ioo 0 1))
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖invGap t z x‖ ≤ R)
    (hB : Integrable B pathMeasure) :
    Integrable (fun x => pathOperator k Q t (z x) (B x)) pathMeasure ∧
    pfOperator k Q (transportIntegral (alpha k) t (invGap t z) B) t =
      ∫ x, pathOperator k Q t (z x) (B x) ∂pathMeasure := by
  let g := fun j x => pfWeight k Q t j *
    transportTerm (alpha k) (k-j) t (invGap t z) B t x
  have he : (fun x => pathOperator k Q t (z x) (B x)) =ᵐ[pathMeasure]
      (fun x => ∑ j ∈ Finset.range (k+1), g j x) := by
    filter_upwards [show Ioo (0 : ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
      with x hx
    exact pathOperator_expansion hk hQ B x (hz x hx)
  have hi (j : ℕ) (_ : j ∈ Finset.range (k+1)) : Integrable (g j) pathMeasure :=
    (transportTerm_integrable (alpha k) (k-j) hR hc hb hB
      (mem_closedBall_self (by positivity : 0 ≤ 1/(2*R)))).const_mul _
  refine ⟨(integrable_finsetSum _ hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_finsetSum _ hi, pfOperator]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold g
  rw [integral_const_mul, transport_jet _ _ hR hc hb hB (mem_ball_self (by positivity))]
  rfl

theorem pf_const_mul (k : ℕ) (Q : ℂ[X]) (t c : ℂ) (f : ℂ → ℂ) :
    pfOperator k Q (fun s => c * f s) t = c * pfOperator k Q f t := by
  rw [pfOperator, pfOperator, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [iteratedDeriv_const_mul_field]
  ring

end HeunSpectralTrees.Periods
