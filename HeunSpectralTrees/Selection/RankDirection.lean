module

public import HeunSpectralTrees.Selection.RankPartial
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.Ring

/-!
# Logarithmic variation of the metric differential in a labelled direction
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p v : Marked k} {z : ℂ} {U : Marked k × ℂ → ℂ}

def fieldVariation (p v : Marked k) (z : ℂ) : ℂ :=
  (∑ j, v.1 j / (z-p.1 j)) - v.2 / (z-p.2)

theorem field_variation (ht : z ≠ p.2) (hQ : (rootPolynomial p.1).eval z ≠ 0)
    (v : Marked k) :
    logDeriv (fun x : ℂ ↦ (z-(p+x • v).2) / (rootPolynomial (p+x • v).1).eval z) 0 =
      fieldVariation p v z := by
  let f := fun (a b x : ℂ) ↦ z-(a+x*b)
  have h (a b : ℂ) : HasDerivAt (f a b) (-b) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℂ)).mul_const b).const_add a).const_sub z
  have he (a b : ℂ) : logDeriv (f a b) 0 = -(b/(z-a)) := by
    rw [logDeriv_apply,(h a b).deriv,neg_div]
    simp [f]
  let g := fun (j : Fin (k+1)) ↦ f (p.1 j) (v.1 j)
  have hn (j) (hj : j ∈ Finset.univ) : g j 0 ≠ 0 := by
    rw [eval_rootPolynomial,Finset.prod_ne_zero_iff] at hQ
    simpa [g,f] using hQ j hj
  have hd (j) (hj : j ∈ Finset.univ) : DifferentiableAt ℂ (g j) 0 :=
    (h _ _).differentiableAt
  simp only [eval_rootPolynomial,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change logDeriv (fun x ↦ f p.2 v.2 x / ∏ j, g j x) 0 = _
  have ht' : f p.2 v.2 0 ≠ 0 := by simpa [f] using sub_ne_zero.mpr ht
  rw [logDeriv_fun_div 0 ht' (Finset.prod_ne_zero_iff.mpr hn) (h _ _).differentiableAt
    (by unfold g f; fun_prop),logDeriv_fun_prod hn hd,he]
  simp only [g,he,Finset.sum_neg_distrib,fieldVariation]
  ring

theorem chart_variation {m : ℕ} {a : ℂ} (ha : a ≠ 0) (ht : z ≠ p.2)
    (hQ : (rootPolynomial p.1).eval z ≠ 0)
    (h : AnalyticAt ℂ U (p,z))
    (he : ∀ᶠ q in 𝓝 (p,z), a * U q ^ m * verticalPartial U q.1 q.2 ^ k =
      (q.2-q.1.2)/(rootPolynomial q.1.1).eval q.2) (v : Marked k) :
    (m:ℂ) * (parameterPartial U p v z / U (p,z)) +
      (k:ℂ) * (deriv (parameterPartial U p v) z / verticalPartial U p z) =
        fieldVariation p v z := by
  have h₀ : a * U (p,z) ^ m * verticalPartial U p z ^ k ≠ 0 :=
    he.self_of_nhds.trans_ne (div_ne_zero (sub_ne_zero.mpr ht) hQ)
  have hv := right_ne_zero_of_mul h₀
  have hu := right_ne_zero_of_mul (left_ne_zero_of_mul h₀)
  have hd := parameter_partial h v
  have hd' := (mixed_partial h v).1
  have ht' : Tendsto (fun x : ℂ ↦ (p+x • v,z)) (𝓝 0) (𝓝 (p,z)) := by
    simpa using ((marked_line p v).prodMk (hasDerivAt_const (0:ℂ) z)).continuousAt.tendsto
  have h₁ := (logDeriv_congr_nhds (f := fun x : ℂ ↦
    a * U (p+x • v,z) ^ m * verticalPartial U (p+x • v) z ^ k)
    (g := fun x : ℂ ↦ (z-(p+x • v).2) / (rootPolynomial (p+x • v).1).eval z)
    (ht'.eventually he)).self_of_nhds
  have hx : a * U (p+(0:ℂ) • v,z) ^ m ≠ 0 := by simpa using mul_ne_zero ha hu
  have hy : verticalPartial U (p+(0:ℂ) • v) z ^ k ≠ 0 := by simpa using hv
  rw [logDeriv_fun_mul 0 hx hy ((hd.fun_pow m).const_mul a).differentiableAt
    (hd'.fun_pow k).differentiableAt,logDeriv_const_mul _ _ ha,
    logDeriv_fun_pow hd.differentiableAt,logDeriv_fun_pow hd'.differentiableAt,
    field_variation ht hQ v,logDeriv_apply,logDeriv_apply,hd.deriv,hd'.deriv] at h₁
  simpa using h₁

end HeunSpectralTrees.Selection
