module

public import HeunSpectralTrees.Geometry.ExitStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Terminal logarithms centered at a fixed root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


def RelativeExit (k : ℕ) (Q : Polynomial ℂ) (ξ : ℂ) (γ : ℝ → ℂ) (s : ℝ)
    (U : ℂ × ℂ → ℂ) : Prop :=
  (∀ᶠ q in 𝓝 ((0:ℂ),γ s - ξ), AnalyticAt ℂ U q ∧
    fiberRate U q ^ k = (q.2-q.1)/Q.eval (ξ+q.2)) ∧
  fiberRate U (0,γ s-ξ) * deriv γ s = 1 ∧
  ∀ᶠ q in 𝓝 ((0:ℂ),γ), IsShortestRay k Q (ξ+q.1) q.2 →
    Complex.exp (U (q.1,q.2 s-ξ) - (s:ℂ)) = terminalCoefficient q.2

theorem IsShortestRay.relative_exit {s : ℝ} (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) (hs : 0 < s) :
    ∃ U, RelativeExit k Q ξ γ s U := by
  obtain ⟨a,ha⟩ := exists_root_labels hd
  have he := rootPolynomial_of_monic hQ ha
  let p : Marked k := (a,ξ)
  have hγ' : RayAt p γ := by
    change IsShortestRay k (rootPolynomial a) ξ γ
    rwa [he]
  obtain ⟨F,hf,hv,h⟩ := exit_germ hγ' hk (by simpa only [p,he] using! hM) hs
  let T := fun q : ℂ × ℂ => ((a,ξ+q.1),ξ+q.2)
  let U := F ∘ T
  have ht (q) : AnalyticAt ℂ T q :=
    (analyticAt_const.prod (analyticAt_const.add ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt q))).prod
      (analyticAt_const.add ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt q))
  have h₀ : T (0,γ s-ξ) = (p,γ s) := by simp [T,p]
  have hd' (q : ℂ × ℂ) (hq : AnalyticAt ℂ F (T q)) : fiberRate U q = fiberRate F (T q) := by
    have hd := (analytic_at_slice hq).differentiableAt.hasDerivAt.comp
      (h := fun z : ℂ => ξ + z) q.2 ((hasDerivAt_id' q.2).const_add ξ)
    rw [mul_one] at hd
    exact hd.deriv
  refine ⟨U,?_,?_,?_⟩
  · have ht' := (ht (0,γ s-ξ)).continuousAt.tendsto
    rw [h₀] at ht'
    filter_upwards [ht'.eventually hf] with q hq
    refine ⟨hq.1.comp (ht _),?_⟩
    rw [hd' q hq.1,hq.2]
    simp [T,he]
  · rw [hd' _ (by rw [h₀]; exact hf.self_of_nhds.1),h₀]
    exact hv
  · let B := fun q : ℂ × (ℝ → ℂ) => ((a,ξ+q.1),q.2)
    have hb : Continuous B :=
      (continuous_const.prodMk (continuous_const.add continuous_fst)).prodMk continuous_snd
    have ht' := hb.tendsto (0,γ)
    rw [show B (0,γ) = (p,γ) by simp [B,p]] at ht'
    filter_upwards [ht'.eventually h] with q hq hδ
    have hδ' : RayAt (B q).1 (B q).2 := by
      change IsShortestRay k (rootPolynomial a) (ξ+q.1) q.2
      rwa [he]
    simpa [U,T,B] using! hq hδ'

end HeunSpectralTrees.Geometry
