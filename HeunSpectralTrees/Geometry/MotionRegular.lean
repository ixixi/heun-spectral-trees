module

public import HeunSpectralTrees.Geometry.MotionRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unchanged time law in each chart -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {s x y r ρ : ℝ}
    {A B : Marked k → ℝ → ℂ} {U G : Marked k × ℂ → ℂ}

variable {C : Marked k → ℂ} {J : ℂ → ℂ}

theorem FlowAt.regular (h : FlowAt p γ s U G C J) (hγ : RayAt p γ)
    (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s) :
    MotionRegular p γ s (chartFlow U G p γ C) := by
  let A := chartFlow U G p γ C
  have hf := h.point hγ
  have ha : Tendsto (fun q : Marked k × ℝ => (q.1,A q.1 q.2)) (𝓝 (p,s)) (𝓝 (p,γ s)) := by
    rw [← (h.base hγ).self_of_nhds]
    exact (continuous_fst.tendsto (p,s)).prodMk_nhds hf.self_of_nhds.2.2.2.2.tendsto
  have hb := (continuous_snd.tendsto (p,s)).eventually (Ioi_mem_nhds hs)
  have hu : Continuous (fun q : Marked k × ℝ => (p,γ q.2)) :=
    continuous_const.prodMk (hγ.2.1.comp continuous_snd)
  refine ⟨h.base hγ,?_,h.velocity hγ hk hm hs,?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr hf,ha.eventually h.forward,
      (hu.tendsto (p,s)).eventually h.forward,hb,h.deriv_near hγ hk hm hs] with q hq hz hw ht hd
    have h₀ := hq.self_of_nhds
    refine ⟨h₀.2.2.2.2,hd.differentiableAt,?_⟩
    have he : (fun t => U (q.1,A q.1 t)) =ᶠ[𝓝 q.2] (fun t => U (p,γ t)+C q.1) := by
      filter_upwards [((continuous_const (y := q.1)).prodMk continuous_id).continuousAt
        |>.eventually hq] with t hh
      exact hh.2.2.2.1
    have h₁ := (analytic_at_slice hz.2.1).differentiableAt.hasDerivAt.comp
      (h := A q.1) q.2 hd.differentiableAt.hasDerivAt
    have h₂ := ((analytic_at_slice hw.2.1).differentiableAt.hasDerivAt.comp
      (h := γ) q.2 (hγ.differentiableAt hk (natDegree_rootPolynomial p.1) hm ht).hasDerivAt).add_const
        (C q.1)
    have heq := h₁.unique (h₂.congr_of_eventuallyEq he)
    have hz' := hz.2.2
    have hpow : (A q.1 q.2-q.1.2)/(rootPolynomial q.1.1).eval (A q.1 q.2) *
        deriv (A q.1) q.2 ^ k = 1 := by
      change J (U (q.1,A q.1 q.2)) * deriv (fun z => U (q.1,z)) (A q.1 q.2)^k =
        (A q.1 q.2-q.1.2) / (rootPolynomial q.1.1).eval (A q.1 q.2) at hz'
      rw [← hz',mul_assoc,← mul_pow,heq,show U (q.1,A q.1 q.2) = U (p,γ q.2)+C q.1 from he.self_of_nhds,h.same,mul_pow,
        ← mul_assoc,hw.2.2,div_mul_eq_mul_div,
        hγ.arclength hk (natDegree_rootPolynomial p.1) (monic_rootPolynomial p.1) hm ht,
        div_self (hγ.regular hk (natDegree_rootPolynomial p.1) hm ht).2]
    rw [div_mul_eq_mul_div] at hpow
    have hn : (rootPolynomial q.1.1).eval (A q.1 q.2) ≠ 0 := by
      intro e
      simp [e] at hpow
    exact (div_eq_one_iff_eq hn).mp hpow
  · have h₁ : Continuous (fun q : Marked k × ℝ × ℝ => q.2.1) := continuous_snd.fst
    have h₂ : Continuous (fun q : Marked k × ℝ × ℝ => q.2.2) := continuous_snd.snd
    filter_upwards [h.inj hγ,(h₁.tendsto (p,s,s)).eventually (Ioi_mem_nhds hs),
      (h₂.tendsto (p,s,s)).eventually (Ioi_mem_nhds hs)] with q hq hx hy
    exact hq (le_of_lt hx) (le_of_lt hy)

end HeunSpectralTrees.Geometry
