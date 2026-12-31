module

public import HeunSpectralTrees.Geometry.Motion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Flat displacement in one moving chart -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {s x y r ρ : ℝ}
    {A B : Marked k → ℝ → ℂ} {U G : Marked k × ℂ → ℂ}

variable {C : Marked k → ℂ} {J : ℂ → ℂ}

def chartFlow (U G : Marked k × ℂ → ℂ) (p : Marked k) (γ : ℝ → ℂ)
    (C : Marked k → ℂ) (q : Marked k) (s : ℝ) :=
  G (q,U (p,γ s) + C q)

structure FlowAt (p : Marked k) (γ : ℝ → ℂ) (s : ℝ)
    (U G : Marked k × ℂ → ℂ) (C : Marked k → ℂ) (J : ℂ → ℂ) : Prop where
  shift : AnalyticAt ℂ C p
  zero : C p = 0
  same : ∀ q z, J (z + C q) = J z
  forward : ∀ᶠ u in 𝓝 (p,γ s), G (u.1,U u) = u.2 ∧ AnalyticAt ℂ U u ∧
    J (U u) * deriv (fun w => U (u.1,w)) u.2 ^ k =
      (u.2-u.1.2) / (rootPolynomial u.1.1).eval u.2
  inverse : ∀ᶠ u in 𝓝 (p,U (p,γ s)), AnalyticAt ℂ G u ∧ U (u.1,G u) = u.2

theorem FlowAt.point (h : FlowAt p γ s U G C J) (hγ : RayAt p γ) :
    ∀ᶠ q : Marked k × ℝ in 𝓝 (p,s),
      let b := U (p,γ q.2) + C q.1
      let z := chartFlow U G p γ C q.1 q.2
      G (p,U (p,γ q.2)) = γ q.2 ∧
      AnalyticAt ℂ U (p,γ q.2) ∧ AnalyticAt ℂ G (q.1,b) ∧
      U (q.1,z) = b ∧ ContinuousAt (Function.uncurry (chartFlow U G p γ C)) q := by
  have hu : ContinuousAt (fun t => U (p,γ t)) s :=
    (analytic_at_slice h.forward.self_of_nhds.2.1).continuousAt.tendsto.comp (hγ.2.1.tendsto _)
  have hb : ContinuousAt (fun u : Marked k × ℝ =>
      (u.1,U (p,γ u.2)+C u.1)) (p,s) :=
    (continuous_fst.tendsto (p,s)).prodMk_nhds ((hu.tendsto.comp (continuous_snd.tendsto (p,s))).add
      (h.shift.continuousAt.tendsto.comp (continuous_fst.tendsto (p,s))))
  have ht := hb.tendsto
  simp only [h.zero,add_zero] at ht
  have hg := h.shift.eventually_analyticAt
  have ha : Continuous (fun u : Marked k × ℝ => (p,γ u.2)) :=
    continuous_const.prodMk (hγ.2.1.comp continuous_snd)
  filter_upwards [(ha.tendsto (p,s)).eventually h.forward,ht.eventually h.inverse,
    (continuous_fst.tendsto (p,s)).eventually hg] with q h₁ h₂ h₃
  refine ⟨h₁.1,h₁.2.1,h₂.1,h₂.2,?_⟩
  have hv : ContinuousAt (fun t => U (p,γ t)) q.2 :=
    (analytic_at_slice h₁.2.1).continuousAt.tendsto.comp (hγ.2.1.tendsto _)
  exact h₂.1.continuousAt.comp' (f := fun u : Marked k × ℝ =>
    (u.1,U (p,γ u.2)+C u.1)) ((continuous_fst.tendsto q).prodMk_nhds ((hv.tendsto.comp (continuous_snd.tendsto q)).add
      (h₃.continuousAt.tendsto.comp (continuous_fst.tendsto q))))

theorem FlowAt.base (h : FlowAt p γ s U G C J) (hγ : RayAt p γ) :
    chartFlow U G p γ C p =ᶠ[𝓝 s] γ := by
  filter_upwards [((continuous_const (y := p)).prodMk continuous_id).continuousAt
    |>.eventually (h.point hγ)] with t ht
  rw [chartFlow,h.zero,add_zero]
  exact ht.1

theorem FlowAt.inj (h : FlowAt p γ s U G C J) (hγ : RayAt p γ) :
    ∀ᶠ q : Marked k × ℝ × ℝ in 𝓝 (p,s,s), 0 ≤ q.2.1 → 0 ≤ q.2.2 →
      chartFlow U G p γ C q.1 q.2.1 = chartFlow U G p γ C q.1 q.2.2 → q.2.1 = q.2.2 := by
  have hl : Continuous (fun q : Marked k × ℝ × ℝ => (q.1,q.2.1)) := continuous_fst.prodMk continuous_snd.fst
  have hr : Continuous (fun q : Marked k × ℝ × ℝ => (q.1,q.2.2)) := continuous_fst.prodMk continuous_snd.snd
  filter_upwards [(hl.tendsto (p,s,s)).eventually (h.point hγ),
    (hr.tendsto (p,s,s)).eventually (h.point hγ)] with q h₁ h₂ hx hy he
  have hu : U (p,γ q.2.1) + C q.1 = U (p,γ q.2.2) + C q.1 :=
    (h₁.2.2.2.1.symm.trans (congrArg (fun z => U (q.1,z)) he)).trans h₂.2.2.2.1
  apply hγ.injOn hx hy
  exact (h₁.1.symm.trans (congrArg (fun z => G (p,z)) (add_right_cancel hu))).trans h₂.1

end HeunSpectralTrees.Geometry
