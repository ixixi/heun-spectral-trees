module

public import HeunSpectralTrees.Geometry.MotionData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compatibility with a new regular chart -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {s x y r ρ : ℝ}
    {A B : Marked k → ℝ → ℂ} {U G : Marked k × ℂ → ℂ}

abbrev motionShift (p : Marked k) (γ : ℝ → ℂ) (x : ℝ)
    (A : Marked k → ℝ → ℂ) (U : Marked k × ℂ → ℂ) (q : Marked k) : ℂ :=
  U (q,A q x) - U (p,γ x)

theorem MotionRegular.overlap (h : MotionRegular p γ x A) (hγ : RayAt p γ)
    (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hx : 0 < x)
    (hu : ∀ᶠ u in 𝓝 (p,γ x), G (u.1,U u) = u.2 ∧ AnalyticAt ℂ U u ∧
      deriv (fun w => U (u.1,w)) u.2 ^ k = (u.2-u.1.2)/(rootPolynomial u.1.1).eval u.2) :
    Function.uncurry A =ᶠ[𝓝 (p,x)]
      Function.uncurry (chartFlow U G p γ (motionShift p γ x A U)) := by
  have ha : Tendsto (fun q : Marked k × ℝ => (q.1,A q.1 q.2)) (𝓝 (p,x)) (𝓝 (p,γ x)) := by
    rw [← h.base_near.self_of_nhds]
    exact (continuous_fst.tendsto (p,x)).prodMk_nhds h.regular.self_of_nhds.1.tendsto
  let c := fun q : Marked k × ℝ =>
    deriv (fun z => U (q.1,z)) (A q.1 q.2) * deriv (A q.1) q.2
  have hc : Tendsto c (𝓝 (p,x)) (𝓝 (c (p,x))) := by
    have hh := ((vertical_analytic hu.self_of_nhds.2.1).continuousAt.tendsto.comp ha).mul
      h.velocity.tendsto
    simpa only [c,h.base_near.self_of_nhds] using! hh
  have he : ∀ᶠ q : Marked k × ℝ in 𝓝 (p,x),
      HasDerivAt (fun t => U (q.1,A q.1 t)) (c (p,x)) q.2 := by
    have hn := ha.eventually ((analytic_eval_marked _).continuousAt.eventually_ne
      (hγ.regular hk (natDegree_rootPolynomial p.1) hm hx).2)
    filter_upwards [ha.eventually hu,h.regular,hn,eventually_one_power hk (w := 1) hc]
      with q hq hd hn' hh
    have hc' : c q = c (p,x) := by
      apply hh
      unfold c
      rw [mul_pow,hq.2.2,div_mul_eq_mul_div,hd.2.2,div_self hn']
    rw [← hc']
    exact (analytic_at_slice hq.2.1).differentiableAt.hasDerivAt.comp (h := A q.1)
      q.2 hd.2.1.hasDerivAt
  have hbase : ∀ᶠ t in 𝓝 x, HasDerivAt (fun t => U (p,γ t)) (c (p,x)) t := by
    filter_upwards [((continuous_const (y := p)).prodMk continuous_id).continuousAt
      |>.eventually he,eventually_eventually_nhds.mpr h.base_near] with t ht ht'
    exact ht.congr_of_eventuallyEq (ht'.mono fun _ h => congrArg (fun z => U (p,z)) h.symm)
  have hzero : ∀ᶠ q in 𝓝 (p,x),
      HasDerivAt (fun t => U (q.1,A q.1 t) - U (p,γ t)) 0 q.2 := by
    filter_upwards [he,(continuous_snd.tendsto (p,x)).eventually hbase] with q h₁ h₂
    simpa only [sub_self,Pi.sub_apply] using! h₁.sub h₂
  rw [nhds_prod_eq] at hzero
  obtain ⟨V,hV,W,hW,hsub⟩ := eventually_prod_iff.mp hzero
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hW
  filter_upwards [ha.eventually hu,(continuous_fst.tendsto (p,x)).eventually hV,
    (continuous_snd.tendsto (p,x)).eventually (ball_mem_nhds x hr)] with q hq hv hb
  have hd (t) (ht : t ∈ ball x r) := hsub hv (hr' ht)
  have hh := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected
    (f := fun t => U (q.1,A q.1 t)-U (p,γ t))
    (fun t ht => (hd _ ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd _ ht).deriv) hb (mem_ball_self hr)
  change U (q.1,A q.1 q.2)-U (p,γ q.2) = motionShift p γ x A U q.1 at hh
  simp only [Function.uncurry,chartFlow,← hh,add_sub_cancel]
  exact hq.1.symm

end HeunSpectralTrees.Geometry
