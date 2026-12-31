module

public import HeunSpectralTrees.Geometry.Sample

/-! # Flat charts with moving labelled roots and moving marked point -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E × ℂ → ℂ}
variable {k : ℕ} {p : Marked k} {z : ℂ}

theorem centered_primitive {u : E} (hf : AnalyticAt ℂ F (u,z)) :
    ∃ H : E × ℂ → ℂ, AnalyticAt ℂ H (u,z) ∧ (∀ v, H (v,z) = 0) ∧
      ∀ᶠ q in 𝓝 (u,z), HasDerivAt (fun w => H (q.1,w)) (F q) q.2 := by
  let f := fun q : E × ℂ => (q.1,q.2+z)
  let g := fun q : E × ℂ => (q.1,q.2-z)
  have hf' : AnalyticAt ℂ f (u,0) :=
    ((ContinuousLinearMap.fst ℂ E ℂ).analyticAt _).prod
      (((ContinuousLinearMap.snd ℂ E ℂ).analyticAt _).add analyticAt_const)
  have hg : AnalyticAt ℂ g (u,z) :=
    ((ContinuousLinearMap.fst ℂ E ℂ).analyticAt _).prod
      (((ContinuousLinearMap.snd ℂ E ℂ).analyticAt _).sub analyticAt_const)
  have hF : AnalyticAt ℂ (F ∘ f) (u,0) :=
    (show AnalyticAt ℂ F (f (u,0)) by simpa [f] using hf).comp hf'
  obtain ⟨H,ha,hz,hd⟩ := regular_primitive hF
  have h₀ : g (u,z) = (u,0) := by simp [g]
  refine ⟨H ∘ g,(show AnalyticAt ℂ H (g (u,z)) by rwa [h₀]).comp hg,
    by intro v; simp [g,hz],?_⟩
  have ht := hg.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [ht.eventually hd] with q h
  have hh := h.comp (h := fun w : ℂ => w-z) q.2 ((hasDerivAt_id' q.2).sub_const z)
  have he : (F ∘ f) (g q) = F q := by simp [f,g]
  rw [he,mul_one] at hh
  exact hh

theorem joint_regular (hk : 0 < k) (ht : z ≠ p.2) (hq : (rootPolynomial p.1).eval z ≠ 0) :
    ∃ U : Marked k × ℂ → ℂ, U (p,z) = 0 ∧
      ∀ᶠ q in 𝓝 (p,z), AnalyticAt ℂ U q ∧
        deriv (fun w => U (q.1,w)) q.2 ^ k = (q.2-q.1.2)/(rootPolynomial q.1.1).eval q.2 := by
  let A := fun q : Marked k × ℂ => (q.2-q.1.2)/(rootPolynomial q.1.1).eval q.2
  have ha : AnalyticAt ℂ A (p,z) :=
    (((ContinuousLinearMap.snd ℂ (Marked k) ℂ).analyticAt _).sub (analytic_tip_shift _)).div
      (analytic_eval_marked _) hq
  obtain ⟨F,hf,he⟩ := analytic_root hk ha (div_ne_zero (sub_ne_zero.mpr ht) hq)
  obtain ⟨U,hu,hu₀,hd⟩ := centered_primitive hf
  refine ⟨U,hu₀ _,?_⟩
  filter_upwards [hu.eventually_analyticAt,he,hd] with q hh h h'
  exact ⟨hh,by rw [h'.deriv]; exact h⟩

theorem regular_patch (hk : 0 < k) (ht : z ≠ p.2) (hq : (rootPolynomial p.1).eval z ≠ 0) :
    ∃ U G : Marked k × ℂ → ℂ, U (p,z) = 0 ∧
      (∀ᶠ q in 𝓝 (p,z), AnalyticAt ℂ U q ∧ G (q.1,U q) = q.2 ∧
        deriv (fun w => U (q.1,w)) q.2 ^ k = (q.2-q.1.2)/(rootPolynomial q.1.1).eval q.2) ∧
      ∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ G q ∧ U (q.1,G q) = q.2 ∧
        density k (rootPolynomial q.1.1) q.1.2 (G q) * ‖deriv (fun w => G (q.1,w)) q.2‖ = 1 := by
  obtain ⟨U,hz,hu⟩ := joint_regular hk ht hq
  have hn : deriv (fun w => U (p,w)) z ≠ 0 := by
    have hh := hu.self_of_nhds.2
    exact fun h => div_ne_zero (sub_ne_zero.mpr ht) hq
      (hh.symm.trans ((congrArg (· ^ k) h).trans (zero_pow hk.ne')))
  obtain ⟨G,h₀,hg,hgu,hug⟩ := analytic_chart_inverse hu.self_of_nhds.1 hn
  rw [hz] at h₀ hg hug
  refine ⟨U,G,hz,?_,?_⟩
  · filter_upwards [hu,hgu] with q h he
    exact ⟨h.1,he,h.2⟩
  · have ht' : Tendsto (chartMap G) (𝓝 (p,0)) (𝓝 (p,z)) := by
      simpa only [chartMap,h₀] using (analytic_chartMap hg).continuousAt.tendsto
    filter_upwards [hg.eventually_analyticAt,ht'.eventually hu,eventually_eventually_nhds.mpr hug]
      with q hh he he'
    have hv : ∀ᶠ w in 𝓝 q.2, U (q.1,G (q.1,w)) = w :=
      (((continuous_const (y := q.1)).prodMk continuous_id).tendsto q.2).eventually he'
    have hhU : AnalyticAt ℂ (fun w => U (q.1,w)) (G q) := analytic_at_slice he.1
    have hi₀ : HasDerivAt ((fun w => U (q.1,w)) ∘ fun w => G (q.1,w)) 1 q.2 :=
      (hasDerivAt_id' q.2).congr_of_eventuallyEq hv
    have hi : deriv (fun w => U (q.1,w)) (G q) * deriv (fun w => G (q.1,w)) q.2 = 1 :=
      (hhU.differentiableAt.hasDerivAt.comp q.2
        (analytic_at_slice hh).differentiableAt.hasDerivAt).unique hi₀
    have hp : ‖deriv (fun w => U (q.1,w)) (G q)‖ = density k (rootPolynomial q.1.1) q.1.2 (G q) :=
      density_of_kth_power hk he.2
    exact ⟨hh,he'.self_of_nhds,by rw [← hp,← norm_mul,hi,norm_one]⟩

end HeunSpectralTrees.Geometry
