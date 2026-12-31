module

public import HeunSpectralTrees.Geometry.Regular
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Normalizing the primitive on a branched cover
-/

@[expose] public noncomputable section

open Filter Topology Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {n : ℕ} {g : ℂ → ℂ}

/-- An analytic differential of order n−1 becomes d(u^n) in a local coordinate. -/
theorem monomial_primitive (hn : 0 < n) (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 ≠ 0) :
    ∃ (u : ℂ → ℂ), AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧ deriv u 0 ≠ 0 ∧
      ∀ᶠ v in 𝓝 (0:ℂ), HasDerivAt (fun x ↦ u x ^ n) (v ^ (n-1)*g v) v := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  have ha : DifferentiableOn ℂ (fun z ↦ z ^ (n-1)*g z) (ball 0 r) :=
    fun z hz ↦ (((differentiableAt_id.pow (n-1)).mul
      (h z hz).differentiableAt)).differentiableWithinAt
  obtain ⟨P,hP₀,hP⟩ := ha.isExactOn_ball.with_val_at 0 0
  have hd : ∀ᶠ v in 𝓝 (0:ℂ), HasDerivAt P (v ^ (n-1)*g v) v :=
    (eventually_mem_set.mpr (ball_mem_nhds _ hr)).mono hP
  have hp : AnalyticAt ℂ P 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hd.mono fun _ hv ↦ hv.differentiableAt)
  have horder : analyticOrderAt (deriv P) 0 = ↑(n-1) := by
    refine hp.deriv.analyticOrderAt_eq_natCast.mpr ⟨g,hg,hg₀,?_⟩
    filter_upwards [hd] with v hv
    rw [hv.deriv,sub_zero,smul_eq_mul]
  have hord := hp.analyticOrderAt_deriv_add_one
  rw [horder,hP₀,← Nat.cast_add_one,Nat.sub_add_cancel hn] at hord
  simp only [sub_zero] at hord
  obtain ⟨f,hf,hf₀,he⟩ := hp.analyticOrderAt_eq_natCast.mp hord.symm
  obtain ⟨a,ha'⟩ := local_kth_root hn hf hf₀
  have haa : AnalyticAt ℂ a 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (ha'.mono fun _ hv ↦ hv.1)
  have ha₀ : a 0 ≠ 0 := fun h ↦ hf₀ (by rw [← ha'.self_of_nhds.2,h,zero_pow hn.ne'])
  let u := fun x : ℂ ↦ x * a x
  have hu : AnalyticAt ℂ u 0 := analyticAt_id.mul haa
  have he' : P =ᶠ[𝓝 0] fun x ↦ u x ^ n := by
    filter_upwards [ha',he] with x hx hx'
    simp only [u,mul_pow,hx.2,hx',sub_zero,smul_eq_mul]
  refine ⟨u,hu,by simp [u],?_,?_⟩
  · have h₁ := (hasDerivAt_id' (0:ℂ)).mul haa.differentiableAt.hasDerivAt
    simp only [one_mul,zero_mul,add_zero] at h₁
    exact h₁.deriv.trans_ne ha₀
  filter_upwards [hd,eventually_eventually_nhds.mpr he'] with x hx hx'
  exact hx.congr_of_eventuallyEq (Filter.EventuallyEq.symm hx')

theorem inverse_monomial_primitive (hn : 0 < n) (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 ≠ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      (∃ r : ℝ, 0 < r ∧ Set.InjOn ψ (ball 0 r)) ∧
      ∀ᶠ u in 𝓝 (0:ℂ), (ψ u) ^ (n-1) * g (ψ u) * deriv ψ u = (n:ℂ) * u ^ (n-1) := by
  obtain ⟨f,hf,hf₀,hf',he⟩ := monomial_primitive hn hg hg₀
  let ψ := hf.hasStrictDerivAt.localInverse f _ _ hf'
  have hψ : AnalyticAt ℂ ψ (f 0) := hf.analyticAt_localInverse hf'
  have h₁ : ∀ᶠ v in 𝓝 (0:ℂ), ψ (f v) = v := hf.hasStrictDerivAt.eventually_left_inverse hf'
  have h₂ : ∀ᶠ u in 𝓝 (f 0), f (ψ u) = u := hf.hasStrictDerivAt.eventually_right_inverse hf'
  have h₀ : ψ 0 = 0 := by simpa only [hf₀] using h₁.self_of_nhds
  rw [hf₀] at hψ h₂
  refine ⟨ψ,hψ,h₀,?_,?_⟩
  · obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp h₂
    exact ⟨r,hr,fun x hx y hy heq ↦ (h x hx).symm.trans ((congrArg f heq).trans (h y hy))⟩
  have ht : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [h₀] using hψ.continuousAt.tendsto
  filter_upwards [ht.eventually he,hψ.eventually_analyticAt,eventually_eventually_nhds.mpr h₂]
    with u hu hu' hu''
  have hh := hu.comp u hu'.differentiableAt.hasDerivAt
  have hh' : (fun x ↦ x ^ n) =ᶠ[𝓝 u] (fun v ↦ f v ^ n) ∘ ψ :=
    hu''.mono fun _ heq ↦ congrArg (· ^ n) heq.symm
  exact (hh.congr_of_eventuallyEq hh').unique (hasDerivAt_pow n u)

end HeunSpectralTrees.Selection
