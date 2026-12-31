module

public import HeunSpectralTrees.Main.RayFrame
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The two sides in a regular coordinate -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Polynomial Geometry Set Filter Topology Complex Metric

variable {x : ℂ} {A W : ℂ → ℂ}

theorem local_banks (ha : AnalyticAt ℂ W x) (hn : deriv W x ≠ 0)
    (h : ∀ᶠ z in 𝓝 x, (W z).im ≠ 0 → HasDerivAt A 0 z) :
    ∃ L R : ℂ, ∀ᶠ z in 𝓝 x,
      (0 < (W z).im → A z = L) ∧ ((W z).im < 0 → A z = R) := by
  let U := ha.hasStrictDerivAt.localInverse W _ x hn
  have hu : AnalyticAt ℂ U (W x) := ha.analyticAt_localInverse hn
  have h₁ : ∀ᶠ z in 𝓝 x, U (W z) = z := ha.hasStrictDerivAt.eventually_left_inverse hn
  have h₂ : ∀ᶠ w in 𝓝 (W x), W (U w) = w := ha.hasStrictDerivAt.eventually_right_inverse hn
  have ht : Tendsto U (𝓝 (W x)) (𝓝 x) :=
    by have ht := hu.continuousAt.tendsto; rwa [h₁.self_of_nhds] at ht
  have hc : ∀ᶠ w in 𝓝 (W x), w.im ≠ 0 → HasDerivAt (A ∘ U) 0 w := by
    filter_upwards [ht.eventually h,h₂,hu.eventually_analyticAt] with w hw' hwu hu'
    intro hne
    have hd := (hw' (by rwa [hwu])).comp w hu'.differentiableAt.hasDerivAt
    rwa [zero_mul] at hd
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp hc
  have hs (s : Set ℂ) (ho : IsOpen s) (hv : Convex ℝ s) (hd : ∀ z ∈ s, z.im ≠ 0) :
      ∃ c : ℂ, ∀ z ∈ ball (W x) r ∩ s, A (U z) = c := by
    exact (isOpen_ball.inter ho).exists_is_const_of_deriv_eq_zero
      ((convex_ball _ _).inter hv).isPreconnected (f := A ∘ U) (𝕜 := ℂ)
      (fun z hz => (hb z hz.1 (hd z hz.2)).differentiableAt.differentiableWithinAt)
      (fun z hz => (hb z hz.1 (hd z hz.2)).deriv)
  obtain ⟨L,hL⟩ := hs {z | 0 < z.im} (isOpen_lt continuous_const continuous_im)
    (convex_halfSpace_gt imLm.isLinear 0) (fun _ hz => ne_of_gt hz)
  obtain ⟨R,hR⟩ := hs {z | z.im < 0} (isOpen_lt continuous_im continuous_const)
    (convex_halfSpace_lt imLm.isLinear 0) (fun _ hz => ne_of_lt hz)
  refine ⟨L,R,?_⟩
  filter_upwards [ha.continuousAt.eventually (ball_mem_nhds _ hr),h₁] with z hz h'
  exact ⟨fun h₀ => h' ▸ hL (W z) ⟨hz,h₀⟩,fun h₀ => h' ▸ hR (W z) ⟨hz,h₀⟩⟩

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ} {a : ℝ}

theorem ray_coordinate (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ha : 0 < a) :
    ∃ W : ℂ → ℂ, W (γ a) = 0 ∧ AnalyticAt ℂ W (γ a) ∧
      (∀ᶠ s in 𝓝 a, W (γ s) = (s-a:ℝ) ∧ deriv W (γ s) * deriv γ s = 1) ∧
      ∀ᶠ z in 𝓝 (γ a), deriv W z ^ k = (z-t) / Q.eval z := by
  obtain ⟨ht,hq⟩ := hγ.regular hk hd hm ha
  obtain ⟨P,h₀,hP⟩ := regular_coordinate hk ht hq
  have hf := hP.mono fun _ h => h.1
  obtain ⟨v,hv,hline⟩ := hγ.local_line hk hd hm ha hf
  have hvel := line_velocity hγ.2.1 hf hline
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hpow : v ^ k = 1 := by
    rw [← hvel.self_of_nhds.2,mul_pow,hP.self_of_nhds.2]
    exact hγ.phase_eq_one hk hd hQ hm ha
  have hp : AnalyticAt ℂ P (γ a) := analyticAt_iff_eventually_differentiableAt.mpr
    (hf.mono fun _ hx => by obtain ⟨_,_,d,hd',_⟩ := hx; exact hd'.differentiableAt)
  refine ⟨fun z => P z/v,by simp [h₀],hp.div_const,?_,?_⟩
  · filter_upwards [hvel,hline] with s hs he
    rw [h₀,sub_zero] at he
    rw [he,mul_div_cancel_right₀ _ hv',deriv_div_const,div_mul_eq_mul_div,
      hs.2,div_self hv']
    exact ⟨rfl,rfl⟩
  filter_upwards [hP] with z hz
  rw [deriv_div_const,div_pow,hpow,div_one,hz.2]

end HeunSpectralTrees.Energy
