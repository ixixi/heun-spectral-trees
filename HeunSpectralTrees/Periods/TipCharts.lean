module

public import HeunSpectralTrees.Periods.MoveTip
public import Mathlib.Analysis.Convex.MetricSpace
import Mathlib.Tactic.Ring

/-! # Analytic factors near the moving endpoint -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {w t s : ℂ} {Q : ℂ[X]} {r : ℝ}

theorem local_lift (hk : 0 < k) {c : ℂ} {f : ℂ → ℂ} (h : AnalyticAt ℂ f t)
    (hn : f t ≠ 0) (hc : c^k = f t) :
    ∃ g : ℂ → ℂ, g t = c ∧ ∀ᶠ z in 𝓝 t, AnalyticAt ℂ g z ∧ g z ^ k = f z := by
  let p := fun u : ℂ => u^k
  have ha : AnalyticAt ℂ p c := analyticAt_id.pow k
  have hne : c ≠ 0 := by intro e; apply hn; rw [← hc,e,zero_pow hk.ne']
  have hd : deriv p c ≠ 0 := by
    rw [show deriv p c = (k:ℂ)*c^(k-1) from (hasDerivAt_pow k c).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (pow_ne_zero _ hne)
  let i := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hi : AnalyticAt ℂ i (p c) := ha.analyticAt_localInverse hd
  have hr : ∀ᶠ z in 𝓝 (p c), i z ^ k = z := ha.hasStrictDerivAt.eventually_right_inverse hd
  have hl : i (p c) = c := ha.hasStrictDerivAt.eventually_left_inverse hd |>.self_of_nhds
  have he : p c = f t := hc
  rw [he] at hi hr hl
  exact ⟨i ∘ f,hl,(hi.comp h).eventually_analyticAt.and (h.continuousAt.eventually hr)⟩

theorem spatial_factor (hk : 0 < k) (hQ : Q.eval t ≠ 0) :
    ∃ (F : ℂ → ℂ) (R : ℝ), 0 < R ∧
      ∀ z ∈ closedBall t R, AnalyticAt ℂ F z ∧ Q.eval z * F z ^ k = 1 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq ((Q.eval t)⁻¹) hk
  have ha : AnalyticAt ℂ (fun z => Q.eval z) t := analyticAt_id.aeval_polynomial Q
  obtain ⟨F,_,hf⟩ := local_lift hk (ha.inv hQ) (inv_ne_zero hQ) hc
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.mem_iff.mp
    (hf.and (ha.continuousAt.eventually_ne hQ))
  refine ⟨F,R,hR,fun z hz => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hr hz
  exact ⟨h₁,h₂.symm ▸ mul_inv_cancel₀ h₃⟩

theorem departure_factor (hk : 2 ≤ k) {c : ℂ} (h : w-t ≠ 0) (hc : c^k = w-t) :
    ∃ G : ℂ → ℂ, G t = c ∧ ∀ᶠ s in 𝓝 t, w-s ≠ 0 ∧ G s ^ k = w-s ∧
      HasDerivAt G (-(k:ℂ)⁻¹*G s/(w-s)) s := by
  have ha : AnalyticAt ℂ (fun s => w-s) t := analyticAt_const.sub analyticAt_id
  obtain ⟨G,hG,hg⟩ := local_lift (by omega : 0 < k) ha h hc
  refine ⟨G,hG,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hg,ha.continuousAt.eventually_ne h] with s hs hu
  refine ⟨hu,hs.self_of_nhds.2,cover_parameter_derivative (Q := 1) hk hu
    hs.self_of_nhds.1.differentiableAt ?_⟩
  filter_upwards [hs] with v hv
  rw [eval_one,one_mul]
  exact hv.2

theorem tip_segment (k : ℕ) (w s : ℂ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    tipZ k w s x ∈ segment ℝ s w := by
  rw [segment_eq_image']
  refine ⟨x^k,⟨pow_nonneg hx.1 _,pow_le_one₀ hx.1 hx.2⟩,?_⟩
  simp [tipZ,Complex.real_smul]

end HeunSpectralTrees.Periods
