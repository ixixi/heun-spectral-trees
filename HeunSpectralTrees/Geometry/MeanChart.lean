module

public import HeunSpectralTrees.Geometry.PowerMean
public import HeunSpectralTrees.Geometry.Regular
import Mathlib.Tactic.Linarith

/-! # Simultaneous radial primitives in a holomorphic family -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {p : E} {F : E × ℂ → ℂ} {b : ℝ}

theorem analytic_root {A : E → ℂ} {k : ℕ} (hk : 0 < k)
    (ha : AnalyticAt ℂ A p) (hn : A p ≠ 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ q in 𝓝 p, g q ^ k = A q := by
  obtain ⟨h,hh⟩ := local_kth_root hk
    (show AnalyticAt ℂ (fun z : ℂ => z) (A p) from analyticAt_id) hn
  have hag : AnalyticAt ℂ h (A p) := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hh.mono fun _ hu => hu.1)
  exact ⟨h ∘ A,hag.comp ha,(ha.continuousAt.eventually hh).mono fun _ hu => hu.2⟩

theorem analytic_at_slice {q : E × ℂ} (h : AnalyticAt ℂ F q) :
    AnalyticAt ℂ (fun z => F (q.1,z)) q.2 :=
  h.comp (f := fun z => (q.1,z)) (analyticAt_const.prod analyticAt_id)

theorem powerMean_chart (hF : AnalyticAt ℂ F (p,0)) (hb : 0 ≤ b) :
    ∃ H : E × ℂ → ℂ, AnalyticAt ℂ H (p,0) ∧
      ∀ᶠ q in 𝓝 (p,(0:ℂ)), (b+1:ℂ) * H q +
        q.2 * deriv (fun z => H (q.1,z)) q.2 = F q := by
  let H := fun q : E × ℂ => powerMean b (fun z => F (q.1,z)) q.2
  have hH : AnalyticAt ℂ H (p,0) := analytic_powerMean hF hb
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hF.eventually_analyticAt
  refine ⟨H,hH,?_⟩
  filter_upwards [hH.eventually_analyticAt,ball_mem_nhds (p,(0:ℂ)) (half_pos hr)] with q hq hnear
  apply powerMean_identity hb _ (analytic_at_slice hq).differentiableAt
  intro t ht
  apply (analytic_at_slice (q := (q.1,(t:ℂ)*q.2)) (h ?_)).continuousAt
  rw [mem_ball,Prod.dist_eq,dist_zero_right] at hnear
  rw [Prod.dist_eq,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h₁ : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
  exact max_lt ((max_lt_iff.mp hnear).1.trans (half_lt_self hr))
    ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans_lt
      (by linarith [(max_lt_iff.mp hnear).2]))

theorem regular_primitive (hF : AnalyticAt ℂ F (p,0)) :
    ∃ H : E × ℂ → ℂ, AnalyticAt ℂ H (p,0) ∧ (∀ u, H (u,0) = 0) ∧
      ∀ᶠ q in 𝓝 (p,(0:ℂ)), HasDerivAt (fun z => H (q.1,z)) (F q) q.2 := by
  obtain ⟨H,hH,h⟩ := powerMean_chart hF (b := 0) le_rfl
  refine ⟨fun q => q.2 * H q,((ContinuousLinearMap.snd ℂ E ℂ).analyticAt _).mul hH,
    fun u => zero_mul _,?_⟩
  filter_upwards [hH.eventually_analyticAt,h] with q hq he
  have hh := (hasDerivAt_id' q.2).mul (analytic_at_slice hq).differentiableAt.hasDerivAt
  simp only [Complex.ofReal_zero,zero_add] at he
  rw [he] at hh
  exact hh

end HeunSpectralTrees.Geometry
