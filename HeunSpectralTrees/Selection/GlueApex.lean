module

public import HeunSpectralTrees.Selection.GluePair
public import HeunSpectralTrees.Geometry.InitialSample
import Mathlib.Tactic.FieldSimp

/-!
# A cone chart common to the two rays
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t : ℂ} {Γ : Bool → ℝ → ℂ}
    {F G : ℂ → ℂ}

structure ApexChart (ξ : Fin (k+1) → ℂ) (t : ℂ) (F G : ℂ → ℂ) : Prop where
  base : F t = 0
  inverse_base : G 0 = t
  regular : deriv F t ≠ 0
  local_left : ∀ᶠ z in 𝓝 t, AnalyticAt ℂ F z ∧ G (F z) = z ∧
    (coneExponent k:ℂ)^k * F z * deriv F z ^ k = (z-t)/(rootPolynomial ξ).eval z
  local_right : ∀ᶠ w in 𝓝 (0:ℂ), AnalyticAt ℂ G w ∧ F (G w) = w ∧
    (G w-t)/(rootPolynomial ξ).eval (G w) * deriv G w ^ k = (coneExponent k:ℂ)^k * w

theorem apex_chart (hk : 0 < k) (hq : (rootPolynomial ξ).eval t ≠ 0) :
    ∃ F G, ApexChart ξ t F G := by
  let p : Marked k := (ξ,t)
  obtain ⟨U,V,h₀,hv,hu,hV⟩ := cone_patch (p := p) hk hq
  let F := fun z ↦ U (p,z)
  let G := fun z ↦ V (p,z)
  have ha : AnalyticAt ℂ F t := analytic_at_slice hu.self_of_nhds.1
  have he : AnalyticAt ℂ G (F t) := by
    rw [show F t = 0 from h₀ p]
    exact analytic_at_slice hV.self_of_nhds.1
  have hi : G ∘ F =ᶠ[𝓝 t] id :=
    ((((continuous_const (y := p)).prodMk continuous_id).tendsto t).eventually hu).mono fun _ h ↦ h.2.1
  have hd := he.differentiableAt.hasDerivAt.comp t ha.differentiableAt.hasDerivAt
  have hn := right_ne_zero_of_mul ((hd.unique ((hasDerivAt_id t).congr_of_eventuallyEq hi)).trans_ne
    one_ne_zero)
  refine ⟨F,G,h₀ p,hv.self_of_nhds,hn,?_,?_⟩
  · filter_upwards [(((continuous_const (y := p)).prodMk continuous_id).tendsto t).eventually hu]
      with z hz
    exact ⟨analytic_at_slice hz.1,hz.2⟩
  · filter_upwards [(((continuous_const (y := p)).prodMk continuous_id).tendsto 0).eventually hV]
      with z hz
    exact ⟨analytic_at_slice hz.1,hz.2⟩

theorem ApexChart.along {γ : ℝ → ℂ} (h : ApexChart ξ t F G) (hγ : IsShortestRay k (rootPolynomial ξ) t γ)
    (hk : 0 < k) (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), F (γ s) ^ (k+1) = (s:ℂ)^k := by
  have hg := hγ.2.1.tendsto 0
  rw [hγ.1 _ le_rfl] at hg
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp (hg.eventually h.local_left)
  obtain ⟨τ,hτ,ht⟩ := exists_between hr
  have hb' (s) (hs : s ∈ Icc 0 τ) := hb s
    (show s ∈ Metric.ball (0:ℝ) r by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
      exact hs.2.trans_lt ht)
  filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
  exact hγ.cone_power hk (natDegree_rootPolynomial ξ) (monic_rootPolynomial ξ) hm hτ h.base
    (fun x hx ↦ (hb' x hx).1) (fun x hx ↦ (hb' x (Ioo_subset_Icc_self hx)).2.2) hs

end HeunSpectralTrees.Selection
