module

public import HeunSpectralTrees.Geometry.Sample
public import HeunSpectralTrees.Geometry.ConePath
import Mathlib.Tactic.Linarith

/-! # A uniform inverse chart for small arclength samples -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ}

theorem cone_patch (hk : 0 < k) (hq : (rootPolynomial p.1).eval p.2 ≠ 0) :
    ∃ U G : Marked k × ℂ → ℂ, (∀ q, U (q,q.2) = 0) ∧
      (∀ᶠ q in 𝓝 p, G (q,0) = q.2) ∧
      (∀ᶠ q in 𝓝 (p,p.2), AnalyticAt ℂ U q ∧ G (q.1,U q) = q.2 ∧
        (coneExponent k:ℂ)^k * U q * deriv (fun z => U (q.1,z)) q.2 ^ k =
          (q.2-q.1.2) / (rootPolynomial q.1.1).eval q.2) ∧
      ∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ G q ∧ U (q.1,G q) = q.2 ∧
        (G q-q.1.2) / (rootPolynomial q.1.1).eval (G q) *
          deriv (fun z => G (q.1,z)) q.2 ^ k = (coneExponent k:ℂ)^k * q.2 := by
  obtain ⟨R,hr,hn,he⟩ := joint_tip_coordinate hk hq
  let U := tipCoordinate R
  have hu : AnalyticAt ℂ U (p,p.2) := analytic_tipCoordinate hr
  have hz (q : Marked k) : U (q,q.2) = 0 := by simp [U,tipCoordinate]
  have hne : deriv (fun z => U (p,z)) p.2 ≠ 0 := by
    have hd := ((hasDerivAt_id' p.2).sub_const p.2).mul
      (analytic_at_slice hr).differentiableAt.hasDerivAt
    simp only [one_mul,sub_self,zero_mul,add_zero] at hd
    exact hd.deriv.trans_ne hn
  obtain ⟨G,h₀,hg,hgu,hug⟩ := analytic_chart_inverse hu hne
  rw [hz] at h₀ hg hug
  refine ⟨U,G,hz,?_,?_,?_⟩
  · filter_upwards [((continuous_id.prodMk continuous_snd).tendsto p).eventually hgu] with q hh
    change G (q,U (q,q.2)) = q.2 at hh
    rwa [hz] at hh
  · exact hu.eventually_analyticAt.and (hgu.and he)
  · have ht : Tendsto (chartMap G) (𝓝 (p,0)) (𝓝 (p,p.2)) := by
      simpa only [chartMap,h₀] using (analytic_chartMap hg).continuousAt.tendsto
    filter_upwards [hg.eventually_analyticAt,ht.eventually hu.eventually_analyticAt,
      ht.eventually he,eventually_eventually_nhds.mpr hug] with q hg' hu' he' hh
    refine ⟨hg',hh.self_of_nhds,inverse_cone_equation (analytic_at_slice hu') (analytic_at_slice hg') ?_ he'⟩
    exact (((continuous_const (y := q.1)).prodMk continuous_id).tendsto q.2).eventually hh

end HeunSpectralTrees.Geometry
