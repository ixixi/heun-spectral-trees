module

public import HeunSpectralTrees.Geometry.JointEnd

/-! # Uniform punctured disks for the end coordinate and its inverse -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Filter Polynomial Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k}

def EndPatch (k : ℕ) (Q : Polynomial ℂ) (t : ℂ) (P G : ℂ → ℂ) (r ρ : ℝ) : Prop :=
  P 0 = 0 ∧ G 0 = 0 ∧
  (∀ w ∈ ball (0:ℂ) r, AnalyticAt ℂ P w ∧
    HasDerivAt P (dslope (endFactor k Q t) 0 w) w ∧
    G (endMap P w) = w ∧ endMap P w ∈ ball (0:ℂ) ρ) ∧
  ∀ z ∈ ball (0:ℂ) ρ, AnalyticAt ℂ G z ∧ endMap P (G z) = z ∧
    HasDerivAt P (dslope (endFactor k Q t) 0 (G z)) (G z)

theorem product_radius {E : Type*} [TopologicalSpace E] {u : E} {H : E × ℂ → Prop}
    (h : ∀ᶠ q in 𝓝 (u,(0:ℂ)), H q) :
    ∃ r > 0, ∀ᶠ v in 𝓝 u, ∀ z ∈ ball (0:ℂ) r, H (v,z) := by
  rw [nhds_prod_eq] at h
  obtain ⟨V,hV,B,hB,h⟩ := eventually_prod_iff.mp h
  obtain ⟨r,hr,hr'⟩ := eventually_nhds_iff_ball.mp hB
  exact ⟨r,hr,hV.mono fun _ hh z hz => h hh (hr' z hz)⟩

theorem end_patch (p : Marked k) :
    ∃ (P G : Marked k × ℂ → ℂ) (r ρ : ℝ), 0 < r ∧ 0 < ρ ∧
      (∀ q, P (q,0) = 0) ∧
      (∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ P q ∧
        HasDerivAt (fun z => P (q.1,z))
          (dslope (endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2) ∧
      ∀ᶠ q in 𝓝 p, EndPatch k (rootPolynomial q.1) q.2
        (fun z => P (q,z)) (fun z => G (q,z)) r ρ := by
  obtain ⟨P,h₀,hP⟩ := joint_end_primitive p
  let F := fun q : Marked k × ℂ => q.2 * Complex.exp (P q)
  have hf : AnalyticAt ℂ F (p,0) :=
    ((ContinuousLinearMap.snd ℂ (Marked k) ℂ).analyticAt _).mul hP.self_of_nhds.1.cexp'
  have hz : F (p,0) = 0 := zero_mul _
  have hen : deriv (fun z => F (p,z)) 0 ≠ 0 := by
    change deriv (endMap (fun z => P (p,z))) 0 ≠ 0
    have hd := endMap_deriv (monic_rootPolynomial p.1) hP.self_of_nhds.2
    exact hd.deriv.trans_ne (mul_ne_zero (Complex.exp_ne_zero _)
      ((endFactor_zero k (monic_rootPolynomial _) _).trans_ne one_ne_zero))
  obtain ⟨G,hg₀,hg,hgf,hfg⟩ := analytic_chart_inverse hf hen
  rw [hz] at hg₀ hg hfg
  have ht : Tendsto (chartMap G) (𝓝 (p,0)) (𝓝 (p,0)) := by
    simpa only [chartMap,hg₀] using (analytic_chartMap hg).continuousAt.tendsto
  obtain ⟨ρ,hρ,hG⟩ := product_radius
    (hg.eventually_analyticAt.and (hfg.and (ht.eventually hP)))
  have ht' : Tendsto F (𝓝 (p,0)) (𝓝 0) := by
    simpa only [hz] using hf.continuousAt.tendsto
  obtain ⟨r,hr,hF⟩ := product_radius (hP.and (hgf.and (ht'.eventually (ball_mem_nhds _ hρ))))
  refine ⟨P,G,r,ρ,hr,hρ,h₀,hP,?_⟩
  filter_upwards [hG,hF] with q hg' hf'
  refine ⟨h₀ _,?_,?_,?_⟩
  · have h := (hf' 0 (mem_ball_self hr)).2.1
    change G (q,0 * Complex.exp (P (q,0))) = 0 at h
    rwa [zero_mul] at h
  · intro w hw
    obtain ⟨⟨ha,hd⟩,he,hh⟩ := hf' w hw
    exact ⟨analytic_at_slice ha,hd,he,hh⟩
  · intro z hz'
    obtain ⟨ha,he,_,hd⟩ := hg' z hz'
    exact ⟨analytic_at_slice ha,he,hd⟩

end HeunSpectralTrees.Geometry
