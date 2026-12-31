module

public import HeunSpectralTrees.Main.SimpleLabel

/-! # Persistence of uniqueness when the roots vary together -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open MeasureTheory Set Filter Metric Polynomial Geometry
open scoped Topology

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {a : ℂ} {γ : ℝ → ℂ}
  {g : ℂ → ℂ} {τ : ℝ}

theorem common_simple_chart (hk : 1 < k)
    (hin : Function.Injective ξ) (i : Fin (k+1)) :
    ∃ g : ℂ → ℂ, ∃ τ > (0:ℝ), ∀ᶠ η in 𝓝 ξ, ∀ γ, IsShortestRay k (rootPolynomial η) (η i) γ →
      ∀ s ∈ Icc 0 τ, (fixedPart (η ∘ i.succAbove)).eval (γ s) ∈ rootChart k g := by
  let A := (fixedPart (ξ ∘ i.succAbove)).eval (ξ i)
  have ha : A ≠ 0 := (regular_at_label hk hin i).nonzero
  have hk' : 0 < k := by omega
  obtain ⟨g,hg⟩ := local_kth_root hk' (show AnalyticAt ℂ (fun z : ℂ => z) A from analyticAt_id) ha
  have hV : rootChart k g ∈ 𝓝 A := by
    have hag : AnalyticAt ℂ g A := Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hg.mono fun _ h => h.1)
    filter_upwards [hg,eventually_ne_nhds ha,hag.eventually_analyticAt] with w hw hw' hwg
    exact ⟨hwg,hw.2,fun h => hw' (hw.2.symm.trans (by rw [h,zero_pow hk'.ne']))⟩
  let f := fun p : (Fin (k+1) → ℂ) × ℂ => (fixedPart (p.1 ∘ i.succAbove)).eval p.2
  have hc : Continuous f := by
    simp only [f,fixedPart_eval,Function.comp_apply]
    fun_prop
  have hn := (hc.tendsto (ξ,ξ i)).eventually hV
  rw [nhds_prod_eq] at hn
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_prod_iff.mp hn
  obtain ⟨r,hr,hV'⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨τ,hτ,h⟩ := uniform_start hk' (injective_multiplicity hk hin) (ξ i) hr
  refine ⟨g,τ,hτ,?_⟩
  have hp : Tendsto (fun η : Fin (k+1) → ℂ => (η,η i)) (𝓝 ξ) (𝓝 (ξ,ξ i)) :=
    tendsto_id.prodMk_nhds ((continuous_apply i).tendsto ξ)
  filter_upwards [hp.eventually h,hU] with η he hu δ hδ s hs
  exact hsub (show (η,δ s) ∈ U ×ˢ V from ⟨hu,hV' (he δ hδ s hs)⟩)

theorem some_label_nearby (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial ξ).rootMultiplicity z < k)
    (hγ : IsShortestRay k (rootPolynomial ξ) a γ)
    (hu : ¬ IsTie k (rootPolynomial ξ) a)
    (hτ : 0 < τ) (U : Set ℂ) (hU : U ∈ 𝓝 (deriv γ τ)) :
    ∀ᶠ p in 𝓝 (ξ,a), ∀ δ, IsShortestRay k (rootPolynomial p.1) p.2 δ → deriv δ τ ∈ U := by
  let R := {q : Marked k × (ℝ → ℂ) | RayAt q.1 q.2}
  let q : Marked k × (ℝ → ℂ) := ((ξ,a),γ)
  have he : ∀ᶠ x in 𝓝[R] q, RayAt x.1 x.2 := self_mem_nhdsWithin
  have hh := moving_ray_velocity (p := (ξ,a)) hγ hk hm hτ
    continuous_fst.continuousWithinAt.tendsto continuous_snd.continuousWithinAt.tendsto
    he tendsto_const_nhds
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hh.eventually hU)
  have h₀ (δ : ℝ → ℂ) (hδ : IsShortestRay k (rootPolynomial ξ) a δ) :
      ((ξ,a),δ) ∈ interior V := by
    rw [show δ = γ from by_contra fun hn => hu ⟨δ,γ,hδ,hγ,hn⟩]
    exact mem_interior_iff_mem_nhds.mpr hV
  filter_upwards [eventually_labelled_rays hk hm isOpen_interior h₀] with p hp δ hδ
  exact hsub (show (p,δ) ∈ V ∩ R from ⟨interior_subset (hp _ hδ),hδ⟩)
end HeunSpectralTrees.Planar
