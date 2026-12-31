module

public import HeunSpectralTrees.Main.CornerAngle

/-! # A terminal coefficient for every winning branch under a moving mark -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real
variable {k : ℕ} {Q : ℂ[X]} {t : ℂ}

structure SideField (k : ℕ) (Q : ℂ[X]) (t : ℂ) (F : LocalRay k Q t → ℂ → ℂ) : Prop where
  analytic : ∀ i, AnalyticAt ℂ (F i) t
  value : ∀ i, (F i t).re = metricHeight k Q t
  variation : ∀ i, HasDerivAt (F i) ((k:ℂ)⁻¹*rayMoment i.val t) t
  height : ∀ᶠ z in 𝓝 t, IsGreatest (range fun i ↦ (F i z).re) (metricHeight k Q z)
  terminal : ∀ i, exp (F i t) = terminalCoefficient i.val
  inj : ∀ᶠ z in 𝓝 t, Function.Injective (fun i ↦ exp (F i z))
  realize : ∀ᶠ z in 𝓝 t, ∀ i, (F i z).re = metricHeight k Q z →
    ∃ γ, IsShortestRay k Q z γ ∧ exp (F i z) = terminalCoefficient γ
  cover : ∀ᶠ z in 𝓝 t, ∀ γ, IsShortestRay k Q z γ →
    ∃ i, exp (F i z) = terminalCoefficient γ
  moving : ∀ᶠ z in 𝓝 t, ∀ i γ, IsShortestRay k Q z γ →
    exp (F i z) = terminalCoefficient γ →
    HasDerivAt (F i) ((k:ℂ)⁻¹*rayMoment γ z) z

theorem exists_sideField (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    ∃ F, SideField k Q t F := by
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have he := rootPolynomial_of_monic hQ hξ
  subst Q
  let p : Marked k := (ξ,t)
  obtain ⟨F,hF,hβ,h₀,hv⟩ := local_chart (p := p) hk ⟨hm,ht⟩
  let l : ℂ → Marked k := fun w ↦ (ξ,w)
  have ha : AnalyticAt ℂ l t := analyticAt_const.prod analyticAt_id
  have hc := ha.continuousAt.eventually hF
  have hd' {z : ℂ} {γ : ℝ → ℂ} {i} (hc' : Chart F (l z))
      (hγ : FirstVariation (l z) γ (F i)) :
      HasDerivAt (F i ∘ l) ((k:ℂ)⁻¹ * rayMoment γ z) z := by
    have hl : HasDerivAt l ((0,1) : Marked k) z :=
      (hasDerivAt_const z ξ).prodMk (hasDerivAt_id' z)
    have h := (hc'.analytic i).differentiableAt.hasFDerivAt.comp_hasDerivAt z hl
    rw [hγ] at h
    simpa only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero,one_mul] using h
  refine ⟨fun i ↦ F i ∘ l, fun i ↦ (hF.self_of_nhds.analytic i).comp (f := l) ha,
    h₀,fun i ↦ hd' hc.self_of_nhds (hv i),hc.mono (fun _ h ↦ h.best),hβ,
    hc.mono (fun _ h ↦ h.inj),hc.mono (fun _ h ↦ h.realize),hc.mono (fun _ h ↦ h.cover),?_⟩
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk
    (natDegree_rootPolynomial ξ) (monic_rootPolynomial ξ) hm ht).2.1
  let := Fintype.ofFinite {γ // RayAt p γ}
  filter_upwards [ha.continuousAt.eventually (eventually_eventually_nhds.mpr hF),
    (rootPolynomial ξ).continuous.continuousAt.eventually_ne ht] with z hz he i γ hγ hi
  exact hd' hz.self_of_nhds (chart_variation hk ⟨hm,he⟩ hz i hγ hi)

end HeunSpectralTrees.Planar
