module

public import HeunSpectralTrees.Main.MarkRotation

/-! # Detecting the surviving marks by their terminal coefficients -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Energy Set Filter Topology Complex
open scoped Classical
variable {k : ℕ} {p : Marked k}

theorem common_labels (hk : 0 < k) (hr : RegularMark p)
    {P : Marked k × ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    {F z : {γ // RayAt p γ} → Marked k → ℂ}
    (h : ∀ i, SelectedAction p i.val P s (F i) (z i)) :
    ∀ᶠ q in 𝓝 p, ∃ θ : ℝ, ∀ i δ, RayAt q δ →
      exp (F i q) = terminalCoefficient δ →
      ∀ a : ℝ, Starts i.val p.2 a ↔ Starts δ q.2 (a+θ) := by
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial _) hr.1 hr.2).2.1
  obtain ⟨g,τ,hτ,hg⟩ := rotation_chart hk hr
  let L := sampleLabel k g τ
  let V (i : {γ // RayAt p γ}) := {r : Marked k × (ℝ → ℂ) | RotationChart r.1 g τ →
    RayAt r.1 r.2 → L r = L (p,i.val) ∧ r.2 s = z i r.1}
  have hv (γ : ℝ → ℂ) (hγ : RayAt p γ) : (p,γ) ∈ ⋃ i, interior (V i) := by
    let i : {γ // RayAt p γ} := ⟨γ,hγ⟩
    refine mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(hg.self_of_nhds.locally_constant hτ hγ),(h i).2.2.2.2.1] with r he hz
    exact fun h₁ h₂ => ⟨he h₁ h₂,hz h₂⟩
  have hc := eventually_labelled_rays hk hr.1
    (V := ⋃ i, interior (V i)) (isOpen_iUnion fun _ => isOpen_interior) hv
  filter_upwards [hg,hc,chart_of_selected hk hr hs h,
    eventually_all.mpr fun i => (h i).2.2.2.2.2.2] with q hq hq' hF he
  obtain ⟨θ,hθ⟩ := hg.self_of_nhds.rotate hq hk hτ
  refine ⟨θ,?_⟩
  intro i δ hδ hi
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hq' _ hδ)
  have h₁ := interior_subset hj hq hδ
  have heq := hF.inj (hi.trans (he j _ hδ h₁.2).symm)
  subst i
  exact hθ _ _ j.property hδ h₁.1

theorem rotating_chart (hk : 0 < k) (hr : RegularMark p) :
    ∃ F : {γ // RayAt p γ} → Marked k → ℂ,
      (∀ i, exp (F i p) = terminalCoefficient i.val) ∧
      (∀ i, (F i p).re = metricHeight k (rootPolynomial p.1) p.2) ∧
      (∀ i, FirstVariation p i.val (F i)) ∧
      ∀ᶠ q in 𝓝 p, Chart F q ∧
        ∃ θ : ℝ, ∀ i δ, RayAt q δ → exp (F i q) = terminalCoefficient δ →
          ∀ a : ℝ, Starts i.val p.2 a ↔ Starts δ q.2 (a+θ) := by
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial _) hr.1 hr.2).2.1
  obtain ⟨P,h₀,hp,h⟩ := selected_actions hk hr.1 hr.2
  have hv := eventually_all.mpr fun i : {γ // RayAt p γ} =>
    action_variation i.property hk hr.1 hr.2 h₀ hp
  obtain ⟨s,hs,hs',hs₀⟩ := (h.and (hv.and (eventually_gt_atTop 0))).exists
  choose F g hF using fun i : {γ // RayAt p γ} => hs i.val i.property
  exact ⟨F,fun i => (hF i).2.2.2.2.2.2.self_of_nhds _ i.property (hF i).2.2.1.symm,
    fun i => (hF i).1.2.2.1.self_of_nhds i.property,fun i => hs' i _ (hF i).1,
    (chart_of_selected hk hr hs₀ hF).and (common_labels hk hr hs₀ hF)⟩

end HeunSpectralTrees.Transfer
