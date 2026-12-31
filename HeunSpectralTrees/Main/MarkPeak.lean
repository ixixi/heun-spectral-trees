module

public import HeunSpectralTrees.Main.MarkPenalty
public import HeunSpectralTrees.Main.MarkWeight

/-! # A maximal offending triple must occur at a full tie -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Set Filter Topology Complex
open scoped Classical
variable {k : ℕ} {X : Fin (k+1) → ℂ} {w : ℂ} {N : ℝ}

theorem origin_actions (hk' : 1 < k) (hr : RegularMark (X,(0:ℂ)))
    [Fintype {γ // RayAt (X,(0:ℂ)) γ}] (hw : w ∈ periodSet (X,0)) :
    ∃ (A : (Fin (k+1) → ℂ) → {γ // RayAt (X,(0:ℂ)) γ} → ℂ)
      (R : (Fin (k+1) → ℂ) → ℂ),
      AnalyticAt ℂ A X ∧ Function.Surjective (fderiv ℂ A X) ∧ AnalyticAt ℂ R X ∧ R X = w ∧
        ∀ᶠ Y in 𝓝 X, A Y = A X → R Y ∈ periodSet (Y,0) ∧
          metricHeight k (rootPolynomial Y) 0 = metricHeight k (rootPolynomial X) 0 := by
  have hk : 0 < k := by omega
  obtain ⟨F,h⟩ := branches hk hr
  obtain ⟨R,ha,h₀,hh⟩ := h.period_germ hk' hr hw
  have he : (X,(0:ℂ)).1 = X ∘ id := rfl
  let f := fun i => onCentres id 0 (F i)
  have hc (i) : AnalyticAt ℂ (f i) X :=
    (centres_chain he (h.near.self_of_nhds.1.analytic i)).1
  have hs := centres_surjective (fun i : {γ // RayAt (X,(0:ℂ)) γ} => i.property)
    Subtype.val_injective hk hr.1 hr.2 Function.surjective_id he h.near.self_of_nhds.1.analytic
    h.variation
  have hg : Tendsto (fun Y => (Y,(0:ℂ))) (𝓝 X) (𝓝 (X,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨fun Y i => f i Y,onCentres id 0 R,AnalyticAt.pi hc,?_,(centres_chain he ha).1,h₀,?_⟩
  · rw [fderiv_pi (φ := f) (fun i => (hc i).differentiableAt)]
    exact hs
  · exact hg.eventually hh

theorem raisedPeak.full (hk : 2 ≤ k) (h : raisedPeak N X w) :
    Nat.card {γ // RayAt (X,(0:ℂ)) γ} = k+1 := by
  have hk' : 0 < k := by omega
  have hx := h.1.1
  have hreg := regular_simple hk hx
  have : Finite {γ // RayAt (X,(0:ℂ)) γ} := (shortestRay_count hk' (natDegree_rootPolynomial X)
    (monic_rootPolynomial _) hreg.1 hreg.2).2.1
  let := Fintype.ofFinite {γ // RayAt (X,(0:ℂ)) γ}
  obtain ⟨A,R,ha,hs,hr,hw,hh⟩ := origin_actions hk hreg h.1.2.1
  obtain ⟨G,h₀,hg,hl,hf⟩ := analytic_fibre_section ha hs
  let g := fun Y => G (Y,A X)
  have hga : AnalyticAt ℂ g X :=
    hg.comp (f := fun Y => (Y,A X)) (analyticAt_id.prod analyticAt_const)
  have h0 : g X = X := h₀
  have ht : Tendsto g (𝓝 X) (𝓝 X) := by
    simpa only [h0] using hga.continuousAt.tendsto
  have hv : ∀ᶠ Y in 𝓝 X, A (g Y) = A X :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hf
  have hv' : ∀ᶠ Y in 𝓝 X, divisorProduct (g Y) ≠ 0 ∧ R (g Y) ∈ periodSet (g Y,0) ∧
      metricHeight k (rootPolynomial (g Y)) 0 = metricHeight k (rootPolynomial X) 0 := by
    filter_upwards [hv,ht.eventually hh,ht.eventually ((divisor_analytic X).continuousAt.eventually_ne hx)]
      with Y he hy hd
    exact ⟨hd,hy he⟩
  let f := R ∘ g
  have hfa : AnalyticAt ℂ f X := (show AnalyticAt ℂ R (g X) by rwa [h0]).comp hga
  have hw' : f X = w := by rw [show f X = R (g X) from rfl,h0,hw]
  have hsign : ∀ᶠ Y in 𝓝 X, 0 ≤ (f Y).im := by
    rcases h.2.2 with hp|⟨he,hu⟩
    · have hp' : 0 < (f X).im := hw'.symm ▸ hp
      exact ((Complex.continuous_im.continuousAt.tendsto.comp hfa.continuousAt.tendsto).eventually
        (lt_mem_nhds hp')).mono fun _ hy => le_of_lt hy
    · have he' : (f X).im = 0 := by rw [hw',he]
      have hm : ∀ᶠ Y in 𝓝 X, (f Y).im ≤ (f X).im := hv'.mono fun Y hy =>
        (hu _ hy.1 _ hy.2.1).trans_eq he'.symm
      exact (constant_im_of_localMax hfa hm).mono fun _ hy => (hy.trans he').ge
  have hcost : ∀ᶠ Y in 𝓝 X, cost N (g Y) (f Y) ≤ cost N X (f X) := by
    rw [hw']
    filter_upwards [hv',hsign] with Y hy hi
    exact h.2.1 _ _ ⟨hy.1,hy.2.1,hi⟩
  have hi := fibre_injective ha hg hl
    (tilted_rigidity hk hx N hga hfa h0 (hv'.mono fun _ hy => hy.2.2) hcost)
  have hf' := (LinearEquiv.ofBijective (fderiv ℂ A X).toLinearMap ⟨hi,hs⟩).finrank_eq
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at hf'
  exact Nat.card_eq_fintype_card.trans hf'.symm

end HeunSpectralTrees.Transfer
