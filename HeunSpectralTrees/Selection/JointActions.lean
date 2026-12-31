module

public import HeunSpectralTrees.Selection.JointScale

/-!
# Simultaneous local coordinates for the heights and terminal coefficients
-/

@[expose] public section

open Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {ι : Type*}

def wins (i : ι) (z : ι → ℂ) : Prop := ∀ j, j ≠ i → (z j).re < (z i).re

theorem wins_best {z : ι → ℂ} {i : ι} {m : ℝ}
    (h : IsGreatest (range fun j ↦ (z j).re) m) (hi : wins i z) (j : ι) :
    (z j).re = m ↔ j = i := by
  have hb : (z i).re ≤ m := h.2 (mem_range_self _)
  have hl (l : ι) (he : (z l).re = m) : l = i :=
    by_contradiction fun hn ↦ ((hi l hn).trans_le hb).ne he
  refine ⟨hl j,?_⟩
  rintro rfl
  obtain ⟨l,he⟩ := h.1
  rw [← hl l he]
  exact he

variable {k : ℕ} {X : Fin (k+1) → ℂ}

theorem marked_actions (hk : 2 ≤ k) (hx : divisorProduct X ≠ 0)
    [Fintype {γ // RayAt (X,(0:ℂ)) γ}] :
    ∃ A : (Fin (k+1) → ℂ) → {γ // RayAt (X,(0:ℂ)) γ} → ℂ,
      AnalyticAt ℂ A X ∧ Function.Surjective (fderiv ℂ A X) ∧
      (∀ i j, (A X i).re = (A X j).re) ∧
      (∀ i, Complex.exp (A X i) = terminalCoefficient i.val) ∧
      ∀ᶠ Y in 𝓝 X, (Y ∈ oneRayRoots k ↔ strictWinner (A Y)) ∧
        ∀ i, wins i (A Y) → rayEnds Y = {Complex.exp (A Y i)} := by
  let p : Marked k := (X,0)
  let I := {γ // RayAt p γ}
  have hk' : 0 < k := by omega
  have hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k :=
    regular_multiplicity hk (divisor_ne_zero.mp hx).2
  have ht : (rootPolynomial p.1).eval p.2 ≠ 0 := divisor_nonroot hx
  obtain ⟨P,h₀,hp,h⟩ := selected_actions hk' hm ht
  have hv := eventually_all.mpr fun γ : I ↦ action_variation γ.property hk' hm ht h₀ hp
  obtain ⟨s,hs,hs',hs₀⟩ := (h.and (hv.and (eventually_gt_atTop 0))).exists
  choose F g hF using fun γ : I ↦ hs γ.val γ.property
  have hA (γ) := (hF γ).1
  have ha (γ) := (hA γ).1
  have hd (γ) := hs' γ _ (hA γ)
  have hr (γ) := (hA γ).2.2.1.self_of_nhds γ.property
  let f := fun i : I ↦ onCentres id 0 (F i)
  have he : p.1 = X ∘ id := rfl
  have hc (i) : AnalyticAt ℂ (f i) X := (centres_chain he (ha i)).1
  have hj := centres_surjective (fun γ : I ↦ γ.property) Subtype.val_injective hk'
    hm ht Function.surjective_id he ha hd
  refine ⟨fun Y i ↦ f i Y,AnalyticAt.pi hc,?_,fun i j ↦ (hr i).trans (hr j).symm,?_,?_⟩
  · rw [fderiv_pi (φ := f) (fun i ↦ (hc i).differentiableAt)]
    exact hj
  · intro i
    exact (hF i).2.2.2.2.2.2.self_of_nhds i.val i.property (hF i).2.2.1.symm
  have hT : Tendsto (fun Y ↦ (Y,(0:ℂ))) (𝓝 X) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hT.eventually (action_envelope hk' hm ht hA),
    hT.eventually (selected_tie hk' hm ht hs₀ hF),
    hT.eventually (selected_correspondence hk' hm ht hs₀ hF),
    hT.eventually (eventually_all.mpr (fun i ↦ (hF i).2.2.2.2.2.2)),
    (divisor_analytic X).continuousAt.eventually_ne hx] with Y hmax htie hcor hexp hdiv
  have hwin := (not_congr htie).trans (strictWinner_iff hmax).symm
  refine ⟨⟨fun h ↦ hwin.mp h.2,fun h ↦ ⟨hdiv,hwin.mpr h⟩⟩,?_⟩
  intro i hi
  have hbest := wins_best (z := fun j ↦ F j (Y,0)) hmax (i := i) hi
  ext z
  constructor
  · rintro ⟨δ,hδ,rfl⟩
    obtain ⟨j,hj,_⟩ := hcor.2.1 δ hδ
    have hji := (hbest j).mp ((hcor.2.2 j).mpr
      ⟨δ,⟨hδ,hj⟩,fun η hη ↦ hη.1.eq_of_meeting hδ hk' (natDegree_rootPolynomial Y)
        (regular_multiplicity hk (divisor_ne_zero.mp hdiv).2) hs₀ hs₀ (hη.2.trans hj.symm)⟩)
    subst j
    exact (hexp i δ hδ hj).symm
  · rintro rfl
    obtain ⟨δ,⟨hδ,hj⟩,_⟩ := (hcor.2.2 i).mp ((hbest i).mpr rfl)
    exact ⟨δ,hδ,(hexp i δ hδ hj).symm⟩

end HeunSpectralTrees.Selection
