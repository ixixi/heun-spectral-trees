module

public import HeunSpectralTrees.Selection.BarrierFibre
public import HeunSpectralTrees.Selection.BarrierMaximum
public import HeunSpectralTrees.Selection.BarrierRigidity

/-!
# At a maximum the differential of the joint action is a bijection
-/

@[expose] public noncomputable section

open Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ι : Type*} [Fintype ι] {X Y : Fin (k+1) → ℂ}
    {A : (Fin (k+1) → ℂ) → ι → ℂ}

theorem maximal_tie_card (hy : Y ∈ closure (connectedComponentIn (oneRayRoots k) X))
    (hd : divisorProduct Y ≠ 0)
    (hm : IsMaxOn barrierValue (closure (connectedComponentIn (oneRayRoots k) X)) Y)
    (ha : AnalyticAt ℂ A Y) (hs : Function.Surjective (fderiv ℂ A Y))
    (he : ∀ i j, (A Y i).re = (A Y j).re)
    (hD : ∀ᶠ Z in 𝓝 Y, Z ∈ oneRayRoots k ↔ strictWinner (A Z))
    (hh : ∀ᶠ Z in 𝓝 Y, A Z = A Y → metricHeight k (rootPolynomial Z) 0 =
      metricHeight k (rootPolynomial Y) 0) :
    Nat.card ι = k+1 := by
  obtain ⟨G,h₀,hg,hl,hr⟩ := analytic_fibre_section ha hs
  have hc := fibre_closure ha hg h₀ hl hr he hD hy
  let g := fun Z ↦ G (Z,A Y)
  have hga : AnalyticAt ℂ g Y := hg.comp (f := fun Z ↦ (Z,A Y)) (analyticAt_id.prod analyticAt_const)
  have ht : Tendsto g (𝓝 Y) (𝓝 Y) := by
    have h : g Y = Y := h₀
    have ht := hga.continuousAt.tendsto
    rwa [h] at ht
  have hv : ∀ᶠ Z in 𝓝 Y, A (g Z) = A Y := by
    have ht' : ContinuousAt (fun Z ↦ (Z,A Y)) Y := continuousAt_id.prodMk_nhds continuousAt_const
    exact ht'.eventually hr
  have hmax : ∀ᶠ Z in 𝓝 Y, ‖weightedRoots (g Z)‖ ≤ ‖weightedRoots Y‖ := by
    filter_upwards [hv,ht.eventually hh,ht.eventually hc] with Z hz hh' hc'
    have h : barrierValue (g Z) ≤ barrierValue Y := hm (hc' hz)
    rw [barrierValue,barrierValue,hh' hz] at h
    exact (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp h
  have hi := fibre_injective ha hg hl (weighted_maximum hd hga h₀ hmax)
  have h := (LinearEquiv.ofBijective (fderiv ℂ A Y).toLinearMap ⟨hi,hs⟩).finrank_eq
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at h
  exact Nat.card_eq_fintype_card.trans h.symm

end HeunSpectralTrees.Selection
