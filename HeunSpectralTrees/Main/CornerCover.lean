module

public import HeunSpectralTrees.Main.CornerList
public import HeunSpectralTrees.Main.CornerShape
public import HeunSpectralTrees.Main.CornerSeparate

/-! # Covering a punctured neighborhood of a multiple winner -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial
open scoped Topology Real
variable {k d : ℕ} {Q : ℂ[X]} {t : ℂ} {F : LocalRay k Q t → ℂ → ℂ}
    {σ : Fin d ≃ LocalRay k Q t} {θ : ℕ → ℝ} {z : Fin d → ℝ → ℂ}

theorem nonroot_side_cover [Finite (LocalRay k Q t)] (hF : SideField k Q t F)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (hr : RegularCorner F t) (hs : ∀ i j, IsSide F t i j ↔ Consecutive i j)
    (hl : OutgoingList k Q t d σ θ)
    (he : ∀ i, ∀ᶠ x in 𝓝 t, OnHalf F t (σ i) (σ (nextFin i)) x →
      z i (actionChart (F (σ i)) (F (σ (nextFin i))) t x).im = x)
    {s : ℝ} (hs' : 0 < s) :
    ∀ᶠ w in 𝓝 t, w ∈ spectralTree k Q → w ≠ t → ∃ i, w ∈ z i '' Ioo 0 s := by
  have hv : ∀ᶠ w in 𝓝 t, ∀ i j, (actionChart (F i) (F j) t w).im < s := by
    simp only [eventually_all]
    intro i j
    have hc : ContinuousAt (fun w ↦ (actionChart (F i) (F j) t w).im) t :=
      continuous_im.continuousAt.comp
        (((hr.analytic i).sub (hr.analytic j)).sub analyticAt_const).continuousAt
    exact hc.eventually (gt_mem_nhds (by simp [actionChart,hs']))
  have hh := hr.local_description hF.height
  rw [eventually_nhdsWithin_iff] at hh
  filter_upwards [hF.tie hk hd hQ hm,eventually_all.mpr he,hv,hh,
    Q.continuous.continuousAt.eventually_ne ht] with w hw hx hw' hxy hq hwT hne
  have h₁ : IsTie k Q w := by
    rcases hwT with h|h
    · exact (hq (mem_roots'.mp (Multiset.mem_toFinset.mp h)).2).elim
    · exact h.2
  obtain ⟨i,j,hij,hz⟩ := (hxy hne).mp (hw.mp h₁)
  obtain ⟨n,rfl,rfl⟩ := hl.index ((hs i j).mp hij)
  exact ⟨n,_,⟨hz.2,hw' _ _⟩,hx n hz⟩

end HeunSpectralTrees.Planar
