module

public import HeunSpectralTrees.Selection.SectorPolar

/-!
# Every component of the complement meets the polar model
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Metric Set Bornology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {ι : Type*} [Finite ι] [Nonempty ι]
  {Γ : ι → ℝ → ℂ}

theorem sector_exterior (hγ : ∀ j, IsShortestRay k Q t (Γ j)) (hinj : Function.Injective Γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    ∃ (U : ℂ → ℂ) (R : ℝ), 0 < R ∧ Tendsto (fun z ↦ U z / z) (cobounded ℂ) (𝓝 1) ∧
      Tendsto U (cobounded ℂ) (cobounded ℂ) ∧
      (∀ z, R < ‖z‖ → ContinuousAt U z) ∧
      (∀ z, R < ‖z‖ → (U z ∈ rayComplement Γ ↔ ∀ i, unitDirection z ≠ terminalDirection (Γ i))) ∧
      ∀ w ∈ rayComplement Γ, ∃ z, R < ‖z‖ ∧
        U z ∈ connectedComponentIn (rayComplement Γ) w := by
  obtain ⟨P,U,hT,hU,hg,hu,ht⟩ := sector_end_coordinate k hQ t
  have hr : ∀ᶠ z in cobounded ℂ, ∀ i,
      U z ∈ range (Γ i) ↔ unitDirection z = terminalDirection (Γ i) := by
    rw [eventually_all]
    exact fun i ↦ end_radial_iff (hγ i) hk hd hQ hm hU
      (hg.mono fun _ h ↦ h.2) (ht _ (hγ i) hk hd hm)
  obtain ⟨R,_,hR⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp (hg.and hr)
  have hh (z : ℂ) (hz : max R 1 < ‖z‖) := hR (show z ∈ norm ⁻¹' Ioi R from
    (max_lt_iff.mp hz).1)
  refine ⟨U,max R 1,lt_max_of_lt_right zero_lt_one,hu,hU,fun z hz ↦ (hh z hz).1.1,
    fun z hz ↦ forall_congr' fun i ↦ not_congr ((hh z hz).2 i),?_⟩
  intro w hw
  obtain ⟨S,_,hS⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp (hg.and
    ((tendsto_norm_cobounded_atTop.comp hT).eventually (eventually_gt_atTop (max R 1))))
  obtain ⟨z,hz,hz'⟩ := ray_component_unbounded hγ hinj hk hd hQ hm hw S
  obtain ⟨⟨_,hinv,_⟩,h₁⟩ := hS (show z ∈ norm ⁻¹' Ioi S from hz')
  exact ⟨exteriorMap P z,h₁,by rwa [hinv]⟩

end HeunSpectralTrees.Selection
