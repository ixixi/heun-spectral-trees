module

public import HeunSpectralTrees.Selection.SectorTurn
public import HeunSpectralTrees.Selection.RankComponent

/-! # The open sector from one marked ray to another in counterclockwise order -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry Selection
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {γ δ : ℝ → ℂ}

def openSector (γ δ : ℝ → ℂ) : Set ℂ :=
  {w | w ∉ range γ ∧ w ∉ range δ ∧ turnValue δ w < turnValue γ w}

theorem openSector_near (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hg : w ∉ range γ) (hf : w ∉ range δ) :
    ∀ᶠ z in 𝓝 w, z ∈ openSector γ δ ↔ w ∈ openSector γ δ := by
  filter_upwards [turnValue_near hγ hk hd hQ hm hg, turnValue_near hδ hk hd hQ hm hf,
    (closed_ray hγ hk hd hQ hm).isOpen_compl.mem_nhds hg,
    (closed_ray hδ hk hd hQ hm).isOpen_compl.mem_nhds hf] with z h₁ h₂ h₃ h₄
  change z ∉ range γ at h₃
  change z ∉ range δ at h₄
  simp only [openSector, mem_ofPred_eq, h₃, h₄, hg, hf, h₁, h₂, sub_lt_sub_iff_right]

theorem isOpen_openSector (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    IsOpen (openSector γ δ) :=
  isOpen_iff_mem_nhds.mpr fun _ hw ↦
    (openSector_near hγ hδ hk hd hQ hm hw.1 hw.2.1).mono fun _ h ↦ h.mpr hw

theorem frontier_openSector (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    frontier (openSector γ δ) ⊆ range γ ∪ range δ := by
  intro w hw
  by_contra hn
  have h := openSector_near hγ hδ hk hd hQ hm (fun b ↦ hn (.inl b)) (fun b ↦ hn (.inr b))
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hw.1 _ h
  exact hw.2 (mem_interior_iff_mem_nhds.mpr (h.mono fun _ b ↦ b.mpr (hz.mp hz')))

end HeunSpectralTrees.Periods
