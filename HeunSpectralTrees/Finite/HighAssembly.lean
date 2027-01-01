module

public import HeunSpectralTrees.Finite.HighFull
public import HeunSpectralTrees.Finite.PhysicalModels

@[expose] public section

/-! # Physical adjacent sectors give the high-order developing map -/

namespace HeunSpectralTrees.Finite

open High Geometry Transfer
open scoped Real

noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

def Fan.rad (h : Fan X Γ) (hk : 5 ≤ k) : Radii k :=
  ⟨hk,radii Γ,fun i => sectorRadius_pos h.pos (h.widths_pos i)⟩

theorem Fan.cylinder (h : Fan X Γ) (hk : 5 ≤ k) : (h.rad hk).sectors.cylinder = 1 := by
  have he : h.rad hk = Radii.ofLengths hk (lengths Γ) h.lengths_pos := by
    have hh : radii Γ = fun i => lengths Γ i*Real.sin (π/k)/(π/k) :=
      funext fun i => (sector_radius_eq h.order (widths Γ i)).symm
    unfold Fan.rad Radii.ofLengths
    congr
  rw [he]
  exact Radii.cylinder_lengths _ _ _ h.total_height

def Cycle.develop (d : Cycle Γ) (h : Fan X Γ) (hk : 5 ≤ k) : Developing (h.rad hk) Γ 0 where
  A := d.near
  B i := d.near (i+1)
  charts := d.pairs h
  avoid i _ := d.avoid h i
  lower i s hs := d.near_real i s hs.le
  upper i s hs := d.near_real (i+1) s hs.le

theorem AdjacentCharts.development (hk : 5 ≤ k) (h : AdjacentCharts k) :
    FullDevelopment k := by
  intro X hX _ Γ hΓ hs
  have hr := regular_simple (by omega : 2 ≤ k) hX
  have hf : Fan X Γ := ⟨by omega,hr.1,hr.2,hΓ,hs⟩
  obtain ⟨d⟩ := hf.realize h
  exact ⟨_,d.develop hf hk,hf.cylinder hk,d.models hf⟩

theorem AdjacentCharts.orientation (hk : 5 ≤ k) {q : Fin 6} (hq : (constants q).HasOrder k)
    (hv : Verified q (constants q).initial) (h : AdjacentCharts k) : FullOrientation k :=
  full_of_box hk hq hv (h.development hk)

end
end HeunSpectralTrees.Finite
