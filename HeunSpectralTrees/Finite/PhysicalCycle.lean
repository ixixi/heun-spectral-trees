module

public import HeunSpectralTrees.Finite.PairWidths
public import HeunSpectralTrees.Finite.PhysicalSeam
public import HeunSpectralTrees.Finite.PhysicalTop

@[expose] public section

/-! # Cyclic assembly of the local physical maps -/

namespace HeunSpectralTrees.Finite

open High.Strip Set LowContact.Hull Selection Complex
open scoped ComplexConjugate Real

noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

def Cycle (Γ : Fin (k+1) → ℝ → ℂ) :=
  ∀ i : Fin (k+1), OneSector k (widths Γ i) (pairAt Γ i)

theorem Fan.realize (h : Fan X Γ) (hc : AdjacentCharts k) : Nonempty (Cycle Γ) :=
  ⟨fun i => Classical.choice (hc X _ (h.adjacent i))⟩

def lengths (Γ : Fin (k+1) → ℝ → ℂ) (i : Fin (k+1)) := axisLength k (widths Γ i)

def radii (Γ : Fin (k+1) → ℝ → ℂ) (i : Fin (k+1)) := sectorRadius k (widths Γ i)

theorem Fan.lengths_pos (h : Fan X Γ) (i : Fin (k+1)) : 0 < lengths Γ i :=
  axisLength_pos h.order (h.widths_pos i)

theorem Fan.total_height (h : Fan X Γ) : ∑ i, lengths Γ i * Real.sin (π/k) = π := by
  simp_rw [lengths,sector_height_half h.order]
  rw [← Finset.sum_div,h.total_widths]
  ring

namespace Cycle

variable (d : Cycle Γ)

def axis (i : Fin (k+1)) (t : ℝ) := (d i).A ((t:ℂ)*sectorTip k (widths Γ i))

def near (i : Fin (k+1)) := splice 0 (d (i-1)).B (d i).A

theorem junction (i : Fin (k+1)) (s : ℝ) (hs : 0 ≤ s) :
    (d (i-1)).B s = (d i).A s := by
  rw [(d (i-1)).upper s hs,(d i).lower s hs]
  simp [pairAt]

theorem near_real (i : Fin (k+1)) (s : ℝ) (hs : 0 ≤ s) :
    d.near i s = Γ i s := by
  rw [near,splice_lower (show (s:ℂ).im ≤ 0 from le_rfl),d.junction i s hs,(d i).lower s hs]
  rfl

theorem near_analytic (h : Fan X Γ) (i : Fin (k+1)) (s : ℝ) (hs : 0 < s) :
    AnalyticAt ℂ (d.near i) s := by
  have hu := sector_angle h.order (h.widths_pos (i-1))
  have hl := sector_angle h.order (h.widths_pos i)
  have hn := show (conj (sectorTip k (widths Γ (i-1)))).im < 0 by simp [hu]
  have hu' := (W_lower _).trans (congrArg (fun s => conj '' s)
    (sector_shape h.order (h.widths_pos (i-1))))
  have hl' := sector_shape h.order (h.widths_pos i)
  apply analytic_base hn hl _ _ _ _ (fun t ht => d.junction i t ht.le) s hs
  · rw [hu']; exact (d (i-1)).second.closed
  · rw [hl']; exact (d i).first.closed
  · rw [hu']; exact (d (i-1)).second.reg
  rw [hl']; exact (d i).first.reg

end Cycle
end
end HeunSpectralTrees.Finite
