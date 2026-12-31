module

public import HeunSpectralTrees.Selection.GlueFar
public import HeunSpectralTrees.Selection.GlueBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The outer band reaches both seams with the same arclength parameter
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Bornology
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t b : ℂ} {Γ : Bool → ℝ → ℂ} {P U : ℂ → ℂ}

def edgeHeight (L : ℝ) (i : Bool) := if i then L else 0

theorem edgeHeight_mem {L : ℝ} (hl : 0 < L) (i : Bool) : edgeHeight L i ∈ Icc 0 L := by
  cases i <;> simp [edgeHeight,hl.le]

theorem endParameter_line (s y : ℝ) (b : ℂ) :
    endParameter b (onLine y s) = (Real.exp s:ℂ) * (phase y * b) := by
  rw [endParameter,onLine,Complex.exp_add,phase,Complex.ofReal_exp]
  ring

theorem AdjacentPair.outer_edge (h : AdjacentPair ξ t Γ)
    (hc : CylinderChart k (rootPolynomial ξ) t P U) (i : Bool) :
    ∀ᶠ s in atTop,
      cylinderInverse U (terminalCoefficient (Γ false)) (onLine (edgeHeight (seamWidth Γ) i) s) =
        Γ i s := by
  have ht := tendsto_norm_atTop_iff_cobounded.mp ((h.ray i).escape h.pos
    (natDegree_rootPolynomial ξ) (monic_rootPolynomial ξ) h.mult)
  have he : phase (edgeHeight (seamWidth Γ) i) * terminalCoefficient (Γ false) =
      terminalCoefficient (Γ i) := by
    cases i
    · simp [edgeHeight,phase]
    · exact h.width.2.2
  filter_upwards [hc.ray _ (h.ray i),ht.eventually hc.inverse] with s hs hs'
  rw [cylinderInverse,endParameter_line,he,← hs,hs'.2.1]

theorem AdjacentPair.outer_band (h : AdjacentPair ξ t Γ)
    (hc : CylinderChart k (rootPolynomial ξ) t P U) :
    let g := cylinderInverse U (terminalCoefficient (Γ false))
    ∃ R > 0, MapsTo g (horizontalBand (Ioi R) (seamWidth Γ)) (pairSector Γ) ∧
      (∀ w : ℂ, R < w.re → flatImage k (rootPolynomial ξ) t g id w) ∧
      ∀ i s, R < s → g (onLine (edgeHeight (seamWidth Γ) i) s) = Γ i s ∧
        deriv g (onLine (edgeHeight (seamWidth Γ) i) s) = deriv (Γ i) s := by
  let g := cylinderInverse U (terminalCoefficient (Γ false))
  have hb := ((h.ray false).terminal_limit h.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) h.mult).1
  have hp := (hc.flat h.pos (natDegree_rootPolynomial ξ) hb).and (h.far_maps hc)
  have hed : ∀ᶠ s in atTop, ∀ i, g (onLine (edgeHeight (seamWidth Γ) i) s) = Γ i s :=
    eventually_all.mpr (h.outer_edge hc)
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((eventually_comap.mp hp).and (hed.and (eventually_gt_atTop (0:ℝ))))
  have hflat (w : ℂ) (hw : R < w.re) : flatImage k (rootPolynomial ξ) t g id w :=
    ((hR _ hw.le).1 w rfl).1.1
  refine ⟨R,(hR R le_rfl).2.2,fun w hw ↦ ((hR _ hw.1.le).1 w rfl).2 hw.2,hflat,?_⟩
  intro i s hs
  refine ⟨(hR _ hs.le).2.1 i,onLine_velocity (hflat _ (by rw [(onLine_parts _ _).1]; exact hs)).1 ?_⟩
  filter_upwards [lt_mem_nhds hs] with u hu
  exact (hR _ hu.le).2.1 i

end HeunSpectralTrees.Selection
