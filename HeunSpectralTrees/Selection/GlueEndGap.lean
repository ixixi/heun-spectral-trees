module

public import HeunSpectralTrees.Selection.GlueEndEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Determination of the difference of the seam constants from the end
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a : ℂ} {Γ : Bool → ℝ → ℂ}
    {P U B G : ℂ → ℂ} {c : Bool → ℂ}

def SeamFormula (Γ : Bool → ℝ → ℂ) (a : ℂ) (B G : ℂ → ℂ) (c : Bool → ℂ) : Prop :=
  ∀ i u, 0 < u →
    innerTrace (pairSector Γ) (tipField a B G) (Γ i u) / deriv (Γ i) u = (u:ℂ) + c i

theorem AdjacentPair.outer_gap (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hc : SeamFormula Γ a B G c) (hC : CylinderChart k (rootPolynomial ξ) t P U) :
    let g := cylinderInverse U (terminalCoefficient (Γ false))
    c true = c false + (seamWidth Γ : ℂ) * Complex.I ∧
      ∀ᶠ w in rightEnd, w.im ∈ Ioo 0 (seamWidth Γ) →
        tipField a B G (g w) / deriv g w = w + c false := by
  let g := cylinderInverse U (terminalCoefficient (Γ false))
  obtain ⟨R,hr,hm,hf,he⟩ := h.outer_band hC
  obtain ⟨d,h₁⟩ := hd.map_constant h.pos (band_open isOpen_Ioi _)
    (band_connected (convex_Ioi _) _) (band_nonempty nonempty_Ioi h.width.1.1) hm
    (fun w hw ↦ hf w hw.1)
  have hside (i : Bool) : c i = d + (edgeHeight (seamWidth Γ) i:ℂ) * Complex.I := by
    let s := R+1
    have hs : R < s := by unfold s; linarith
    let w := onLine (edgeHeight (seamWidth Γ) i) s
    have hw := band_closure (J := Ioi R) (s := s) hs h.width.1.1 (edgeHeight_mem h.width.1.1 i)
    have he' := he i s hs
    have hp : SidePatch (pairSector Γ) (g w) := by
      have hh : g w = Γ i s := he'.1
      rw [hh]
      exact (h.edge i _ (hr.trans hs)).2
    have hh := hd.map_boundary h.pos hm hw hp (hf w (by
      unfold w; rw [(onLine_parts _ _).1]; exact hs)) h₁
    rw [he'.1,he'.2,deriv_id,mul_one,hc _ _ (hr.trans hs)] at hh
    simp only [id_eq,onLine] at hh
    linear_combination hh
  have h₀ : c false = d := by simpa [edgeHeight] using hside false
  refine ⟨by rw [h₀]; exact hside true,?_⟩
  filter_upwards [(tendsto_comap (f := Complex.re) (x := atTop)).eventually
    (eventually_gt_atTop R)] with w hw hi
  simpa only [g,deriv_id,mul_one,id_eq,h₀] using h₁ w ⟨hw,hi⟩

end HeunSpectralTrees.Selection
