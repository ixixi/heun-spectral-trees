module

public import HeunSpectralTrees.Selection.GlueSideSign
import Mathlib.Tactic.Linarith

/-!
# Reading off the side of a seam from the far strip
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t : ℂ} {s L R : ℝ} {i j : Bool}
    {Γ : Bool → ℝ → ℂ} {F g : ℂ → ℂ} {γ : ℝ → ℂ} {U : Set ℂ}

theorem HasSide.from_band (h : HasSide U γ s j) (hl : 0 < L) (hs : R < s)
    (hm : MapsTo g (horizontalBand (Ioi R) L) U)
    (he : ∀ᶠ u in 𝓝 s, g (onLine (edgeHeight L i) u) = γ u)
    (ha : AnalyticAt ℂ g (onLine (edgeHeight L i) s))
    : j = i := by
  let y := edgeHeight L i
  let w := onLine y s
  obtain ⟨F,hF,hh⟩ := h
  have he' : g w = γ s := he.self_of_nhds
  have hG : AnalyticAt ℂ (F ∘ g) w := (show AnalyticAt ℂ F (g w) by
    rw [he']; exact hF.1).comp ha
  let A := fun z : ℂ ↦ z - (y:ℂ) * Complex.I
  have ha' : AnalyticAt ℂ A w := analyticAt_id.sub analyticAt_const
  have hn : Tendsto (onLine y) (𝓝[>] s) (𝓝[≠] w) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(onLine_derivative y s).continuousAt.continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun h ↦ (show s < u from hu).ne' (((onLine_parts _ _).1.symm.trans
      (congrArg Complex.re h)).trans (onLine_parts _ _).1)
  have hline : F ∘ g =ᶠ[𝓝 w] A := by
    apply (hG.frequently_eq_iff_eventually_eq ha').mp
    intro hne
    obtain ⟨u,hu,hu',hu''⟩ := ((hn.eventually hne).and
      ((he.and hF.2.2).filter_mono nhdsWithin_le_nhds)).exists
    apply hu
    change F (g (onLine y u)) = onLine y u - (y:ℂ)*Complex.I
    rw [show g (onLine y u) = _ from hu',hu'',onLine,add_sub_cancel_right]
  have ht := ha.continuousAt.tendsto
  rw [show g (onLine (edgeHeight L i) s) = _ from he'] at ht
  have hw : w ∈ closure (horizontalBand (Ioi R) L) :=
    band_closure hs hl (edgeHeight_mem hl i)
  obtain ⟨z,⟨hz,hz'⟩,hz''⟩ := mem_closure_iff_nhds.mp hw _
    (hline.and (ht.eventually (eventually_nhdsWithin_iff.mp hh)))
  have hv : z - (y:ℂ) * Complex.I ∈ sideHalf j := by
    change A z ∈ sideHalf j
    rw [← hz]
    exact hz' (hm hz'')
  cases i <;> cases j
  · rfl
  · exact False.elim ((show (z - (y:ℂ) * Complex.I).im < 0 from hv).not_ge
      (by simpa [y,edgeHeight] using hz''.2.1.le))
  · exact False.elim ((show 0 < (z - (y:ℂ) * Complex.I).im from hv).not_ge
      (by simpa [y,edgeHeight,sub_nonpos] using hz''.2.2.le))
  · rfl

end HeunSpectralTrees.Selection
