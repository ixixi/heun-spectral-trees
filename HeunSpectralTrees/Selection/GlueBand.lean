module

public import HeunSpectralTrees.Selection.GlueShore
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith

/-!
# Horizontal bands and derivatives on their edges
-/

@[expose] public noncomputable section

open Filter Topology Set Complex

namespace HeunSpectralTrees.Selection

variable {J : Set ℝ} {L R s y a : ℝ} {g : ℂ → ℂ} {γ : ℝ → ℂ}

def horizontalBand (J : Set ℝ) (L : ℝ) : Set ℂ :=
  {w | w.re ∈ J ∧ w.im ∈ Ioo 0 L}

def onLine (y s : ℝ) : ℂ := (s:ℂ) + (y:ℂ) * I

theorem onLine_parts (y s : ℝ) : (onLine y s).re = s ∧ (onLine y s).im = y := by
  simp [onLine]

theorem onLine_derivative (y s : ℝ) : HasDerivAt (onLine y) 1 s :=
  (hasDerivAt_id' (s:ℂ) |>.add_const ((y:ℂ)*I)).comp_ofReal

theorem onLine_velocity (ha : AnalyticAt ℂ g (onLine y s))
    (he : ∀ᶠ r in 𝓝 s, g (onLine y r) = γ r) :
    deriv g (onLine y s) = deriv γ s := by
  have hd := ha.differentiableAt.hasDerivAt.comp s (onLine_derivative y s)
  rw [mul_one] at hd
  exact (hd.congr_of_eventuallyEq (show γ =ᶠ[𝓝 s] g ∘ onLine y from
    he.mono fun _ h ↦ h.symm)).deriv.symm

theorem band_open (ho : IsOpen J) (L : ℝ) : IsOpen (horizontalBand J L) :=
  (ho.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

theorem band_connected (hc : Convex ℝ J) (L : ℝ) :
    IsPreconnected (horizontalBand J L) := by
  have hv : Convex ℝ (horizontalBand J L) := by
    intro z hz w hw x y hx hy h
    simp only [horizontalBand,mem_ofPred_eq,add_re,add_im,smul_re,smul_im]
    exact ⟨hc hz.1 hw.1 hx hy h,(convex_Ioo _ _) hz.2 hw.2 hx hy h⟩
  exact hv.isPreconnected

theorem band_nonempty (hj : J.Nonempty) (hl : 0 < L) : (horizontalBand J L).Nonempty := by
  obtain ⟨s,hs⟩ := hj
  obtain ⟨y,hy⟩ := exists_between hl
  exact ⟨onLine y s,by simpa [horizontalBand,onLine] using And.intro hs hy⟩

theorem band_closure (hs : s ∈ J) (hl : 0 < L) (hy : y ∈ Icc 0 L) :
    onLine y s ∈ closure (horizontalBand J L) := by
  let f := fun r ↦ onLine r s
  have hf : Continuous f := by unfold f onLine; fun_prop
  have hh : MapsTo f (Ioo 0 L) (horizontalBand J L) :=
    fun r hr ↦ by simpa [horizontalBand,f,onLine] using And.intro hs hr
  exact hh.closure hf (by rwa [closure_Ioo hl.ne])

end HeunSpectralTrees.Selection
