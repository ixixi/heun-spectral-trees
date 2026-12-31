module

public import HeunSpectralTrees.Selection.GlueBand
import Mathlib.Tactic.Linarith

/-!
# Connected windows for the two possible cone sides
-/

@[expose] public section

open Filter Topology Set Complex

namespace HeunSpectralTrees.Selection

variable {R u v s y : ℝ} {D U : Set ℂ} {g : ℂ → ℂ}

def leftBand (R u v : ℝ) := {w : ℂ | w.re < R ∧ w.im ∈ Ioo u v}

theorem leftBand_open (R u v : ℝ) : IsOpen (leftBand R u v) :=
  (isOpen_Iio.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

theorem leftBand_connected (R u v : ℝ) : IsPreconnected (leftBand R u v) :=
  ((convex_halfSpace_re_lt R).inter
    ((convex_halfSpace_im_gt u).inter (convex_halfSpace_im_lt v))).isPreconnected

theorem leftBand_closure (hs : s < R) (huv : u < v) (hy : y ∈ Icc u v) :
    onLine y s ∈ closure (leftBand R u v) := by
  let f := fun r ↦ onLine r s
  have hf : Continuous f := by unfold f onLine; fun_prop
  have hh : MapsTo f (Ioo u v) (leftBand R u v) :=
    fun r hr ↦ by simpa [leftBand,f,onLine] using And.intro hs hr
  exact hh.closure hf (by rwa [closure_Ioo huv.ne])

theorem maps_component_of_meeting (hm : MapsTo g (leftBand R u v) D)
    (hc : ContinuousOn g (leftBand R u v)) (he : ∀ z ∈ U, connectedComponentIn D z = U)
    {w : ℂ} (hw : w ∈ leftBand R u v) (hp : g w ∈ U) :
    MapsTo g (leftBand R u v) U := by
  have h₁ := (leftBand_connected R u v).image g hc
  rw [← he _ hp]
  exact fun _ hz ↦ h₁.subset_connectedComponentIn (mem_image_of_mem g hw) hm.image_subset
    (mem_image_of_mem g hz)

end HeunSpectralTrees.Selection
