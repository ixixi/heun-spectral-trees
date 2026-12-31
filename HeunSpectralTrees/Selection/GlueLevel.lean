module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Separation.Regular

/-!
# Separation of components below a regular level
-/

@[expose] public noncomputable section

open Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {U K A : Set ℂ} {f : ℂ → ℝ} {x y : ℂ} {r : ℝ}

/-- The strict sublevel approaches this point and has just one local component. -/
def OneLowerSide (U : Set ℂ) (x : ℂ) : Prop :=
  x ∈ closure U ∧ ∃ V ∈ 𝓝[U] x, IsPreconnected V ∧ V ⊆ U

theorem OneLowerSide.of_mem (ho : IsOpen U) (hx : x ∈ U) : OneLowerSide U x :=
  ⟨subset_closure hx,_,mem_nhdsWithin_of_mem_nhds
    (ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)),
    isPreconnected_connectedComponentIn,connectedComponentIn_subset _ _⟩

theorem OneLowerSide.separate (h : OneLowerSide U y)
    (hx : y ∈ closure (connectedComponentIn U x)) :
    y ∉ closure (U \ connectedComponentIn U x) := by
  obtain ⟨_,V,hV,hc,hs⟩ := h
  obtain ⟨T,hT,ht⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_nhds.mp hx _ hT
  intro hy
  obtain ⟨v,hv,hv',hv''⟩ := mem_closure_iff_nhds.mp hy _ hT
  apply hv''
  rw [connectedComponentIn_eq hu']
  exact hc.subset_connectedComponentIn (ht ⟨hu,connectedComponentIn_subset _ _ hu'⟩)
    hs (ht ⟨hv,hv'⟩)

def lowerLevel (U : Set ℂ) (f : ℂ → ℝ) (r : ℝ) := {z ∈ U | f z < r}
def closedLevel (U : Set ℂ) (f : ℂ → ℝ) (r : ℝ) := {z ∈ closure U | f z ≤ r}

theorem lowerLevel_open (ho : IsOpen U) (hf : ContinuousOn f (closure U)) (r : ℝ) :
    IsOpen (lowerLevel U f r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz,hz'⟩
  have h := (hf.mono subset_closure z hz).continuousAt (ho.mem_nhds hz)
  exact inter_mem (ho.mem_nhds hz) (h.eventually (gt_mem_nhds hz'))

theorem closure_lowerLevel_subset (hf : ContinuousOn f (closure U)) (r : ℝ) :
    closure (lowerLevel U f r) ⊆ closedLevel U f r := by
  have hc : IsClosed (closedLevel U f r) :=
    hf.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  exact closure_minimal (fun _ hz ↦ ⟨subset_closure hz.1,hz.2.le⟩) hc
end HeunSpectralTrees.Selection
