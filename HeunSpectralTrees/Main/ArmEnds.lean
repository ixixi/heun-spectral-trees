module

public import HeunSpectralTrees.Main.ArmWeights

/-! # Both orientations of every edge -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V s : Set ℂ} {p q : ℂ}

abbrev Flag (k : ℕ) (Q : ℂ[X]) (μ : Measure ℂ) (V : Set ℂ) :=
  edgeSet k Q μ V ⊕ edgeSet k Q μ V

def Flag.base : Flag k Q μ V → V := Sum.elim edgeStart edgeStop

def Flag.target : Flag k Q μ V → V := Sum.elim edgeStop edgeStart

def Flag.pathSet : Flag k Q μ V → edgeSet k Q μ V := Sum.elim id id

def Flag.path (f : Flag k Q μ V) : Arc f.pathSet.val f.base.val f.target.val := by
  cases f with
  | inl s => exact (edge s).path
  | inr s => exact (edge s).path.reverse

def Flag.weight : Flag k Q μ V → ℝ :=
  Sum.elim (fun s ↦ (edge s).left) (fun s ↦ (edge s).right)

theorem Flag.gap [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (f : Flag k Q μ V) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    isGap k Q (f.path.z x) (f.weight - cumulative μ f.path.z x) := by
  cases f with
  | inl s => exact (edge s).left_law hx
  | inr s => exact (edge s).right_law hx hk hd hQ hm

theorem Flag.ext {f g : Flag k Q μ V} (hv : f.base = g.base)
    (he : f.pathSet = g.pathSet) : f = g := by
  cases f <;> cases g
  all_goals simp only [pathSet,Sum.elim_inl,Sum.elim_inr,id_eq] at he
  all_goals subst_vars
  · rfl
  · exact (edge_ends_ne _ hv).elim
  · exact (edge_ends_ne _ hv.symm).elim
  · rfl

theorem Arc.tends (a : Arc s p q) : Tendsto a.z (𝓝[>] 0) (𝓝 p) := by
  have h : ContinuousWithinAt a.z (Ioi 0) 0 :=
    (a.cont 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
  change Tendsto a.z (𝓝[>] 0) (𝓝 (a.z 0)) at h
  rw [a.first] at h
  exact h

theorem Flag.subset (f : Flag k Q μ V) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    f.path.z x ∈ spectralTree k Q \ V :=
  (edge f.pathSet).subset (f.path.arc.le ⟨x,hx,rfl⟩)

end HeunSpectralTrees.Planar
