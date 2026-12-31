module

public import HeunSpectralTrees.Band.Compact
public import HeunSpectralTrees.Band.Exterior
public import HeunSpectralTrees.Geometry.Cone
public import HeunSpectralTrees.Geometry.Metric
public import HeunSpectralTrees.Selection.SelectionLimit
public import HeunSpectralTrees.Main.Admissible

/-! # Joint exterior convergence and the fixed-polynomial slice -/
@[expose] public noncomputable section

namespace HeunSpectralTrees

open Selection Geometry Polynomial MeasureTheory Filter Topology Metric

variable {k : ℕ} (A : Operator k)

def oneRayDomain (k : ℕ) : Set (JointPoint k) :=
  {p | (∀ z, (monicPolynomial p.1).rootMultiplicity z < k) ∧
    (monicPolynomial p.1).eval p.2 ≠ 0 ∧ ¬ IsTie k (monicPolynomial p.1) p.2}

def heightConstant (k : ℕ) : ℝ :=
  ∫ u in (0:ℝ)..1, (1 - (1-u)^(1/(k:ℝ))) / u

def centeredHeight (p : JointPoint k) : ℝ :=
  metricHeight k (monicPolynomial p.1) p.2 - heightConstant k

def exteriorPotential (t : ℂ) : ℝ :=
  Real.log ‖t‖ - (∑' m : ℕ, A.moment (m+1) / t^(m+1) / (m+1)).re

theorem centeredHeight_at (t : ℂ) :
    centeredHeight (jointPointOf A t) = metricHeight k (A.Q k) t - heightConstant k := by
  simp only [centeredHeight, jointPointOf, recover_monicPolynomial]

theorem exceptionalSlice_eq_tree (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    exceptionalSlice A (oneRayDomain k) = spectralTree k (A.Q k) := by
  ext t
  simp only [exceptionalSlice, Set.mem_preimage, Set.mem_compl_iff, oneRayDomain,
    Set.mem_ofPred_eq, jointPointOf, recover_monicPolynomial, spectralTree, Set.mem_union,
    SetLike.mem_coe, Multiset.mem_toFinset, mem_roots A.monic.ne_zero,
    Polynomial.IsRoot.def]
  tauto

theorem exterior_joint (a : Fin (k+1) → ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ b ∈ closedBall a 1, ∀ t : ℂ, R < ‖t‖ →
      Tendsto (fun n => normalizedDet A n (b,t)) atTop
        (𝓝 (exteriorPotential (withLeading b A) t)) := by
  let D : (closedBall a 1) → Operator k := fun b => withLeading b.val A
  have : CompactSpace (closedBall a 1) := isCompact_iff_compactSpace.mp
    (isCompact_closedBall a 1)
  have hD : Operator.CoefficientsContinuous D := by
    intro j _ l _
    exact (continuous_leading_coeff A j l).comp
      (continuous_subtype_val.prodMk (continuous_const (y := (0:ℂ))))
  obtain ⟨R,hR,hb⟩ := hD.uniform_spectral_bound
  refine ⟨R,hR, fun b hba t ht => ?_⟩
  have hc : Operator.CoefficientsTendsto (fun _ => withLeading b A) (withLeading b A) :=
    fun _ _ _ _ => tendsto_const_nhds
  exact hc.exterior_of_bound (withLeading b A) tendsto_id hR
    (hb.mono fun _ h => h ⟨b,hba⟩) t ht

theorem exterior_patch (a : Fin (k+1) → ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℂ, R < ‖t‖ → ∀ᶠ p : JointPoint k in 𝓝 (a,t),
      Tendsto (fun n => normalizedDet A n p) atTop
        (𝓝 (exteriorPotential (withLeading p.1 A) p.2)) := by
  obtain ⟨R,hR,h⟩ := exterior_joint A a
  refine ⟨R,hR,fun t ht => ?_⟩
  filter_upwards [(continuous_fst.tendsto (a,t)).eventually (closedBall_mem_nhds a one_pos),
    (continuous_snd.norm.tendsto (a,t)).eventually (lt_mem_nhds ht)] with p hp hpt
  exact h _ hp _ hpt

end HeunSpectralTrees
