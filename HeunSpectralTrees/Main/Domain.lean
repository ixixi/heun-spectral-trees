module

public import HeunSpectralTrees.Main.Quotient
public import HeunSpectralTrees.Geometry.MovingHeight

/-! # Openness and continuity in coefficient space, including root collisions -/
@[expose] public noncomputable section
namespace HeunSpectralTrees
open Selection Geometry Filter Topology Polynomial Set

variable {k : ℕ}

theorem labelled_membership (p : JointPoint k) :
    jointOfRoots p ∈ oneRayDomain k ↔
    (∀ z, (rootPolynomial p.1).rootMultiplicity z < k) ∧
    (rootPolynomial p.1).eval p.2 ≠ 0 ∧ ¬ IsTie k (rootPolynomial p.1) p.2 := by
  simp only [oneRayDomain,mem_ofPred_eq,jointOfRoots,monicPolynomial_coefficientsOfRoots]

theorem labelled_simple (p : JointPoint k) :
    (monicPolynomial (jointOfRoots p).1).Separable ↔ Function.Injective p.1 := by
  rw [jointOfRoots,monicPolynomial_coefficientsOfRoots,rootPolynomial,separable_prod_X_sub_C_iff]

theorem simple_open (k : ℕ) : IsOpen {x : JointPoint k | (monicPolynomial x.1).Separable} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  refine eventually_from_labels (P:=fun y => (monicPolynomial y.1).Separable) ?_
  rintro y rfl
  have hi := (labelled_simple y).mp hx
  filter_upwards [(continuous_fst.tendsto y).eventually (eventually_refines_labels y.1)]
    with z hz
  exact (labelled_simple z).mpr (fun i j h => hi (hz i j h))

theorem oneRay_open (hk : 0 < k) : IsOpen (oneRayDomain k) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  refine eventually_from_labels (P:=fun y => y ∈ oneRayDomain k) ?_
  rintro y rfl
  obtain ⟨hm,hq,hn⟩ := (labelled_membership y).mp hx
  have h : Continuous (fun p : JointPoint k => (rootPolynomial p.1).eval p.2) := by
    simp only [eval_rootPolynomial]
    exact continuous_finsetProd _ fun i _ => continuous_snd.sub
      ((continuous_apply i).comp continuous_fst)
  filter_upwards [(continuous_fst.tendsto y).eventually (eventually_multiplicity_lt hm),
    h.continuousAt.eventually_ne hq,eventually_unique hk hm hq hn] with p hp hp' hp''
  exact (labelled_membership p).mpr ⟨hp,hp',hp''⟩

theorem centeredHeight_label (y : JointPoint k) :
    centeredHeight (jointOfRoots y) =
      metricHeight k (rootPolynomial y.1) y.2 - heightConstant k := by
  simp only [centeredHeight,jointOfRoots,monicPolynomial_coefficientsOfRoots]

theorem centeredHeight_continuous (hk : 0 < k) {x : JointPoint k} (hx : x ∈ oneRayDomain k) :
    ContinuousAt centeredHeight x := by
  intro V hV
  refine eventually_from_labels (P:=fun y => centeredHeight y ∈ V) ?_
  rintro y rfl
  have hm := ((labelled_membership y).mp hx).1
  rw [centeredHeight_label] at hV
  simp only [centeredHeight_label]
  exact ((continuousAt_labelled_height hk hm y.2).sub_const (heightConstant k)).eventually hV

end HeunSpectralTrees
