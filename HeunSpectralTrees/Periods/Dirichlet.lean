module

public import HeunSpectralTrees.Periods.BlendSeries
public import HeunSpectralTrees.Periods.ProblemThree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Dirichlet averages including repeated leading roots

The recursive definition uses the beta splitting construction. A list
records every occurrence of a root. The support and the holomorphic
moments are independent of the order of that list.
-/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real

variable {k : ℕ}

def dirichletAverage (k : ℕ) : List ℂ → Measure ℂ
  | [] => 0
  | ξ :: s => if s = [] then Measure.dirac ξ else
      betaBlend (k : ℝ)⁻¹ (s.length * (k : ℝ)⁻¹) ξ (dirichletAverage k s)

theorem singleton_support (ξ : ℂ) : (Measure.dirac ξ).support = {ξ} := by
  apply Subset.antisymm
  · exact Measure.support_subset_of_isClosed isClosed_singleton (by simp)
  · rw [singleton_subset_iff, Measure.support_eq_forall_isOpen]
    intro s hs ho
    simp [Measure.dirac_apply' _ ho.measurableSet,hs]

theorem dirichlet_data (hk : 0 < k) (s : List ℂ) (hn : s ≠ []) :
    IsProbabilityMeasure (dirichletAverage k s) ∧
    (dirichletAverage k s).support = convexHull ℝ {z | z ∈ s} ∧
    hasMomentProduct (dirichletAverage k s) (s.length * (k : ℝ)⁻¹)
      (((s : Multiset ℂ).map (Operator.rootFactor k)).prod) := by
  induction s with
  | nil => exact (hn rfl).elim
  | cons ξ s ih =>
    have he : {z | z ∈ ξ :: s} = insert ξ {z | z ∈ s} := by ext; simp
    rw [dirichletAverage,he]
    by_cases h : s = []
    · subst s
      simp only [ite_true, List.not_mem_nil, ofPred_false, insert_empty_eq,
        convexHull_singleton, List.length_singleton, Nat.cast_one, one_mul,
        Multiset.coe_singleton,Multiset.map_singleton,Multiset.prod_singleton]
      exact ⟨inferInstance,singleton_support ξ,dirac_moment_product k ξ⟩
    rw [ite_eq_right h]
    obtain ⟨hp,hs,hm⟩ := ih h
    have ha : 0 < (k : ℝ)⁻¹ := by positivity
    have hlen : 0 < s.length := List.length_pos_iff.mpr h
    have hb : 0 < (s.length : ℝ) * (k : ℝ)⁻¹ := by positivity
    have hf : {z | z ∈ s}.Finite := s.finite_toSet
    have hn' : {z | z ∈ s}.Nonempty := List.exists_mem_of_ne_nil _ h
    refine ⟨blend_probability ha hb ξ,blend_hull ha hb hf hn' hs ξ,?_⟩
    have hc : IsCompact (dirichletAverage k s).support := hs ▸ hf.isCompact_convexHull ℝ
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,add_comm,
      ← Multiset.cons_coe, Multiset.map_cons,Multiset.prod_cons]
    exact blend_moment_product hk hb hc hm ξ

variable (A : Operator k)

theorem dirichlet_root_data (s : List ℂ) (hs : (s : Multiset ℂ) = (A.Q k).roots) :
    IsProbabilityMeasure (dirichletAverage k s) ∧
    (dirichletAverage k s).support = convexHull ℝ ((A.Q k).rootSet ℂ) ∧
    ∀ m : ℕ, (∫ z, z^m ∂dirichletAverage k s) = A.moment m := by
  have hl : s.length = k+1 := by
    rw [← Multiset.coe_card,hs,IsAlgClosed.card_roots_eq_natDegree,A.degree_top]
  have hn : s ≠ [] := by intro h; simp [h] at hl
  obtain ⟨hp,ht,hm⟩ := dirichlet_data A.pos s hn
  have he : {z | z ∈ s} = (A.Q k).rootSet ℂ := by
    ext z
    rw [mem_ofPred_eq, ← Multiset.mem_coe,hs,mem_roots A.monic.ne_zero, Polynomial.IsRoot.def,
      mem_rootSet_of_ne A.monic.ne_zero,coe_aeval_eq_eval]
  rw [he] at ht
  refine ⟨hp,ht,?_⟩
  intro m
  have hb := hm m
  have hk := A.pos
  have h0 : 0 < (s.length : ℝ)*(k : ℝ)⁻¹ := by rw [hl]; positivity
  apply mul_left_cancel₀ (pochhammer_ne h0 m)
  rw [hb,hs,A.moment_product]
  have eq : (↑((s.length:ℝ)*(k : ℝ)⁻¹) : ℂ) = 1 + (k:ℂ)⁻¹ := by
    rw [hl]
    push_cast
    have hn' : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp
  have hd := pochhammer_ne h0 m
  rw [eq] at hd ⊢
  rw [← mul_assoc,mul_div_cancel₀ _ hd]

theorem dirichlet_exterior (hk : 2 ≤ k) (s : List ℂ)
    (hs : (s : Multiset ℂ) = (A.Q k).roots) :
    solvesExterior k (A.Q k) (dirichletAverage k s) := by
  obtain ⟨hp,ht,hm⟩ := dirichlet_root_data A s hs
  exact solves_of_moments A hk (ht ▸ ((A.Q k).rootSet_finite ℂ).isCompact_convexHull ℝ) hm

theorem dirichlet_segment (hk : 2 ≤ k) (hc : Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (s : List ℂ) (hs : (s : Multiset ℂ) = (A.Q k).roots) :
    ∃ μ : ProbabilityMeasure ℂ, (μ : Measure ℂ) = dirichletAverage k s ∧
      Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      Tendsto (fun i => Metric.hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
        (convexHull ℝ ((A.Q k).rootSet ℂ))) atTop (𝓝 0) := by
  obtain ⟨hp,ht,hm⟩ := dirichlet_root_data A s hs
  exact ⟨⟨_,hp⟩,rfl,A.collinear_full_hull hk hc ht hm⟩

end HeunSpectralTrees.Periods
