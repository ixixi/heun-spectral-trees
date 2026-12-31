module

public import HeunSpectralTrees.Geometry.PlaneMeeting
public import HeunSpectralTrees.Geometry.InnerCompare
public import HeunSpectralTrees.Geometry.Geodesic
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite minimizing segments for a proper distance -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q : Polynomial ℂ} {D : ℝ}

/-- Compactness removes the endpoint error simultaneously at every time. -/
theorem plane_sharp_samples (hk : 0 < k) (hQ : Q ≠ 0) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (t z w : ℂ) (hc : ∀ R, IsCompact {x | distanceTo k Q t z {x} ≤ R})
    {D : ℝ} (hD : D = distanceTo k Q t z {w}) :
    ∃ γ : Icc (0 : ℝ) D → ℂ,
      (∀ x, distanceTo k Q t z {γ x} ≤ x.val) ∧
      (∀ x, distanceTo k Q t (γ x) {w} ≤ D - x.val) ∧
      ∀ x y, x ≤ y → distanceTo k Q t (γ x) {γ y} ≤ y.val - x.val := by
  let S := fun ε : Ioi (0 : ℝ) => {γ : Icc (0 : ℝ) D → ℂ |
    (∀ x, distanceTo k Q t z {γ x} ≤ x.val) ∧
    (∀ x, distanceTo k Q t (γ x) {w} ≤ D - x.val + ε.val) ∧
    ∀ x y, x ≤ y → distanceTo k Q t (γ x) {γ y} ≤ y.val - x.val}
  have hdist {f g : (Icc (0 : ℝ) D → ℂ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun γ => distanceTo k Q t (f γ) {g γ}) :=
    (plane_continuous_distanceTo hk hQ hm t).comp (hf.prodMk hg)
  have hclosed (ε : Ioi (0 : ℝ)) : IsClosed (S ε) := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun x => ?_)
      (IsClosed.inter (isClosed_iInter fun x => ?_) (isClosed_iInter fun x =>
        isClosed_iInter fun y => isClosed_iInter fun _ => ?_))
    · exact isClosed_le (hdist continuous_const (continuous_apply x)) continuous_const
    · exact isClosed_le (hdist (continuous_apply x) continuous_const) continuous_const
    · exact isClosed_le (hdist (continuous_apply x) (continuous_apply y)) continuous_const
  have hcompact (ε : Ioi (0 : ℝ)) : IsCompact (S ε) := by
    apply (isCompact_univ_pi (fun x : Icc (0 : ℝ) D =>
      hc x.val)).of_isClosed_subset (hclosed ε)
    exact fun _ hγ x _ => hγ.1 x
  have hne (ε : Ioi (0 : ℝ)) : (S ε).Nonempty := by
    have hl : sInf (pathCosts k Q t z {w}) < D + ε.val := by
      rw [hD]
      exact lt_add_of_pos_right _ ε.property
    obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt (plane_pathCosts_nonempty hk hQ hm t z w) hl
    obtain ⟨γ,h₁,h₂,h₃⟩ := sample_competitor hu (hD.le.trans (distanceTo_le k Q t hu))
    exact ⟨γ,h₁,fun x => (h₂ x).trans (by linarith),h₃⟩
  have hdir : Directed (· ⊇ ·) S := by
    intro ε δ
    rcases le_total ε δ with h | h
    · exact ⟨ε,Subset.rfl,fun _ hγ =>
        ⟨hγ.1,fun x => (hγ.2.1 x).trans (add_le_add le_rfl h),hγ.2.2⟩⟩
    · exact ⟨δ,fun _ hγ => ⟨hγ.1,fun x =>
        (hγ.2.1 x).trans (add_le_add le_rfl h),hγ.2.2⟩,Subset.rfl⟩
  obtain ⟨γ,hγ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hdir hne hcompact hclosed
  have hall := mem_iInter.mp hγ
  have h₁ := hall ⟨1,zero_lt_one⟩
  refine ⟨γ,h₁.1,fun x => ?_,h₁.2.2⟩
  exact le_of_forall_pos_le_add fun ε hε => (hall ⟨ε,hε⟩).2.1 x

/-- A unit-speed shortest segment exists between any two finite points,
including coincident endpoints and tips. -/
theorem plane_geodesic_between (hk : 0 < k) (hQ : Q ≠ 0) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (t z w : ℂ) (hc : ∀ R, IsCompact {x | distanceTo k Q t z {x} ≤ R})
    {D : ℝ} (hD : D = distanceTo k Q t z {w}) (hD₀ : 0 ≤ D) :
    ∃ γ : Icc (0 : ℝ) D → ℂ, Continuous γ ∧
      γ ⟨0,le_rfl,hD₀⟩ = z ∧ γ ⟨D,hD₀,le_rfl⟩ = w ∧
      ∀ x y, distanceTo k Q t (γ x) {γ y} = |y.val - x.val| := by
  obtain ⟨γ,h₁,h₂,h₃⟩ := plane_sharp_samples hk hQ hm t z w hc hD
  have hxy (x y : Icc (0 : ℝ) D) (h : x ≤ y) :
      distanceTo k Q t (γ x) {γ y} = y.val - x.val := by
    apply le_antisymm (h₃ x y h)
    linarith [h₁ x, h₂ y, plane_distanceTo_triangle hk hQ hm t z (γ x) w,
      plane_distanceTo_triangle hk hQ hm t (γ x) (γ y) w]
  have he (x y : Icc (0 : ℝ) D) : distanceTo k Q t (γ x) {γ y} = |y.val - x.val| := by
    rcases le_total x y with h | h
    · rw [hxy x y h, abs_of_nonneg (sub_nonneg.mpr (show x.val ≤ y.val from h))]
    · rw [distanceTo_symm, hxy y x h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (show y.val ≤ x.val from h))]
  refine ⟨γ,continuous_iff_continuousAt.mpr (fun x => ?_),?_,?_,he⟩
  · apply (plane_distanceTo_tendsto_iff hk hQ hm t (γ x)).mp
    simp_rw [he]
    have h : Continuous (fun y : Icc (0 : ℝ) D => |y.val - x.val|) := by fun_prop
    simpa only [sub_self, abs_zero] using (h.continuousAt (x := x)).tendsto
  · by_contra h
    exact (plane_distanceTo_pos hk hQ hm t h).not_ge (h₁ ⟨0,le_rfl,hD₀⟩)
  · by_contra h
    have hle := h₂ ⟨D,hD₀,le_rfl⟩
    dsimp only at hle
    rw [sub_self] at hle
    exact (plane_distanceTo_pos hk hQ hm t (Ne.symm h)).not_ge hle


def IsGeodesicSegment (k : ℕ) (Q : Polynomial ℂ) (t : ℂ) (D : ℝ) (γ : ℝ → ℂ) : Prop :=
  γ 0 = t ∧ Continuous γ ∧
    ∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ D → distanceTo k Q t (γ r) {γ s} = s-r

theorem inner_geodesic_between (hk : 0 < k) (hm : m < k) (z : ℂ)
    (hd : D = innerDistance k m 1 z) :
    ∃ γ, IsGeodesicSegment k (X^m) 1 D γ ∧ γ D = z := by
  have hD : 0 ≤ D := by rw [hd]; exact distanceTo_nonneg _ _ _ _ _
  obtain ⟨γ,hγ,h₁,h₂,h₃⟩ := plane_geodesic_between hk (pow_ne_zero _ X_ne_zero)
    (inner_multiplicity hm) 1 1 z (inner_ball_compact hk hm) hd hD
  let f := Set.projIcc 0 D hD
  refine ⟨γ ∘ f,⟨?_,hγ.comp (continuous_projIcc),?_⟩,?_⟩
  · change γ (projIcc 0 D hD 0) = 1
    rw [projIcc_of_mem _ (left_mem_Icc.mpr hD)]
    exact h₁
  · intro r s hr hrs hs
    rw [Function.comp_apply,Function.comp_apply,h₃]
    simp only [f,projIcc_of_mem _ (show r ∈ Icc 0 D from ⟨hr,hrs.trans hs⟩),
      projIcc_of_mem _ (show s ∈ Icc 0 D from ⟨hr.trans hrs,hs⟩),abs_of_nonneg (sub_nonneg.mpr hrs)]
  · change γ (projIcc 0 D hD D) = z
    rw [projIcc_of_mem _ (right_mem_Icc.mpr hD)]
    exact h₂

end HeunSpectralTrees.Geometry
