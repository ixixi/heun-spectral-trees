module

public import HeunSpectralTrees.Geometry.Arclength
public import HeunSpectralTrees.Geometry.Proper
import Mathlib.Tactic.Linarith

/-! # Geodesics in the moving metric

The sampled competitors live in a single product of compact balls. The
conditions for being nonexpanding are closed in the product topology.
This avoids any need for smooth convergence near a conical point.
-/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set

variable {k : ℕ} {Q : Polynomial ℂ}

/-- Compactness removes the endpoint error simultaneously at every time. -/
theorem sharp_samples (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (t z w : ℂ) {D : ℝ} (hD : D = distanceTo k Q t z {w}) :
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
    (continuous_distanceTo hk hd hm t).comp (hf.prodMk hg)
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
      compact_metric_ball hk hd hQ hm t z x.val)).of_isClosed_subset (hclosed ε)
    exact fun _ hγ x _ => hγ.1 x
  have hne (ε : Ioi (0 : ℝ)) : (S ε).Nonempty := by
    have hl : sInf (pathCosts k Q t z {w}) < D + ε.val := by
      rw [hD]
      exact lt_add_of_pos_right _ ε.property
    obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt (pathCosts_nonempty hk hd hm t z w) hl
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
theorem geodesic_between (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (t z w : ℂ) {D : ℝ} (hD : D = distanceTo k Q t z {w}) (hD₀ : 0 ≤ D) :
    ∃ γ : Icc (0 : ℝ) D → ℂ, Continuous γ ∧
      γ ⟨0,le_rfl,hD₀⟩ = z ∧ γ ⟨D,hD₀,le_rfl⟩ = w ∧
      ∀ x y, distanceTo k Q t (γ x) {γ y} = |y.val - x.val| := by
  obtain ⟨γ,h₁,h₂,h₃⟩ := sharp_samples hk hd hQ hm t z w hD
  have hxy (x y : Icc (0 : ℝ) D) (h : x ≤ y) :
      distanceTo k Q t (γ x) {γ y} = y.val - x.val := by
    apply le_antisymm (h₃ x y h)
    linarith [h₁ x, h₂ y, distanceTo_triangle hk hd hm t z (γ x) w,
      distanceTo_triangle hk hd hm t (γ x) (γ y) w]
  have he (x y : Icc (0 : ℝ) D) : distanceTo k Q t (γ x) {γ y} = |y.val - x.val| := by
    rcases le_total x y with h | h
    · rw [hxy x y h, abs_of_nonneg (sub_nonneg.mpr (show x.val ≤ y.val from h))]
    · rw [distanceTo_symm, hxy y x h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (show y.val ≤ x.val from h))]
  refine ⟨γ,continuous_iff_continuousAt.mpr (fun x => ?_),?_,?_,he⟩
  · apply (distanceTo_tendsto_iff hk hd hm t (γ x)).mp
    simp_rw [he]
    have h : Continuous (fun y : Icc (0 : ℝ) D => |y.val - x.val|) := by fun_prop
    simpa only [sub_self, abs_zero] using (h.continuousAt (x := x)).tendsto
  · by_contra h
    exact (distanceTo_pos hk hd hm t h).not_ge (h₁ ⟨0,le_rfl,hD₀⟩)
  · by_contra h
    have hle := h₂ ⟨D,hD₀,le_rfl⟩
    dsimp only at hle
    rw [sub_self] at hle
    exact (distanceTo_pos hk hd hm t (Ne.symm h)).not_ge hle

end HeunSpectralTrees.Geometry
