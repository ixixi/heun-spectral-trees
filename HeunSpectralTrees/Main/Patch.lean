module

public import HeunSpectralTrees.Main.Admission
public import HeunSpectralTrees.Main.Domain
public import HeunSpectralTrees.Main.OuterHeight
public import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith

/-! # From fixed-polynomial exterior identities to an open joint patch

Only a pointwise threshold for each leading polynomial is needed.
The open set produced here can be arbitrarily far out in the exterior.
-/

@[expose] public noncomputable section

namespace HeunSpectralTrees

open Selection Geometry Periods Polynomial MeasureTheory Filter Topology Metric Bornology Set

variable {k : ℕ} (A : Operator k)

theorem determinant_of_dense {x : JointPoint k} {D : Set (JointPoint k)}
    {U : JointPoint k → ℝ}
    (hx : x ∈ closure D)
    (hc : ContinuousAt U x)
    (hn : ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x r, jointDet A n y ≠ 0)
    (ht : ∀ y ∈ D, Tendsto (fun n => normalizedDet A n y) atTop (𝓝 (U y))) :
    Tendsto (fun n => normalizedDet A n x) atTop (𝓝 (U x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨r,hr,hne⟩ := hn
  obtain ⟨δ,hδ,hd⟩ := joint_equi hr hne h3
  obtain ⟨y,⟨hy,hu⟩,hD⟩ := mem_closure_iff_nhds.mp hx _
    (inter_mem (ball_mem_nhds x hδ) (hc (ball_mem_nhds (U x) h3)))
  have hyu : dist (U y) (U x) < ε/3 := mem_ball.mp hu
  filter_upwards [hd,(ht y hD).eventually (ball_mem_nhds _ h3)] with n hn h
  have h₁ := dist_triangle (normalizedDet A n x) (normalizedDet A n y) (U y)
  have h₂ := dist_triangle (normalizedDet A n x) (U y) (U x)
  have h₃ : dist (normalizedDet A n y) (U y) < ε/3 := mem_ball.mp h
  linarith [hn y hy]

/-- A pointwise exterior identity suffices, even if the radii are not controlled
on a parameter neighborhood. -/
theorem open_patch_of_translates {D S : Set (JointPoint k)}
    (hD : IsOpen D) (h₀ : D.Nonempty)
    (h : ∀ x ∈ D, ∃ n : ℕ, (x.1,x.2+(n:ℂ)) ∈ S ∩ D) :
    (D ∩ interior (closure S)).Nonempty := by
  let T (n : ℕ) : JointPoint k ≃ₜ JointPoint k := Homeomorph.addRight (0,(n:ℂ))
  let V (n : ℕ) := Dᶜ ∪ T n ⁻¹' (S ∩ D)
  have hall : ⋃ n, closure (V n) = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ D
    · obtain ⟨n,hn⟩ := h x hx
      exact mem_iUnion.mpr ⟨n, subset_closure (Or.inr (by
        change (x.1+0,x.2+(n:ℂ)) ∈ S ∩ D
        rwa [add_zero]))⟩
    exact mem_iUnion.mpr ⟨0,subset_closure (Or.inl hx)⟩
  have hd := dense_iUnion_interior_of_closed (f := fun n => closure (V n))
    (fun _ => isClosed_closure) hall
  obtain ⟨x,hxi,hx⟩ := hd.exists_mem_open hD h₀
  obtain ⟨n,hn⟩ := mem_iUnion.mp hxi
  let W := D ∩ interior (closure (V n))
  have hW : IsOpen W := hD.inter isOpen_interior
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp (interior_subset hn) _
    (hW.mem_nhds ⟨hx,hn⟩)
  refine ⟨T n y, (Or.resolve_left hy' (not_not.mpr hy.1)).2, ?_⟩
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (((T n).isOpenMap W hW).mem_nhds
    (mem_image_of_mem _ hy)) ?_)
  rintro _ ⟨z,hz,rfl⟩
  have hz' : z ∈ closure (T n ⁻¹' (S ∩ D)) := by
    have hh := interior_subset hz.2
    change z ∈ closure (Dᶜ ∪ T n ⁻¹' (S ∩ D)) at hh
    rw [closure_union,hD.isClosed_compl.closure_eq] at hh
    exact hh.resolve_left (not_not.mpr hz.1)
  exact closure_mono inter_subset_left
    (image_closure_subset_closure_image (T n).continuous (mem_image_of_mem _ hz')
      |> closure_mono (image_preimage_subset _ _))

theorem patch_of_outer (hk : 1 < k)
    (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    ∃ x ∈ oneRayDomain k, ∀ᶠ y in 𝓝 x,
      Tendsto (fun n => normalizedDet A n y) atTop (𝓝 (centeredHeight y)) := by
  have hD := oneRay_open A.pos
  have hout (b : Fin (k+1) → ℂ) (hb : ∀ z, (monicPolynomial b).rootMultiplicity z < k) :
      ∀ᶠ t in cobounded ℂ, (b,t) ∈ oneRayDomain k ∧
        centeredHeight (b,t) = exteriorPotential (withLeading b A) t := by
    have hh := (withLeading b A).outer hk (by rw [withLeading_top]; exact hb)
    rw [withLeading_top] at hh
    filter_upwards [hh] with t he
    exact ⟨⟨hb,he.1,he.2.1⟩,he.2.2⟩
  let S : Set (JointPoint k) := {y | Tendsto (fun n => normalizedDet A n y)
    atTop (𝓝 (centeredHeight y))}
  have h₀ : (oneRayDomain k).Nonempty := by
    obtain ⟨t,ht,_⟩ := (hout (fun i => (A.Q k).coeff i)
      (by rw [recover_monicPolynomial]; exact hm)).exists
    exact ⟨_,ht⟩
  have h (x : JointPoint k) (hx : x ∈ oneRayDomain k) :
      ∃ n : ℕ, (x.1,x.2+(n:ℂ)) ∈ S ∩ oneRayDomain k := by
    obtain ⟨R,_,hr⟩ := exterior_joint A x.1
    have ht : Tendsto (fun n : ℕ => x.2 + (n:ℂ)) atTop (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ) - ‖x.2‖) (fun n => ?_)
        (tendsto_atTop.mpr fun b => (tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop (b + ‖x.2‖))).mono fun _ hi => le_sub_iff_add_le.mpr hi)
      rw [add_comm x.2, ← Complex.norm_natCast n]
      simpa only [norm_neg, sub_neg_eq_add] using norm_sub_norm_le (n:ℂ) (-x.2)
    obtain ⟨n,⟨hn,he⟩,hb⟩ := (ht.eventually
      ((hout x.1 hx.1).and (eventually_cobounded_le_norm (R+1)))).exists
    refine ⟨n,?_,hn⟩
    change Tendsto _ _ (𝓝 (centeredHeight (x.1,x.2+(n:ℂ))))
    rw [he]
    exact hr _ (mem_closedBall_self zero_le_one) _ ((lt_add_one _).trans_le hb)
  obtain ⟨x,hx,hs⟩ := open_patch_of_translates hD h₀ h
  refine ⟨x,hx,?_⟩
  filter_upwards [hD.mem_nhds hx, mem_interior_iff_mem_nhds.mp hs] with y hy hys
  exact determinant_of_dense A hys (centeredHeight_continuous A.pos hy)
    (joint_exclusion A hk hy.2.1 (oneRay_exclusion A.pos y hy)) (fun _ hz => hz)

end HeunSpectralTrees
