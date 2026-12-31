module

public import HeunSpectralTrees.Selection.RankHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Similarities preserve the marked minimizing rays and the tie locus
-/

@[expose] public section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {a b : ℂ} {γ : ℝ → ℂ}

theorem similar_ray (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hb : b ≠ 0) (a : ℂ) :
    RayAt (similar a b p) (fun r ↦ a+b*γ r) := by
  let q := similar a b p
  let f := fun r ↦ a+b*γ r
  have h₀ (r : ℝ) (hr : r ≤ 0) : f r = q.2 := by
    unfold f
    rw [hγ.1 _ hr]
    rfl
  have hd (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      distanceTo k (rootPolynomial q.1) q.2 (f x) {f y} = y-x :=
    (similar_distance hk hb a (γ x) (γ y) p).trans (hγ.2.2.1 x y hx hxy)
  refine ⟨h₀,continuous_const.add (continuous_const.mul hγ.2.1),hd,?_⟩
  obtain ⟨hes,hh⟩ := similar_end hγ hk hm hb a
  rw [← similar_height hk hm hb a,← add_zero (metricHeight _ _ _)] at hh
  have h := exact_escape (f := f) hk (natDegree_rootPolynomial q.1) (monic_rootPolynomial _)
    (similar_multiplicity hm hb a) (fun x y hx hxy ↦ (hd x y hx hxy).le) hes hh
    (by rw [h₀ _ le_rfl,distanceTo_self])
  simpa only [sub_zero,f,q,levelCost] using h.2

theorem similar_tie_of_tie (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hb : b ≠ 0) (a : ℂ)
    (ht : IsTie k (rootPolynomial p.1) p.2) :
    IsTie k (rootPolynomial (similar a b p).1) (similar a b p).2 := by
  obtain ⟨γ,δ,hγ,hδ,hne⟩ := ht
  refine ⟨_,_,similar_ray hγ hk hm hb a,similar_ray hδ hk hm hb a,?_⟩
  intro he
  exact hne (funext fun x ↦ mul_left_cancel₀ hb (add_left_cancel (congrFun he x)))

theorem similar_tie (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hb : b ≠ 0) (a : ℂ) :
    IsTie k (rootPolynomial (similar a b p).1) (similar a b p).2 ↔
      IsTie k (rootPolynomial p.1) p.2 := by
  refine ⟨?_,similar_tie_of_tie hk hm hb a⟩
  intro h
  have h' := similar_tie_of_tie hk (similar_multiplicity hm hb a) (inv_ne_zero hb) (-a/b) h
  rwa [similar_inv hb] at h'

end HeunSpectralTrees.Selection
