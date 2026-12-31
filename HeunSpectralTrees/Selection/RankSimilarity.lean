module

public import HeunSpectralTrees.Geometry.Sample
public import HeunSpectralTrees.Geometry.CompleteRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Similarities transport the density and the full metric
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set MeasureTheory
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {a b z w : ℂ}

def similar (a b : ℂ) (p : Marked k) : Marked k :=
  (fun i ↦ a+b*p.1 i, a+b*p.2)

theorem similar_inv (hb : b ≠ 0) (a : ℂ) (p : Marked k) :
    similar (-a/b) b⁻¹ (similar a b p) = p := by
  apply Prod.ext
  · funext i; simp only [similar]; field_simp; ring
  · simp only [similar]; field_simp; ring

theorem similar_multiplicity (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hb : b ≠ 0) (a : ℂ) (z : ℂ) :
    (rootPolynomial (similar a b p).1).rootMultiplicity z < k := by
  have h := hm ((z-a)/b)
  rw [multiplicity_rootPolynomial] at h ⊢
  have he (i) : z = a+b*p.1 i ↔ (z-a)/b = p.1 i := by
    rw [div_eq_iff hb,sub_eq_iff_eq_add,mul_comm (p.1 i),add_comm]
  simpa only [similar,he] using h

theorem similar_eval (a b z : ℂ) (p : Marked k) :
    (rootPolynomial (similar a b p).1).eval (a+b*z) =
      b^(k+1) * (rootPolynomial p.1).eval z := by
  simp only [eval_rootPolynomial,similar,add_sub_add_left_eq_sub,← mul_sub,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem similar_density (hk : 0 < k) (hb : b ≠ 0) (a z : ℂ) (p : Marked k) :
    density k (rootPolynomial (similar a b p).1) (similar a b p).2 (a+b*z) * ‖b‖ =
      density k (rootPolynomial p.1) p.2 z := by
  have h : a+b*z-(similar a b p).2 = b*(z-p.2) := by simp [similar,mul_sub]
  have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  rw [density,density,h,similar_eval,pow_succ',mul_assoc,
    mul_div_mul_left _ _ hb,mul_comm (b^k),← div_div,norm_div,norm_pow,
    Real.div_rpow (norm_nonneg _) (by positivity),
    ← Real.rpow_natCast_mul (norm_nonneg _),
    mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0),Real.rpow_one,div_mul_cancel₀ _ hn]

theorem similar_cost (hk : 0 < k) (hb : b ≠ 0) (a z w : ℂ) (p : Marked k) :
    pathCosts k (rootPolynomial p.1) p.2 z {w} ⊆
    pathCosts k (rootPolynomial (similar a b p).1) (similar a b p).2 (a+b*z) {a+b*w} := by
  rintro _ ⟨L,v,hL,hv,he,hi,rfl⟩
  have h (x : ℝ) : a+b*z + (∫ u in (0:ℝ)..x, b*v u) =
      a+b*(z + ∫ u in (0:ℝ)..x, v u) := by
    rw [intervalIntegral.integral_const_mul,mul_add,add_assoc]
  refine ⟨L,fun r ↦ b*v r,hL,hv.const_mul b,?_,?_⟩
  · rw [Set.mem_singleton_iff,h,Set.mem_singleton_iff.mp he]
  · dsimp only
    simp_rw [h,norm_mul,← mul_assoc,similar_density hk hb]
    exact ⟨hi,trivial⟩

theorem similar_distance (hk : 0 < k) (hb : b ≠ 0) (a z w : ℂ) (p : Marked k) :
    distanceTo k (rootPolynomial (similar a b p).1) (similar a b p).2 (a+b*z) {a+b*w} =
      distanceTo k (rootPolynomial p.1) p.2 z {w} := by
  have he (z : ℂ) : -a/b+b⁻¹*(a+b*z) = z := by field_simp; ring
  have hi := similar_cost hk (inv_ne_zero hb) (-a/b) (a+b*z) (a+b*w) (similar a b p)
  rw [similar_inv hb,he,he] at hi
  unfold distanceTo
  rw [Subset.antisymm hi (similar_cost hk hb a z w p)]

end HeunSpectralTrees.Selection
