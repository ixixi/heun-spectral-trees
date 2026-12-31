module

public import HeunSpectralTrees.Selection.RankSimilarity
public import HeunSpectralTrees.Geometry.TerminalDirection
import Mathlib.Tactic.Linarith

/-!
# Scaling law for the normalized height and the shortest rays
-/

@[expose] public section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {a b : ℂ} {γ : ℝ → ℂ}

theorem similar_end (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hb : b ≠ 0) (a : ℂ) :
    Tendsto (fun r ↦ ‖a+b*γ r‖) atTop atTop ∧
    Tendsto (fun r ↦ endHeight k (rootPolynomial (similar a b p).1)
      (similar a b p).2 (a+b*γ r) - r) atTop
      (𝓝 (metricHeight k (rootPolynomial p.1) p.2 + Real.log ‖b‖)) := by
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  obtain ⟨hn,ht,_⟩ := hγ.terminal_limit hk hd hQ hm
  have ha : Tendsto (fun r : ℝ ↦ a/(Real.exp r:ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.tendsto_exp_atTop.const_div_atTop _
  have he : Tendsto (fun r ↦ ‖a+b*γ r‖/Real.exp r) atTop
      (𝓝 ‖b*terminalCoefficient γ‖) := by
    have h := (ha.add (ht.const_mul b)).norm
    rw [zero_add] at h
    refine h.congr' (Eventually.of_forall fun r ↦ ?_)
    rw [← mul_div_assoc,← add_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hn' := norm_pos_iff.mpr (mul_ne_zero hb hn)
  have hes : Tendsto (fun r ↦ ‖a+b*γ r‖) atTop atTop :=
    (he.pos_mul_atTop hn' Real.tendsto_exp_atTop).congr' (Eventually.of_forall
      fun r ↦ div_mul_cancel₀ _ (Real.exp_pos r).ne')
  have hl := he.log hn'.ne'
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr hn),
    hγ.terminal_norm hk hd hQ hm,Real.log_exp,add_comm] at hl
  have hh := (endHeight_difference_log (γ := fun r ↦ a+b*γ r) hk
    (natDegree_rootPolynomial (similar a b p).1) (monic_rootPolynomial _)
    (similar a b p).2 hes).add hl
  rw [zero_add] at hh
  refine ⟨hes,hh.congr' ?_⟩
  filter_upwards [hes.eventually (eventually_gt_atTop 0)] with r hr
  rw [Real.log_div (ne_of_gt hr) (Real.exp_pos _).ne',Real.log_exp,sub_add_sub_cancel]

theorem similar_height_le (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hb : b ≠ 0) (a : ℂ) :
    metricHeight k (rootPolynomial p.1) p.2 + Real.log ‖b‖ ≤
      metricHeight k (rootPolynomial (similar a b p).1) (similar a b p).2 := by
  let q := similar a b p
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm p.2
  have hmq := similar_multiplicity hm hb a
  obtain ⟨L,hL⟩ := (eventually_regularLevel hk (natDegree_rootPolynomial q.1)
    (monic_rootPolynomial _) q.2).exists
  obtain ⟨hes,hh⟩ := similar_end hγ hk hm hb a
  have h := bound_from_escape (f := fun s ↦ a+b*γ s) hk (natDegree_rootPolynomial q.1)
    hmq (fun x y hx hy ↦ (similar_distance hk hb a (γ x) (γ y) p).trans_le
      (hγ.2.2.1 x y hx hy).le) hes hh le_rfl hL (Or.inl (show q.2 = q.2 from rfl))
  rw [hγ.1 _ le_rfl,show a+b*p.2 = q.2 from rfl,distanceTo_self,add_zero,add_zero] at h
  rw [hL.height hk (natDegree_rootPolynomial q.1) (monic_rootPolynomial _) hmq]
  exact h

theorem similar_height (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hb : b ≠ 0) (a : ℂ) :
    metricHeight k (rootPolynomial (similar a b p).1) (similar a b p).2 =
      metricHeight k (rootPolynomial p.1) p.2 + Real.log ‖b‖ := by
  have h := similar_height_le hk (similar_multiplicity hm hb a) (inv_ne_zero hb) (-a/b)
  rw [similar_inv hb,norm_inv,Real.log_inv,← sub_eq_add_neg] at h
  exact le_antisymm (sub_le_iff_le_add.mp h) (similar_height_le hk hm hb a)

end HeunSpectralTrees.Selection
