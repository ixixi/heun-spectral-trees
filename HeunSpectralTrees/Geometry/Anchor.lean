module

public import HeunSpectralTrees.Geometry.HeightContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform comparison with a fixed starting point -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {a t u z x : ℂ} {e r d B : ℝ}

theorem anchor_growth (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hB : (1+distanceTo k Q a a {x})^2 ≤ B*(1+‖x-a‖))
    (ht : d ≤ 1+2*distanceTo k Q a z {x}) (hd' : 0 ≤ d) :
    (1+d)^2 ≤ 4*((1+distanceTo k Q a z {a})^2*B)*(1+‖x-a‖) := by
  have hp := distanceTo_nonneg k Q a z {a}
  have hq := distanceTo_nonneg k Q a a {x}
  have hu : 1 + d ≤ 2 * (1+distanceTo k Q a z {a}) * (1+distanceTo k Q a a {x}) := by
    linarith [distanceTo_triangle hk hd hm a z a x, mul_nonneg hp hq]
  refine ((sq_le_sq₀ (by positivity) (by positivity)).mpr hu).trans ?_
  linarith [mul_le_mul_of_nonneg_left hB (sq_nonneg (1+distanceTo k Q a z {a}))]

theorem compare_at_anchor (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (a z : ℂ) (he : 0 < e) :
    ∀ᶠ t in 𝓝 a, ∀ w, distanceTo k Q a z {w} ≤ e + distanceTo k Q t z {w} := by
  let b := e/2
  have hb : 0 < b := half_pos he
  let c := b/3
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨A,hA,hgrowth⟩ := distance_growth hk hd hQ hm a
  let B := (1+distanceTo k Q a z {a})^2*A
  have hB : 0 < B := by
    have hp := distanceTo_nonneg k Q a z {a}
    unfold B
    positivity
  obtain ⟨r,hr,hsmall⟩ := uniform_disk hk hd hm a a hc
  obtain ⟨η,hη,hcomp⟩ := compare_marks hk hd hQ hm a zero_lt_one one_lt_two
  obtain ⟨ρ,hρ,hadd⟩ := compare_marks_additive hk hd hQ hm a hc
  let δ := min (min 1 η) (min ρ (min (r/2) (b/(16*B*(1+1/r)))))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [ball_mem_nhds a hδ] with t ht w
  rw [mem_ball,dist_eq_norm] at ht
  obtain ⟨ht₁,ht₂,ht₃,ht₄⟩ := show ‖t-a‖ ≤ min 1 η ∧ ‖t-a‖ ≤ ρ ∧ ‖t-a‖ ≤ r/2 ∧
      ‖t-a‖ ≤ b/(16*B*(1+1/r)) by
    exact ⟨(le_min_iff.mp ht.le).1, (le_min_iff.mp (le_min_iff.mp ht.le).2).1,
      le_min_iff.mp (le_min_iff.mp (le_min_iff.mp ht.le).2).2⟩
  have hprof : ∀ x : ℂ, let d := distanceTo k Q t z {x}
      distanceTo k Q a z {x} < distanceAllowance b d ∨
      ∃ C : ℝ, 1 ≤ C ∧ (∀ᶠ y in 𝓝 x, ‖y-a‖ ≤ C * ‖y-t‖) ∧
        ∀ᶠ s in 𝓝[>] d, distanceAllowance b d + C*(s-d) ≤ distanceAllowance b s := by
    intro x d
    have h₀ : 0 ≤ d := distanceTo_nonneg _ _ _ _ _
    rcases le_or_gt ‖x-a‖ r with hx|hx
    · have hl := hsmall a (by simp) x hx
      have hu := hsmall t (le_min_iff.mp ht₁).1 x hx
      have hm₁ := hadd t a ht₂ (by simpa using hρ.le) z
      rw [distanceTo_symm k Q a a z,distanceTo_symm k Q t a z] at hm₁
      rw [distanceTo_symm k Q t a x] at hu
      left
      refine lt_of_lt_of_le ?_ (distanceAllowance_bounds hb h₀).1
      unfold d
      linarith [distanceTo_triangle hk hd hm a z a x, distanceTo_triangle hk hd hm t z x a,
        show 3*c = b by unfold c; ring]
    have hcoarse : d ≤ 1+2*distanceTo k Q a z {x} :=
      hcomp a t (by simpa using hη.le) (le_min_iff.mp ht₁).2 z x
    have hsq := anchor_growth hk hd hm (hgrowth x) hcoarse h₀
    have hsum : ‖t-a‖ + ‖a-a‖ ≤ b/(16*B*(1+1/r)) := by simpa using ht₄
    exact Or.inr ⟨_,le_add_of_nonneg_right (by positivity),
      far_slope hb hB hr hx ht₃ hsum hsq h₀,distanceAllowance_slope hb h₀⟩
  have h := distance_profile hk hd hQ hm (distanceAllowance_continuous b)
    ((show 0 ≤ b+0 by positivity).trans (distanceAllowance_bounds hb le_rfl).1)
    hprof w
  exact h.trans ((distanceAllowance_bounds hb (distanceTo_nonneg _ _ _ _ _)).2.trans_eq
    (by rw [add_halves]))

end HeunSpectralTrees.Geometry
