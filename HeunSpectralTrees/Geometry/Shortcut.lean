module

public import HeunSpectralTrees.Geometry.Legs
public import HeunSpectralTrees.Geometry.Radial
public import HeunSpectralTrees.Geometry.Concatenation
public import HeunSpectralTrees.Geometry.Reversal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A path through a positive-curvature tip cannot minimize -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter MeasureTheory Metric
open scoped Topology Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t z x y v : ℂ} {p d A B R : ℝ}

/-- The cost of each leg has the same strict uniform saving. -/
theorem bypass_cost (hp : -1 < p) (hp' : p < 0) (hd : 0 < d) (hd' : d < 1/2)
    (hR : 0 < R) (hx : ‖x‖ = R) (hv : ‖v‖ = 2*d*R)
    (hn : 0 ≤ x.re*v.re + x.im*v.im) (hB : 0 < B)
    (hreg : ∀ w : ℂ, 0 < ‖w-z‖ → ‖w-z‖ ≤ R →
      density k Q t w ≤ B * ‖w-z‖ ^ p) :
    distanceTo k Q t (z+v) {z+x} ≤ radial (B * bypassFactor p d) p R := by
  let w := fun u : ℝ => z + v + (u:ℂ) * (x-v)
  let f := fun u => density k Q t (w u) * ‖x-v‖
  let C := B * R^p * ((1+4*d^2)*R)
  have hf : Measurable f := by unfold f density w; fun_prop
  have hf' (u) : 0 ≤ f u := mul_nonneg (density_nonneg k Q t _) (norm_nonneg _)
  have hleg (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
      u*R ≤ ‖w u-z‖ ∧ (1-u)*(2*d*R) ≤ ‖w u-z‖ ∧ ‖w u-z‖ ≤ R := by
    rw [show w u-z = v + (u:ℂ)*(x-v) by unfold w; ring]
    exact bypass_leg hd' hx hv hn hu hu'
  have hbound (u a : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : 0 < a)
      (h : a*R ≤ ‖w u-z‖) : f u ≤ C * a ^ p := by
    have hpos := mul_pos ha hR
    have hρ := (hreg _ (hpos.trans_le h) (hleg u hu hu').2.2).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos h hp'.le) hB.le)
    refine (mul_le_mul hρ (bypass_speed hx hv hn) (norm_nonneg _) (by positivity)).trans ?_
    unfold C
    rw [Real.mul_rpow ha.le hR.le]
    exact le_of_eq (by ring)
  obtain ⟨hi,hh⟩ := cutoff_integral (B := C) hp hd hd' hf hf' (by
    intro u hu
    have hu' : u ≤ 1 := by linarith [hu.2]
    exact hbound u d hu.1.le hu' hd ((show d*R ≤ (1-u)*(2*d*R) by
      nlinarith [mul_nonneg (sub_nonneg.mpr (show u ≤ 1/2 by linarith [hu.2]))
        (mul_pos hd hR).le]).trans (hleg u hu.1.le hu').2.1)) (by
    intro u hu
    have hu' := hd.trans hu.1
    exact hbound u u hu'.le hu.2.le hu' (hleg u hu'.le hu.2.le).1)
  have hcost : (∫ u in (0:ℝ)..1, f u) ∈ pathCosts k Q t (z+v) {z+x} := by
    refine ⟨1,fun _ => x-v,zero_le_one,intervalIntegrable_const,?_,?_,?_⟩
    · simp
    · simpa only [intervalIntegral.integral_const,sub_zero,Complex.real_smul] using hi
    · simp only [f,w,intervalIntegral.integral_const,sub_zero,Complex.real_smul]
  refine ((distanceTo_le k Q t hcost).trans hh).trans ?_
  unfold C radial bypassFactor
  rw [Real.rpow_add hR,Real.rpow_one]
  exact le_of_eq (by ring)

/-- The same bypass point shortens the two radial legs simultaneously.
No angular assumption is made on the two points of the circle. -/
theorem shortcut (hk : 0 < k) (hdeg : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hp : -1 < p) (hp' : p < 0) (hd : 0 < d) (hd' : d < 1/2)
    (hR : 0 < R) (hx : ‖x-z‖ = R) (hy : ‖y-z‖ = R)
    (hA : 0 < A) (hB : 0 < B) (hsave : B * bypassFactor p d < A)
    (hreg : ∀ w : ℂ, 0 < ‖w-z‖ → ‖w-z‖ ≤ R →
      ContinuousAt (density k Q t) w ∧ A * ‖w-z‖ ^ p ≤ density k Q t w ∧
      density k Q t w ≤ B * ‖w-z‖ ^ p) :
    distanceTo k Q t x {y} < distanceTo k Q t x {z} + distanceTo k Q t z {y} := by
  obtain ⟨v,hv,hvx,hvy⟩ := bypass_vertex hd (x-z) (y-z)
  rw [hx] at hv
  have hleg (w : ℂ) (hw : ‖w-z‖ = R)
      (hn : 0 ≤ (w-z).re*v.re + (w-z).im*v.im) :
      distanceTo k Q t (z+v) {w} < distanceTo k Q t z {w} := by
    have hl := radial_lower hk hdeg hm hp hA
      (fun u hu hu' => ⟨(hreg u hu hu').1,(hreg u hu hu').2.1⟩)
      (hR.trans_eq hw.symm) hw.le
    have hu := bypass_cost hp hp' hd hd' hR hw hv hn hB
      (fun u hu hu' => (hreg u hu hu').2.2)
    rw [add_sub_cancel] at hu
    rw [hw] at hl
    exact hu.trans_lt ((div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right hsave (Real.rpow_pos_of_pos hR (p+1))) (by linarith : 0 < p+1)).trans_le hl)
  apply (distanceTo_triangle hk hdeg hm t x (z+v) y).trans_lt
  rw [distanceTo_symm k Q t x (z+v),distanceTo_symm k Q t x z]
  exact add_lt_add (hleg x hx hvx) (hleg y hy hvy)

end HeunSpectralTrees.Geometry
