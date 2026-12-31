module

public import HeunSpectralTrees.Geometry.Chord
public import HeunSpectralTrees.Geometry.Cone
public import HeunSpectralTrees.Geometry.Metric
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Existence of finite comparison curves for every pair of points -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial MeasureTheory Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}

/-- A translated interval is allowed in the single-pole comparison. -/
theorem local_pole_integrable (z v ξ : ℂ) (hv : ‖v‖ = 1)
    {a b p : ℝ} (hab : a ≤ b) (hp : -1 < p) (hp' : p ≤ 0) :
    IntervalIntegrable (fun x : ℝ => ‖z + (x : ℂ) * v - ξ‖ ^ p) volume a b := by
  have hh := (single_chord_bound (z + (a : ℂ) * v) v ξ hv (sub_nonneg.mpr hab)
    hp hp').1.comp_sub_right a
  rw [zero_add, sub_add_cancel] at hh
  apply hh.congr
  intro x _
  dsimp only
  rw [Complex.ofReal_sub, show z + (a : ℂ) * v + ((x : ℂ) - a) * v = z + x * v by ring]

theorem density_at_factor {P : Polynomial ℂ} {a : ℂ} {m : ℕ}
    (h : Q = (X - C a)^m * P) (k : ℕ) (t w : ℂ) :
    density k Q t w = (‖w - t‖ ^ (1 / (k : ℝ)) / ‖P.eval w‖ ^ (1 / (k : ℝ))) *
      ‖w - a‖ ^ (-((m : ℝ) * (1 / (k : ℝ)))) := by
  rw [density, h, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_div, norm_mul,
    norm_pow, mul_comm (‖w - a‖ ^ m),
    Real.div_rpow (norm_nonneg _) (mul_nonneg (norm_nonneg _) (by positivity)),
    Real.mul_rpow (norm_nonneg _) (by positivity), Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast_mul (norm_nonneg _), ← div_eq_mul_inv, div_div]

/-- The ambient density on any unit-speed line is locally integrable,
including at the moving mark and at all multiple roots. -/
theorem density_on_line (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ a : ℂ, Q.rootMultiplicity a < k) (t z v : ℂ) (hv : ‖v‖ = 1) :
    LocallyIntegrable (fun x : ℝ => density k Q t (z + (x : ℂ) * v)) volume := by
  intro x
  let w := fun u : ℝ => z + (u : ℂ) * v
  let m := Q.rootMultiplicity (w x)
  let α := 1 / (k : ℝ)
  obtain ⟨P,hP,hp⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ (w x)
  have hpx : P.eval (w x) ≠ 0 := fun he => hp (dvd_iff_isRoot.mpr he)
  have hw : Continuous w := by unfold w; fun_prop
  have hpc : Continuous (fun y => P.eval (w y)) := P.continuous.comp hw
  have hs : {y | P.eval (w y) ≠ 0} ∈ 𝓝 x :=
    hpc.continuousAt.eventually_ne hpx
  obtain ⟨a,b,hx,hnh,hs'⟩ := exists_Icc_mem_subset_of_mem_nhds hs
  have hab := hx.1.trans hx.2
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm' : (m : ℝ) < k := by exact_mod_cast hm (w x)
  have hα : 0 ≤ α := by unfold α; positivity
  have hp' : -1 < -((m : ℝ) * α) := by
    apply neg_lt_neg
    unfold α
    rw [← mul_div_assoc, mul_one]
    exact (div_lt_one hk').mpr hm'
  have hi := local_pole_integrable z v (w x) hv hab hp'
    (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg m) hα))
  have hcont : ContinuousOn (fun y => ‖w y - t‖ ^ α / ‖P.eval (w y)‖ ^ α) (uIcc a b) := by
    rw [uIcc_of_le hab]
    apply ContinuousOn.div
    · exact ((hw.sub continuous_const).norm.rpow_const fun _ => Or.inr hα).continuousOn
    · exact (hpc.norm.rpow_const fun _ => Or.inr hα).continuousOn
    · intro y hy
      exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hs' hy)) _).ne'
  refine ⟨Icc a b, hnh, (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp ?_⟩
  apply (hi.continuousOn_mul hcont).congr
  intro y _
  exact (density_at_factor hP k t (w y)).symm

/-- In particular, none of the two-point infima are infima of empty sets. -/
theorem pathCosts_nonempty (hk : 0 < k) (hd : Q.natDegree = k + 1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t z w : ℂ) :
    (pathCosts k Q t z {w}).Nonempty := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  by_cases he : w = z
  · subst w
    refine ⟨0, 0, fun _ => 0, le_rfl, ?_, ?_, ?_, ?_⟩ <;> simp
  let L := ‖w - z‖
  let v := (w-z) / (L : ℂ)
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, div_self hL.ne']
  have hv' : z + (L : ℂ) * v = w := by
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL.ne')]
    ring
  have hi := (density_on_line hk hQ hm t z v hv).integrableOn_isCompact
    (isCompact_Icc (a := (0 : ℝ)) (b := L))
  refine ⟨_, L, fun _ => v, hL.le, intervalIntegrable_const, ?_, ?_, rfl⟩
  · simpa [Complex.real_smul] using hv'
  · simpa only [intervalIntegral.integral_const, sub_zero, Complex.real_smul, hv, mul_one]
      using (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hi

end HeunSpectralTrees.Geometry
