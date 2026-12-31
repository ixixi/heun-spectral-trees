module

public import HeunSpectralTrees.Geometry.Positive
public import HeunSpectralTrees.Geometry.Concatenation
public import HeunSpectralTrees.Geometry.Reversal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The metric topology at all finite points -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial MeasureTheory Filter Set
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}

/-- The exponent of a comparison chord is strictly positive even at a multiple root. -/
theorem chord_exponent_pos (hk : 0 < k) {m : ℕ} (hm : m < k) :
    0 < -((m : ℝ) * (1 / (k : ℝ))) + 1 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm' : (m : ℝ) < k := by exact_mod_cast hm
  rw [← mul_div_assoc, mul_one, neg_add_eq_sub]
  exact sub_pos.mpr ((div_lt_one hk').mpr hm')

/-- No choice of direction enters the upper bound. -/
theorem local_distance_bound (hk : 0 < k) (hQ : Q ≠ 0) (t z : ℂ)
    (hm : Q.rootMultiplicity z < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, distanceTo k Q t z {w} ≤
      C * ‖w-z‖ ^ (-((Q.rootMultiplicity z : ℝ) * (1 / (k : ℝ))) + 1) := by
  let a := 1 / (k : ℝ)
  let p := -((Q.rootMultiplicity z : ℝ) * a)
  have ha : 0 ≤ a := by unfold a; positivity
  have hp : 0 < p + 1 := chord_exponent_pos hk hm
  have hp' : p ≤ 0 := neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) ha)
  obtain ⟨P,hP,hpP⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ z
  have hn : P.eval z ≠ 0 := fun h => hpP (dvd_iff_isRoot.mpr h)
  let g := fun w : ℂ => ‖w - t‖ ^ a / ‖P.eval w‖ ^ a
  have hgz : 0 ≤ g z := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hg : ContinuousAt g z := by
    have h₁ : Continuous (fun w : ℂ => ‖w - t‖ ^ a) :=
      (continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr ha
    have h₂ : Continuous (fun w : ℂ => ‖P.eval w‖ ^ a) :=
      P.continuous.norm.rpow_const fun _ => Or.inr ha
    exact h₁.continuousAt.div h₂.continuousAt
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _).ne'
  let B := g z + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos hgz zero_lt_one
  have he : ∀ᶠ y in 𝓝 z, g y < B := hg.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,hg'⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨B * 2 / (p+1), div_pos (mul_pos hB zero_lt_two) hp, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  by_cases heq : w = z
  · subst w
    rw [distanceTo_self]
    exact mul_nonneg (div_pos (mul_pos hB zero_lt_two) hp).le
      (Real.rpow_nonneg (norm_nonneg _) _)
  let L := ‖w-z‖
  let v := (w-z) / (L : ℂ)
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hLr : L < r := by simpa [L, Metric.mem_ball, dist_eq_norm] using hw
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, div_self hL.ne']
  have hfin : z + (L : ℂ) * v = w := by
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL.ne')]
    ring
  let σ := fun x : ℝ => z + (x : ℂ) * v
  have hσ : Continuous σ := by unfold σ; fun_prop
  have hf : Measurable (fun x => density k Q t (σ x)) := by
    have hq : Measurable (fun x => Q.eval (σ x)) := (Q.continuous.comp hσ).measurable
    unfold density
    fun_prop
  have hle (x : ℝ) (hx : x ∈ Ioo 0 L) :
      density k Q t (σ x) ≤ B * ‖σ x - z‖ ^ p := by
    have hd : dist (σ x) z < r := by
      simp only [dist_eq_norm, σ, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hx.1, hv, mul_one]
      exact hx.2.trans hLr
    rw [density_at_factor hP]
    exact mul_le_mul_of_nonneg_right (hg' hd).le (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hi,hint⟩ := single_chord_bound z v z hv hL.le
    (show -1 < p by linarith) hp'
  obtain ⟨hi',hle'⟩ := interval_comparison hL.le hf
    (fun x => density_nonneg k Q t (σ x)) (hi.const_mul B) hle
  rw [intervalIntegral.integral_const_mul] at hle'
  have hbound := distanceTo_le_chord k Q t z v hv hL.le hi'
  rw [hfin] at hbound
  refine (hbound.trans hle').trans ((mul_le_mul_of_nonneg_left hint hB.le).trans_eq ?_)
  change B * (2 * L ^ (p + 1) / (p + 1)) = B * 2 / (p + 1) * L ^ (p + 1)
  ring

/-- Euclidean convergence implies convergence in the moving metric. -/
theorem distanceTo_tendsto_zero (hk : 0 < k) (hQ : Q ≠ 0) (t z : ℂ)
    (hm : Q.rootMultiplicity z < k) :
    Tendsto (fun w => distanceTo k Q t z {w}) (𝓝 z) (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := local_distance_bound hk hQ t z hm
  have hp := chord_exponent_pos hk hm
  refine squeeze_zero' (Eventually.of_forall fun _ => distanceTo_nonneg _ _ _ _ _) hC ?_
  have h := ((continuous_id.sub (continuous_const (y := z))).norm.rpow_const
    (fun _ => Or.inr hp.le)).const_mul C
  simpa only [Pi.sub_apply, id_eq, sub_self, norm_zero, Real.zero_rpow hp.ne', mul_zero] using
    (h.continuousAt (x := z)).tendsto

/-- A filter converges in the moving metric precisely when it converges in
the ordinary plane. This statement also includes the tips. -/
theorem distanceTo_tendsto_iff (hk : 0 < k) (hd : Q.natDegree = k + 1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t z : ℂ)
    {ι : Type*} {l : Filter ι} {f : ι → ℂ} :
    Tendsto (fun i => distanceTo k Q t z {f i}) l (𝓝 0) ↔ Tendsto f l (𝓝 z) := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  constructor
  · intro hh
    rw [Metric.tendsto_nhds]
    intro ρ hρ
    obtain ⟨δ,hδ,h⟩ := positive_exit_cost k hQ t z hρ
    filter_upwards [hh.eventually (gt_mem_nhds hδ)] with i hi
    rw [dist_eq_norm]
    exact lt_of_not_ge fun hρ' => hi.not_ge
      (le_csInf (pathCosts_nonempty hk hd hm t z (f i)) (h (f i) hρ'))
  · exact (distanceTo_tendsto_zero hk hQ t z (hm z)).comp

theorem distanceTo_change (hk : 0 < k) (hd : Q.natDegree = k + 1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t z w x y : ℂ) :
    |distanceTo k Q t x {y} - distanceTo k Q t z {w}| ≤
      distanceTo k Q t z {x} + distanceTo k Q t w {y} := by
  have h₁ := distanceTo_triangle hk hd hm t x z y
  have h₂ := distanceTo_triangle hk hd hm t z w y
  have h₃ := distanceTo_triangle hk hd hm t z x w
  have h₄ := distanceTo_triangle hk hd hm t x y w
  rw [distanceTo_symm k Q t x z] at h₁
  rw [distanceTo_symm k Q t y w] at h₄
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem continuous_distanceTo (hk : 0 < k) (hd : Q.natDegree = k + 1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t : ℂ) :
    Continuous (fun p : ℂ × ℂ => distanceTo k Q t p.1 {p.2}) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h₁ := (distanceTo_tendsto_iff hk hd hm t p.1).mpr
    (continuous_fst.continuousAt (x := p)).tendsto
  have h₂ := (distanceTo_tendsto_iff hk hd hm t p.2).mpr
    (continuous_snd.continuousAt (x := p)).tendsto
  have hh := h₁.add h₂
  rw [add_zero] at hh
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) hh
  rw [Real.dist_eq]
  exact distanceTo_change hk hd hm t p.1 p.2 q.1 q.2

end HeunSpectralTrees.Geometry
