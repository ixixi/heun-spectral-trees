module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Regular singular growth without a nonresonance assumption

On a ray w exp(s) the scaled jet satisfies a uniform differential
inequality in s. An integral power bound suffices for meromorphicity.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Filter Bornology Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem ray_estimate {v : ℂ → E} {w : ℂ} {L s : ℝ}
    (h : ∀ z : ℂ, ‖w‖ ≤ ‖z‖ →
      DifferentiableAt ℂ v z ∧ ‖z‖ * ‖deriv v z‖ ≤ L * ‖v z‖) (hs : 0 ≤ s) :
    ‖v (w * Real.exp s)‖ ≤ ‖v w‖ * Real.exp (L * s) := by
  let z : ℝ → ℂ := fun u => w * Real.exp u
  have hz (u : ℝ) : HasDerivAt z (z u) u :=
    ((Real.hasDerivAt_exp u).ofReal_comp).const_mul w
  have hm (u : ℝ) (hu : 0 ≤ u) : ‖w‖ ≤ ‖z u‖ := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp hu)
  let f := v ∘ z
  let d := fun u => z u • deriv v (z u)
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt f (d u) u :=
    (h _ (hm u hu)).1.hasDerivAt.scomp u (hz u)
  have hb (u : ℝ) (hu : u ∈ Ico 0 s) : ‖d u‖ ≤ L * ‖f u‖ + 0 := by
    dsimp [d, f]
    rw [norm_smul, add_zero]
    exact (h _ (hm u hu.1)).2
  have he := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := f) (f' := d) (a := 0) (b := s)
    (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (hd u hu.1).hasDerivWithinAt) le_rfl hb s ⟨hs, le_rfl⟩
  simpa [f, z, gronwallBound_ε0] using he

/-- A uniform estimate on every ray, in terms of a common power of the norm. -/
theorem power_bound_of_scaled_derivative {v : ℂ → E} {L : ℝ}
    (h : ∀ᶠ z in cobounded ℂ,
      DifferentiableAt ℂ v z ∧ ‖z‖ * ‖deriv v z‖ ≤ L * ‖v z‖) :
    ∃ (n : ℕ) (C : ℝ), ∀ᶠ z in cobounded ℂ, ‖v z‖ ≤ C * ‖z‖ ^ n := by
  obtain ⟨r, _, hr⟩ := hasBasis_cobounded_norm.eventually_iff.mp h
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left _ _
  have hp : 0 < R := zero_lt_one.trans_le hR
  have hc : ContinuousOn v (sphere 0 R) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact (hr (show z ∈ {x : ℂ | r ≤ ‖x‖} from (le_max_right 1 r).trans_eq hz.symm)).1.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hc
  obtain ⟨n, hn⟩ := exists_nat_gt L
  refine ⟨n, C, ?_⟩
  filter_upwards [eventually_cobounded_le_norm R] with z hz
  let s := Real.log (‖z‖ / R)
  have hd : 1 ≤ ‖z‖ / R := (one_le_div hp).mpr hz
  have hs : 0 ≤ s := Real.log_nonneg hd
  have he : Real.exp s = ‖z‖ / R := Real.exp_log (zero_lt_one.trans_le hd)
  let w : ℂ := z / Real.exp s
  have hw : ‖w‖ = R := by
    have hnz := (hp.trans_le hz).ne'
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), he]
    field_simp
  have hw' : ‖v w‖ ≤ C := hC w (mem_sphere_zero_iff_norm.mpr hw)
  have hl : ∀ y : ℂ, ‖w‖ ≤ ‖y‖ →
      DifferentiableAt ℂ v y ∧ ‖y‖ * ‖deriv v y‖ ≤ L * ‖v y‖ :=
    fun y hy => hr (show y ∈ {x : ℂ | r ≤ ‖x‖} from (le_max_right 1 r).trans (hw.ge.trans hy))
  have hwz : w * Real.exp s = z :=
    div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne')
  rw [← hwz]
  calc
    _ ≤ ‖v w‖ * Real.exp (L * s) := ray_estimate hl hs
    _ ≤ C * Real.exp ((n : ℝ) * s) := mul_le_mul hw'
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn.le hs))
      (Real.exp_pos _).le ((norm_nonneg _).trans hw')
    _ ≤ _ := by
      rw [Real.exp_nat_mul, hwz, he]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hd) (div_le_self (norm_nonneg _) hR) n)
        ((norm_nonneg _).trans hw')

/-- A polynomial norm bound removes the singularity after multiplication
by a power of the reciprocal coordinate. -/
theorem meromorphic_inversion_of_power_bound {g : ℂ → ℂ} {n : ℕ} {C : ℝ}
    (h : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ g z ∧ ‖g z‖ ≤ C * ‖z‖ ^ n) :
    MeromorphicAt (fun x : ℂ => g x⁻¹) 0 := by
  let f : ℂ → ℂ := fun x => x ^ n * g x⁻¹
  have he : ∀ᶠ x in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f x ∧ ‖f x‖ ≤ C := by
    filter_upwards [eventually_mem_nhdsWithin, tendsto_inv₀_nhdsNE_zero.eventually h]
      with x hx hx'
    change x ≠ 0 at hx
    refine ⟨(differentiableAt_id.pow n).mul (hx'.1.comp x (differentiableAt_inv hx)), ?_⟩
    calc
      ‖f x‖ = ‖x‖ ^ n * ‖g x⁻¹‖ := by dsimp [f]; rw [norm_mul, norm_pow]
      _ ≤ ‖x‖ ^ n * (C * ‖x⁻¹‖ ^ n) := mul_le_mul_of_nonneg_left hx'.2 (by positivity)
      _ = C := by rw [norm_inv, inv_pow]; field_simp
  obtain ⟨s, hs, he'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  have hd : DifferentiableOn ℂ f (s \ {0}) :=
    fun _ hx => (he' hx).1.differentiableWithinAt
  have hb : BddAbove (norm ∘ f '' (s \ {0})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (he' hx).2
  have ha := (Complex.differentiableOn_update_limUnder_of_bddAbove hs hd hb).analyticAt hs
  have hx : AnalyticAt ℂ (fun x : ℂ => x ^ n) 0 := analyticAt_id.pow n
  refine (ha.meromorphicAt.div hx.meromorphicAt).congr ?_
  filter_upwards [eventually_mem_nhdsWithin] with x h0
  change x ≠ 0 at h0
  rw [Pi.div_apply, Function.update_of_ne h0]
  dsimp [f]
  field_simp

end HeunSpectralTrees.Periods

