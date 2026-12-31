module
public import HeunSpectralTrees.LowContact.Segment
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Literal powers and specified lifts of the radial differential -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

/-- Evaluate the complex power on the sheet with argument πb. -/
def liftPow (z : ℂ) (b t : ℝ) : ℂ :=
  Complex.exp (((Real.log ‖z‖ : ℝ):ℂ) * t + ((π*(b*t):ℝ):ℂ)*Complex.I)

theorem liftPow_phase (z : ℂ) (b t : ℝ) : Phase (liftPow z b t) (b*t) := by
  rw [liftPow,Complex.exp_add,← Complex.ofReal_mul,← Complex.ofReal_exp]
  exact phase_real_mul (exp_pos _)

theorem liftPow_cpow {z : ℂ} {b : ℝ} (hz : z ≠ 0) (hb : z.arg = π*b) (t : ℝ) :
    liftPow z b t = z ^ (t:ℂ) := by
  rw [Complex.cpow_def_of_ne_zero hz,liftPow,Complex.log,hb]
  congr 1
  push_cast
  ring

theorem factor_phase {P z : ℂ} (h : 1-z/P ≠ 0) (k : ℝ) :
    Phase ((1-z/P)^(-((k:ℂ)⁻¹))) (δ P z/k) := by
  have ha : (1-z/P).arg = π*(-δ P z) := by
    rw [δ,delta,neg_div,neg_neg,mul_div_cancel₀ _ pi_pos.ne']
  have he := liftPow_phase (1-z/P) (-δ P z) (-(k⁻¹))
  rwa [liftPow_cpow h ha,Complex.ofReal_neg,Complex.ofReal_inv,neg_mul_neg,← div_eq_mul_inv] at he

theorem factor_prod {ι : Type*} (s : Finset ι) (X : ι → ℂ) {z : ℂ} (k : ℝ)
    (h : ∀ i ∈ s, 1-z/X i ≠ 0) :
    Phase (∏ i ∈ s, (1-z/X i)^(-((k:ℂ)⁻¹))) ((∑ i ∈ s, δ (X i) z)/k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [turn_zero] using phase_turn 0
  | @insert i s hi ih =>
    have ht := phase_mul (factor_phase (h i (Finset.mem_insert_self _ _)) k)
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    rw [Finset.prod_insert hi, Finset.sum_insert hi,add_div]
    exact ht

/-- Unweighted radial coefficient of ω at a non-endpoint, with the initial
lift θ and positive radial speed. The terminal factor contributes zero phase
on the open radial segment. -/
def radialForm {ι : Type*} (s : Finset ι) (X : ι → ℂ) (z v : ℂ) (k θ : ℝ) : ℂ :=
  v * liftPow z θ (k⁻¹) * ∏ i ∈ s, (1-z/X i)^(-((k:ℂ)⁻¹))

theorem radial_phase {ι : Type*} (s : Finset ι) (X : ι → ℂ) {z v : ℂ} {k θ : ℝ}
    (hk : 0 < k) (hv : Phase v θ) (h : ∀ i ∈ s, 1-z/X i ≠ 0) :
    Phase (radialForm s X z v k θ) (((k+1)*θ+∑ i ∈ s, δ (X i) z)/k) := by
  have he := phase_mul (phase_mul hv (liftPow_phase z θ (k⁻¹))) (factor_prod s X k h)
  rw [show ((k+1)*θ+∑ i ∈ s, δ (X i) z)/k =
    θ+θ*k⁻¹+(∑ i ∈ s, δ (X i) z)/k by field_simp]
  exact he

theorem shifted_factor {z : ℂ} {k : ℝ} :
    liftPow z (-1) (-(k⁻¹)) = turn (2/k) * liftPow z 1 (-(k⁻¹)) := by
  rw [turn,liftPow,liftPow,← Complex.exp_add]
  congr 1
  push_cast
  ring

end HeunSpectralTrees.LowContact
