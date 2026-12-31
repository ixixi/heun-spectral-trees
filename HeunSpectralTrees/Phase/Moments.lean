module
public import HeunSpectralTrees.Phase.Response
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Certified evaluation by integration of successive powers of one minus the arc fraction. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real Complex intervalIntegral

def moment (a : ℝ) (n : ℕ) : ℂ := ∫ t in (0:ℝ)..1, (1-(t:ℂ))^n * kernel a t

theorem moment_unit (a : ℝ) (n : ℕ) : ‖moment a n‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun t : ℝ => (1-(t:ℂ))^n * kernel a t) (C := 1) (by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul,kernel_norm,mul_one,norm_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
        norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1.le))
  simpa [moment] using h

theorem moment_zero (a : ℝ) : moment a 0 = B₀ a + B₁ a := by
  have h := kernel_cont a
  unfold B₀ B₁ moment
  rw [← integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..)]
  apply integral_congr
  intro t _
  dsimp only
  ring

theorem moment_one (a : ℝ) : moment a 1 = B₀ a := by simp [moment,B₀]

theorem dkernel (a t : ℝ) : HasDerivAt (kernel a) (-I*((2*π*a:ℝ):ℂ)*kernel a t) t := by
  have h := (((hasDerivAt_id' t).ofReal_comp.const_mul (-I*((2*π*a:ℝ):ℂ))).cexp)
  unfold kernel
  simp only [Complex.ofReal_mul,mul_assoc] at h ⊢
  convert h using 1; push_cast; ring

theorem moment_step (a : ℝ) (n : ℕ) :
    ((n:ℂ)+1)*moment a n = 1 - I*((2*π*a:ℝ):ℂ)*moment a (n+1) := by
  let u (t : ℝ) := (1-(t:ℂ))^(n+1)
  let f (t : ℝ) := ((n:ℂ)+1) * ((1-(t:ℂ))^n * kernel a t)
  let g (t : ℝ) := I*((2*π*a:ℝ):ℂ) * ((1-(t:ℂ))^(n+1) * kernel a t)
  have hp : ∀ t : ℝ, HasDerivAt u (-((n:ℂ)+1)*(1-(t:ℂ))^n) t := by
    intro t
    convert (((hasDerivAt_id' t).ofReal_comp.const_sub (1:ℂ)).pow (n+1)) using 1
    simp
    ring
  have hd : ∀ t, HasDerivAt (fun t => -(u t*kernel a t)) (f t+g t) t := by
    intro t
    convert ((hp t).mul (dkernel a t)).neg using 1
    unfold f g u
    ring
  have hc := kernel_cont a
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have he := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hd t) ((hf.add hg).intervalIntegrable ..)
  rw [integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)] at he
  unfold f g at he
  rw [integral_const_mul,integral_const_mul] at he
  rw [eq_sub_iff_add_eq]
  refine he.trans ?_
  simp [u,kernel]

def trunc (v : ℝ) (n : ℕ) : ℕ → ℂ
  | 0 => 0
  | m+1 => (1 - I*v*trunc v (n+1) m)/((n:ℂ)+1)

def errorBound (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | m+1 => (7*errorBound (n+1) m+1/10^13)/((n:ℝ)+1)

theorem trunc_error {a v : ℝ} (hv : |v| ≤ 7) (he : |2*π*a-v| ≤ 1/10^13)
    (n m : ℕ) : ‖moment a n - trunc v n m‖ ≤ errorBound n m := by
  induction m generalizing n with
  | zero => simpa [trunc,errorBound] using moment_unit a n
  | succ m ih =>
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hn' : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast hn.ne'
    rw [trunc,errorBound,le_div_iff₀ hn,← abs_of_pos hn,← Real.norm_eq_abs,
      ← Complex.norm_real,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,
      ← norm_mul,mul_comm _ ((n:ℂ)+1),mul_sub,moment_step,mul_div_cancel₀ _ hn']
    rw [show (1-I*((2*π*a:ℝ):ℂ)*moment a (n+1))-(1-I*v*trunc v (n+1) m) =
        -I*v*(moment a (n+1)-trunc v (n+1) m) +
          -I*((2*π*a-v:ℝ):ℂ)*moment a (n+1) by push_cast; ring]
    refine (norm_add_le ..).trans ?_
    simp only [norm_mul,norm_neg,norm_I,one_mul,norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hv (ih _) (norm_nonneg _) (by norm_num))
      ((mul_le_of_le_one_right (abs_nonneg _) (moment_unit _ _)).trans he)

end HeunSpectralTrees.Phase
