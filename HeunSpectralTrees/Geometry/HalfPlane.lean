module

public import HeunSpectralTrees.Geometry.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Angular intervals cut out by open half-planes -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Set Filter
open scoped Topology ComplexConjugate Real

theorem unitDirection_mul (a b : ℂ) :
    unitDirection (a*b) = unitDirection a * unitDirection b := by
  simp only [unitDirection,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

theorem unitDirection_neg (a : ℂ) : unitDirection (-a) = -unitDirection a := by
  simp [unitDirection,neg_div]

theorem unitDirection_pow (a : ℂ) (n : ℕ) :
    unitDirection (a^n) = unitDirection a ^ n := by
  simp [unitDirection,div_pow]

theorem phase_pi : phase π = -1 := Complex.exp_pi_mul_I

theorem phase_neg_pi : phase (-π) = -1 := by
  simp [phase,Complex.exp_neg,Complex.exp_pi_mul_I]

theorem phase_ne (s : ℝ) : phase s ≠ 0 := Complex.exp_ne_zero _

theorem unit_separation {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : a ≠ b) :
    0 < (conj (a-b) * a).re ∧ (conj (a-b) * b).re < 0 := by
  have hs : 0 < ‖a-b‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hs
  have h : Complex.normSq a = Complex.normSq b := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,ha,hb]
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im] at h hs ⊢
  constructor <;> nlinarith

theorem halfPlane_turn {X : Type*} [TopologicalSpace X] {U : Set X} {f : X → ℂ} {A : X → ℝ}
    (hc : IsPreconnected U) (hf : ContinuousOn f U)
    (ha : ContinuousOn A U) (h : ∀ x ∈ U, unitDirection (f x) = phase (A x))
    {a : ℂ} (hp : ∀ x ∈ U, 0 < (a * f x).re) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    |A x - A y| < π := by
  have hb : ContinuousOn (fun z => (a * f z).arg) U :=
    Complex.continuousOn_arg.comp (continuousOn_const.mul hf)
      (fun z hz => Or.inl (hp z hz))
  have he : ∀ z ∈ U, phase ((a * f z).arg - A z) = unitDirection a := by
    intro z hz
    have hn : a * f z ≠ 0 := by
      intro he
      have hs := hp z hz
      rw [he,Complex.zero_re] at hs
      exact lt_irrefl _ hs
    rw [phase_sub,phase_arg hn,unitDirection_mul,h z hz,mul_div_cancel_right₀ _ (phase_ne _)]
  have hv := phase_const hc (hb.sub ha) he hx hy
  simp only [Pi.sub_apply] at hv
  have h₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hp x hx)))
  have h₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hp y hy)))
  exact abs_lt.mpr (by constructor <;> linarith)

theorem halfPlane_limit {L : Filter ℝ} [L.NeBot] {A B : ℝ → ℝ} {a b : ℝ}
    (ha : Tendsto A L (𝓝 a)) (hb : Tendsto B L (𝓝 b))
    (h : ∀ᶠ s in L, |A s - B s| < π) (hn : phase a ≠ -phase b) : |a-b| < π := by
  have he : |a-b| ≤ π := le_of_tendsto (ha.sub hb).abs (h.mono fun _ h => h.le)
  refine he.lt_of_ne ?_
  intro hh
  have hz : phase (a-b) = -1 := by
    rcases le_total 0 (a-b) with hp|hp
    · rw [abs_of_nonneg hp] at hh
      rw [hh,phase_pi]
    · rw [abs_of_nonpos hp] at hh
      rw [show a-b = -π by linarith,phase_neg_pi]
  rw [phase_sub,div_eq_iff (phase_ne _),neg_one_mul] at hz
  exact hn hz

end HeunSpectralTrees.Geometry
