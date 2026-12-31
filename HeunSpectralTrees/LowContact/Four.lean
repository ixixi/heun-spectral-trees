module
public import HeunSpectralTrees.LowContact.Radial
public import HeunSpectralTrees.LowContact.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # One target and four off-axis factors -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set MeasureTheory Filter

def Separate (Q P : ℂ) := (Q/P).arg ≠ 0

theorem Phase.separate {P Q : ℂ} {a b : ℝ} (hq : Phase Q a) (hp : Phase P b)
    (hl : -2 < a-b) (hu : a-b < 2) (hne : a ≠ b) : Separate Q P := by
  have h := hq.div hp
  unfold Separate
  intro he
  by_cases h₁ : -1 < a-b
  · by_cases h₂ : a-b ≤ 1
    · have hv := h.arg_eq h₁ h₂
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp (hv.symm.trans he)).resolve_left pi_pos.ne'))
    · have hv := h.minus_two.arg_eq (by linarith) (by linarith)
      have hm := (mul_eq_zero.mp (hv.symm.trans he)).resolve_left pi_pos.ne'
      linarith
  · have hv := h.plus_two.arg_eq (by linarith) (by linarith)
    have hm := (mul_eq_zero.mp (hv.symm.trans he)).resolve_left pi_pos.ne'
    linarith

theorem Separate.factor {Q P : ℂ} (h : Separate Q P) {t : ℝ} (ht : 0 < t) :
    1-(t:ℂ)*Q/P ≠ 0 := by
  intro he
  apply h
  rw [mul_div_assoc] at he
  rw [← Complex.arg_real_mul _ ht,← sub_eq_zero.mp he]
  simp

def fourValue (P R S T q : ℂ) := δ P q+δ R q+δ S q+δ T q

def fourDensity (Q : ℂ) (θ : ℝ) (P R S T : ℂ) (t : ℝ) :=
  Q * liftPow (t*Q) θ (4:ℝ)⁻¹ * ((1-(t:ℂ))^(-((4:ℂ)⁻¹))) *
    ((1-t*Q/P)^(-((4:ℂ)⁻¹))) * ((1-t*Q/R)^(-((4:ℂ)⁻¹))) *
    ((1-t*Q/S)^(-((4:ℂ)⁻¹))) * ((1-t*Q/T)^(-((4:ℂ)⁻¹)))

variable {Q P R S T : ℂ} {θ : ℝ}

theorem four_phase (hq : Phase Q θ) (hp : Separate Q P) (hr : Separate Q R)
    (hs : Separate Q S) (hv : Separate Q T) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Phase (fourDensity Q θ P R S T t) ((5*θ+fourValue P R S T (t*Q))/4) := by
  have hn : 1-(t:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.2.ne')
  have hm : (1-(t:ℂ)).arg = π*0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.arg_ofReal_of_nonneg
      (sub_nonneg.mpr ht.2.le),mul_zero]
  have ha := liftPow_phase (1-(t:ℂ)) 0 (-((4:ℝ)⁻¹))
  rw [liftPow_cpow hn hm,Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_ofNat] at ha
  have he := phase_mul (phase_mul (phase_mul (phase_mul (phase_mul
    (phase_mul hq (liftPow_phase (t*Q) θ (4:ℝ)⁻¹)) ha)
      (factor_phase (hp.factor ht.1) 4)) (factor_phase (hr.factor ht.1) 4))
      (factor_phase (hs.factor ht.1) 4)) (factor_phase (hv.factor ht.1) 4)
  simp only [Complex.ofReal_ofNat] at he
  rw [show (5*θ+fourValue P R S T (t*Q))/4 =
    θ+θ*(4:ℝ)⁻¹+0*(-((4:ℝ)⁻¹))+δ P (t*Q)/4+δ R (t*Q)/4+δ S (t*Q)/4+δ T (t*Q)/4 by
      unfold fourValue;ring]
  exact he

def fourMean (Q : ℂ) (θ : ℝ) (P R S T : ℂ) :=
  liftError 4 θ (∫ t, fourDensity Q θ P R S T t ∂pieceMeasure)

theorem separate_ne {Q P : ℂ} (h : Separate Q P) : P ≠ 0 := by
  intro he
  exact h (by simp [he])

theorem four_mean (hq : Phase Q θ) (hp : Separate Q P) (hr : Separate Q R)
    (hs : Separate Q S) (hv : Separate Q T)
    (hf : Integrable (fourDensity Q θ P R S T) pieceMeasure)
    {s : ℝ → Prop} (h : ∀ q, Phase q θ → ‖q‖ ≤ ‖Q‖ → s (fourValue P R S T q)) :
    Bounds s (fourMean Q θ P R S T) := by
  obtain ⟨b₁,h₁⟩ := radial_band (separate_ne hp) hq.1
  obtain ⟨b₂,_⟩ := radial_band (separate_ne hr) hq.1
  obtain ⟨b₃,_⟩ := radial_band (separate_ne hs) hq.1
  obtain ⟨b₄,_⟩ := radial_band (separate_ne hv) hq.1
  let l := b₁.l+b₂.l+b₃.l+b₄.l
  let u := b₁.u+b₂.u+b₃.u+b₄.u
  have hl : l ≤ 0 := by unfold l;linarith [b₁.hl,b₂.hl,b₃.hl,b₄.hl]
  have hu : 0 ≤ u := by unfold u;linarith [b₁.hu,b₂.hu,b₃.hu,b₄.hu]
  have hw : u-l < 4 := by unfold u l;linarith [h₁ hp,b₂.width,b₃.width,b₄.width]
  have hb : ∀ᵐ (t : ℝ) ∂pieceMeasure, (5*θ+l)/4 ≤ (5*θ+fourValue P R S T (t*Q))/4 ∧
      (5*θ+fourValue P R S T (t*Q))/4 ≤ (5*θ+u)/4 := by
    filter_upwards [on_piece] with t ht
    unfold fourValue l u
    constructor <;> linarith [b₁.holds t ht.1,b₂.holds t ht.1,b₃.holds t ht.1,b₄.holds t ht.1]
  obtain ⟨a,pa,ba⟩ := phase_of_integral hf (on_piece.mono fun _ ht => four_phase hq hp hr hs hv ht)
    (l := (5*θ+l)/4) (u := (5*θ+u)/4) (by linarith) hb
  have h₁ := ba.lower (hb.mono fun _ e => e.1)
  have h₂ := ba.upper (hb.mono fun _ e => e.2)
  have he := liftError_eq (W := ∫ t, fourDensity Q θ P R S T t ∂pieceMeasure) (k := 4) (θ := θ) (e := 4*a-5*θ) (by norm_num)
    (by convert pa using 1;ring) (by linarith) (by linarith)
  have ht : ∀ᵐ (t : ℝ) ∂pieceMeasure, s (fourValue P R S T (t*Q)) := by
    filter_upwards [on_piece] with t ht
    exact h _ (hq.scale ht.1) (by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
                                  exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le)
  rw [fourMean,he.1]
  constructor
  · intro c hc
    have hm := ba.lower (b := (5*θ+c)/4) (ht.mono fun _ e => by linarith [hc _ e])
    linarith
  · intro c hc
    have hm := ba.upper (b := (5*θ+c)/4) (ht.mono fun _ e => by linarith [hc _ e])
    linarith

end HeunSpectralTrees.LowContact
