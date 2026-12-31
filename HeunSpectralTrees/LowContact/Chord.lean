module
public import HeunSpectralTrees.LowContact.Strict
public import HeunSpectralTrees.LowContact.Forms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The integrand on the chord and its prescribed lift -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector
open Real
variable (s : Sector)

theorem factors {t : ℝ} (ht : 0 < t) (ht' : t < 1) {p : ℂ} (hp : p=s.A+t*(s.B-s.A)) :
    Phase (1-p/s.A) (1-s.γ) ∧ Phase (1-p/s.B) (s.d-s.γ) := by
  have ha := s.ha.1
  have hb := s.hb.1
  constructor
  · have hf := phase_mul (phase_turn 1) ((s.hc.scale ht).div s.ha)
    rw [turn_one,show 1+(-s.γ-0) = 1-s.γ by ring] at hf
    rw [show 1-p/s.A = -1*(t*(s.B-s.A)/s.A) by rw [hp];field_simp;ring]
    exact hf
  · have hf := (s.hc.scale (sub_pos.mpr ht')).div s.hb
    rw [show -s.γ- -s.d = s.d-s.γ by ring] at hf
    rw [show 1-p/s.B = (↑(1-t):ℂ)*(s.B-s.A)/s.B by rw [hp];push_cast;field_simp;ring]
    exact hf

def chordForm (p : ℂ) :=
  (s.B-s.A) * (p^((4:ℂ)⁻¹)) * ((1-p/s.A)^(-((4:ℂ)⁻¹))) *
  ((1-p/s.B)^(-((4:ℂ)⁻¹))) * ((1-p/s.X)^(-((4:ℂ)⁻¹))) *
  ((1-p/s.Y)^(-((4:ℂ)⁻¹))) * ((1-p/s.Z)^(-((4:ℂ)⁻¹)))

theorem chord_form_angle {t : ℝ} (ht : 0 < t) (ht' : t < 1) {p : ℂ} (hp : p=s.A+t*(s.B-s.A))
    (hx : 1-p/s.X ≠ 0) (hy : 1-p/s.Y ≠ 0) (hz : 1-p/s.Z ≠ 0) :
    ∃ ψ, Phase p (-ψ) ∧ 0 ≤ ψ ∧ ψ ≤ s.d ∧
      Phase (s.chordForm p) (s.chord p ψ/4) ∧ s.onChord (s.chord p ψ) := by
  obtain ⟨hA,hB⟩ := s.factors ht ht' hp
  obtain ⟨ψ,hl,hr,hw⟩ := chord_point s.ha s.hb s.hd (by linarith [s.d_le]) ht.le ht'.le
  rw [← hp] at hw
  have ha := hA.arg_eq (by linarith [s.hg']) (by linarith [s.hg])
  have hb := hB.arg_eq (by linarith [s.hg',s.hd]) (by linarith [s.angle_le])
  have h₁ : δ s.A p = -(1-s.γ) := by
    rw [δ,delta,ha,neg_div,mul_div_cancel_left₀ _ pi_pos.ne']
  have h₂ : δ s.B p = -(s.d-s.γ) := by
    rw [δ,delta,hb,neg_div,mul_div_cancel_left₀ _ pi_pos.ne']
  have h₃ := liftPow_phase p (-ψ) ((4:ℝ)⁻¹)
  rw [liftPow_cpow hw.1 (hw.arg_eq (by linarith [s.d_le]) (by linarith))] at h₃
  have he := phase_mul (phase_mul (phase_mul (phase_mul (phase_mul (phase_mul s.hc h₃)
    (factor_phase hA.1 4)) (factor_phase hB.1 4)) (factor_phase hx 4))
    (factor_phase hy 4)) (factor_phase hz 4)
  simp only [Complex.ofReal_inv, Complex.ofReal_ofNat] at he
  rw [h₁,h₂] at he
  refine ⟨ψ,hw,hl,hr,?_,p,ψ,hw,hl,hr,?_,chord_remainder s.hc ht'.le hp,rfl⟩
  · rw [show s.chord p ψ/4 = -s.γ+(-ψ)*(4:ℝ)⁻¹+
      (-(1-s.γ))/4+(-(s.d-s.γ))/4+δ s.X p/4+δ s.Y p/4+δ s.Z p/4 by unfold chord;ring]
    exact he
  · rw [hp]
    exact norm_chord s.ha s.hc s.hg s.hg' ht.le

theorem chord_form {t : ℝ} (ht : 0 < t) (ht' : t < 1) {p : ℂ} (hp : p=s.A+t*(s.B-s.A))
    (hx : 1-p/s.X ≠ 0) (hy : 1-p/s.Y ≠ 0) (hz : 1-p/s.Z ≠ 0) :
    ∃ r, Phase (s.chordForm p) (r/4) ∧ s.onChord r := by
  obtain ⟨ψ,_,_,_,h₁,h₂⟩ := s.chord_form_angle ht ht' hp hx hy hz
  exact ⟨_,h₁,h₂⟩

end HeunSpectralTrees.LowContact.Sector
