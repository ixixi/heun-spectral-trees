module
public import HeunSpectralTrees.LowContact.Joint
public import HeunSpectralTrees.LowContact.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Geometry of the chord from A to B -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

variable {A B p q Z : ℂ} {d γ ψ u t : ℝ}

theorem Phase.scale (h : Phase p d) (ht : 0 < t) : Phase (t*p) d := by
  have hs := phase_mul (phase_real_mul (a := 0) ht) h
  simpa [turn_zero] using hs

theorem Phase.re_eq (h : Phase A 0) : A.re = ‖A‖ := by
  simpa [turn_zero] using h.rotate_re 0

theorem Phase.im_eq (h : Phase A 0) : A.im = 0 := by
  simpa [turn_zero] using h.rotate_im 0

theorem Phase.re_nonneg (h : Phase p (-γ)) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/2) :
    0 ≤ p.re := by
  have hm := h.rotate_re 0
  simp only [neg_zero,turn_zero,mul_one,sub_zero] at hm
  rw [hm]
  exact mul_nonneg (norm_nonneg _) (cos_nonneg_of_neg_pi_div_two_le_of_le
    (by nlinarith [pi_pos]) (by nlinarith [pi_pos]))

theorem norm_chord (ha : Phase A 0) (hc : Phase (B-A) (-γ))
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/2) (ht : 0 ≤ t) :
    ‖A‖ ≤ ‖A+t*(B-A)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re,ha.re_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg ht (hc.re_nonneg hγ hγ'))

theorem chord_farther (ha : Phase A 0) (hc : Phase (B-A) (-γ))
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/2) : ‖A‖ < ‖B‖ := by
  have hr := hc.re_nonneg hγ hγ'
  have hp := mul_nonneg (norm_nonneg A) hr
  have hn := Complex.normSq_pos.mpr hc.1
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,ha.re_eq,ha.im_eq] at hn
  rw [Complex.sub_re,ha.re_eq] at hp
  have hm : ‖A‖^2 < ‖B‖^2 := by
    rw [← Complex.normSq_eq_norm_sq B,Complex.normSq_apply]
    nlinarith
  nlinarith [norm_nonneg A,norm_nonneg B]

theorem chord_angle (ha : Phase A 0) (hb : Phase B (-d)) (hc : Phase (B-A) (-γ))
    (hd : 0 ≤ d) (hd' : d < 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/2) : d ≤ γ := by
  obtain ⟨a,h,hl,hr⟩ := ha.add hc (neg_nonpos.mpr hγ) le_rfl le_rfl
    (neg_nonpos.mpr hγ) (by linarith)
  rw [add_sub_cancel] at h
  have he := h.arg_eq (by linarith) (by linarith)
  rw [hb.arg_eq (by linarith) (by linarith)] at he
  have he' := mul_left_cancel₀ pi_pos.ne' he
  linarith

theorem chord_point (ha : Phase A 0) (hb : Phase B (-d))
    (hd : 0 ≤ d) (hd' : d < 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ ψ, 0 ≤ ψ ∧ ψ ≤ d ∧ Phase (A+t*(B-A)) (-ψ) := by
  rcases ht.eq_or_lt with e|h
  · subst t
    exact ⟨0,le_rfl,hd,by simpa using ha⟩
  rcases ht'.eq_or_lt with e|h'
  · subst t
    exact ⟨d,hd,le_rfl,by simpa using hb⟩
  obtain ⟨a,hp,hl,hr⟩ := (ha.scale (sub_pos.mpr h')).add (hb.scale h)
    (neg_nonpos.mpr hd) le_rfl le_rfl (neg_nonpos.mpr hd) (by linarith)
  refine ⟨-a,by linarith,by linarith,?_⟩
  rw [neg_neg,show A+t*(B-A) = ((↑(1-t):ℂ)*A+t*B) by push_cast;ring]
  exact hp

theorem chord_remainder (hc : Phase (B-A) (-γ)) (ht : t ≤ 1)
    (hp : p = A+t*(B-A)) : Phase (B-p) (-γ) ∨ B=p := by
  rcases ht.eq_or_lt with e|h
  · right
    simp [hp,e]
  · left
    rw [hp,show B-(A+t*(B-A)) = (↑(1-t):ℂ)*(B-A) by push_cast;ring]
    exact hc.scale (sub_pos.mpr h)

theorem Z_compare (hz : Phase Z u) (hp : Phase p (-ψ)) (hq : Phase q 0)
    (hu : 1/2 ≤ u) (hu' : u < 1) (hψ : 0 ≤ ψ) (hψ' : ψ ≤ 1/3)
    (h : ‖q‖ ≤ ‖p‖) : δ Z p - δ Z q ≤ ψ := by
  have ha := (hp.div hz).2
  have hb := (hq.div hz).2
  rw [show -ψ-u= -(u+ψ) by ring] at ha
  rw [zero_sub] at hb
  rw [δ,δ,ha,hb]
  exact chord_Z hu hu' hψ hψ' (norm_nonneg _) (by
    rw [norm_div,norm_div]
    exact div_le_div_of_nonneg_right h (norm_nonneg _))

end HeunSpectralTrees.LowContact
