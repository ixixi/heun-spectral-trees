module
public import HeunSpectralTrees.LowContact.ChordRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Extracting the beta density on the chord -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Set Real MeasureTheory Filter

theorem cpow_pos_mul {t : ℝ} {z : ℂ} (ht : 0 < t) (hz : z ≠ 0) (a : ℂ) :
    ((t:ℂ)*z)^a = ((t:ℂ)^a)*(z^a) := by
  have h : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero h hz),Complex.log_ofReal_mul ht hz,
    Complex.ofReal_log ht.le,add_mul,Complex.exp_add,Complex.cpow_def_of_ne_zero h,
    Complex.cpow_def_of_ne_zero hz]

theorem norm_fourth (z : ℂ) :
    ‖z ^ ((4:ℂ)⁻¹)‖ = ‖z‖ ^ (4:ℝ)⁻¹ := by
  simpa only [Complex.ofReal_inv,Complex.ofReal_ofNat] using
    Complex.norm_cpow_real z ((4:ℝ)⁻¹)

theorem norm_neg_fourth (z : ℂ) :
    ‖z ^ (-((4:ℂ)⁻¹))‖ = ‖z‖ ^ (-((4:ℝ)⁻¹)) := by
  simpa only [Complex.ofReal_inv,Complex.ofReal_ofNat,Complex.ofReal_neg] using
    Complex.norm_cpow_real z (-((4:ℝ)⁻¹))

namespace Sector
variable (s : Sector)

def smoothPart (t : ℝ) : ℂ :=
  let p := s.point t
  (s.B-s.A) * (p^((4:ℂ)⁻¹)) * (((s.A-s.B)/s.A)^(-((4:ℂ)⁻¹))) *
    (((s.B-s.A)/s.B)^(-((4:ℂ)⁻¹))) * ((1-p/s.X)^(-((4:ℂ)⁻¹))) *
    ((1-p/s.Y)^(-((4:ℂ)⁻¹))) * ((1-p/s.Z)^(-((4:ℂ)⁻¹)))

theorem extract {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    s.chordForm (s.point t) =
      beta (-((4:ℝ)⁻¹)) (-((4:ℝ)⁻¹)) t * s.smoothPart t := by
  have ha := s.ha.1
  have hb := s.hb.1
  have h₁ : 1-s.point t/s.A = t*((s.A-s.B)/s.A) := by unfold point;field_simp;ring
  have h₂ : 1-s.point t/s.B = (↑(1-t):ℂ)*((s.B-s.A)/s.B) := by
    unfold point
    push_cast
    field_simp
    ring
  have hv : s.A-s.B ≠ 0 := by rw [← neg_sub];exact neg_ne_zero.mpr s.hc.1
  rw [chordForm,h₁,h₂,cpow_pos_mul ht.1 (div_ne_zero hv ha),
    cpow_pos_mul (sub_pos.mpr ht.2) (div_ne_zero s.hc.1 hb)]
  simp only [smoothPart,beta,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_ofNat]
  ring

theorem smooth_cont (hx : 0 < s.x) :
    ContinuousOn s.smoothPart (Ioo 0 1) := by
  intro t ht
  have hp : s.point t ∈ Complex.slitPlane := .inl (s.point_re ht.1.le)
  have he : ContinuousAt s.point t := by unfold point;fun_prop
  have hc {P : ℂ} (hv : 1-s.point t/P ∈ Complex.slitPlane) :
      ContinuousAt (fun r => (1-s.point r/P)^(-((4:ℂ)⁻¹))) t :=
    (continuousAt_cpow_const hv).comp (f := fun r => 1-s.point r/P) (by fun_prop)
  obtain ⟨h₁,h₂,h₃⟩ := s.point_slit ht hx
  have hm : ContinuousAt (fun r => (s.point r)^((4:ℂ)⁻¹)) t :=
    (continuousAt_cpow_const hp).comp (f := s.point) he
  apply ContinuousAt.continuousWithinAt
  exact ((((((continuousAt_const.mul hm).mul continuousAt_const).mul continuousAt_const).mul
    (hc h₁)).mul (hc h₂)).mul (hc h₃))

theorem norm_smooth_cont (hx : 0 < s.x) (hb : s.B ≠ s.X) (hb' : s.B ≠ s.Y) :
    ContinuousOn (fun t => ‖s.smoothPart t‖) (Icc 0 1) := by
  simp only [smoothPart,norm_mul,norm_fourth,norm_neg_fourth]
  have h : Continuous s.point := by unfold point;fun_prop
  have hc {P : ℂ} (hv : ∀ t ∈ Icc (0:ℝ) 1, 1-s.point t/P ≠ 0) :
      ContinuousOn (fun t => ‖1-s.point t/P‖ ^ (-((4:ℝ)⁻¹))) (Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun t ht => .inl (norm_ne_zero_iff.mpr (hv t ht))
  have hm : ContinuousOn (fun t => ‖s.point t‖ ^ (4:ℝ)⁻¹) (Icc 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ _ => .inr (by norm_num)
  have hu := fun t (ht : t ∈ Icc (0:ℝ) 1) => s.point_avoids ht hx hb hb'
  exact ((((((continuousOn_const.mul hm).mul continuousOn_const).mul continuousOn_const).mul
    (hc (P := s.X) fun t ht => (hu t ht).1)).mul
    (hc (P := s.Y) fun t ht => (hu t ht).2.1)).mul
    (hc (P := s.Z) fun t ht => (hu t ht).2.2))

end Sector
end HeunSpectralTrees.LowContact
