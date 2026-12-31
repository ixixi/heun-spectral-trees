module
public import HeunSpectralTrees.LowContact.Convergence
public import HeunSpectralTrees.LowContact.ChordMean
import Mathlib.Tactic.Linarith

/-! # The open chord meets no other tip -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector
open Set

variable (s : Sector)

def point (t : ℝ) := s.A+t*(s.B-s.A)

theorem point_end : s.point 1=s.B := by simp [point]

theorem point_re {t : ℝ} (h : 0 ≤ t) : 0 < (s.point t).re := by
  rw [point,Complex.add_re,s.ha.re_eq,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr s.ha.1)
    (mul_nonneg h (s.hc.re_nonneg s.hg s.hg'))

theorem point_off {t : ℝ} (h : t ∈ Ico (0:ℝ) 1) (hx : 0 < s.x) :
    Separate (s.point t) s.X ∧ Separate (s.point t) s.Y ∧ Separate (s.point t) s.Z := by
  obtain ⟨ψ,h₁,h₂,hp⟩ := chord_point s.ha s.hb s.hd (by linarith [s.d_le]) h.1 h.2.le
  have h₃ := s.inner_angle hp rfl h.2 h₁ h₂ hx
  have hy := s.hxy
  have hz := s.y_le
  have hu := s.hu
  have hu' := s.pos_u
  have hd := s.d_le
  exact ⟨hp.separate s.hx (by linarith) (by linarith) (by linarith),
    hp.separate s.hy (by linarith) (by linarith) (by linarith),
    hp.separate s.hz (by linarith) (by linarith) (by linarith)⟩

theorem point_slit {t : ℝ} (h : t ∈ Ioo (0:ℝ) 1) (hx : 0 < s.x) :
    1-s.point t/s.X ∈ Complex.slitPlane ∧ 1-s.point t/s.Y ∈ Complex.slitPlane ∧
    1-s.point t/s.Z ∈ Complex.slitPlane := by
  obtain ⟨h₁,h₂,h₃⟩ := s.point_off (Ioo_subset_Ico_self h) hx
  have aux {P : ℂ} (hv : Separate (s.point t) P) : 1-s.point t/P ∈ Complex.slitPlane := by
    simpa using hv.slit (show (0:ℝ) ≤ 1 by norm_num)
  exact ⟨aux h₁,aux h₂,aux h₃⟩

theorem point_avoids {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) (hx : 0 < s.x)
    (hb : s.B ≠ s.X) (hb' : s.B ≠ s.Y) :
    1-s.point t/s.X ≠ 0 ∧ 1-s.point t/s.Y ≠ 0 ∧ 1-s.point t/s.Z ≠ 0 := by
  rcases h.2.eq_or_lt with he|he
  · have hz : s.B ≠ s.Z := by
      intro e
      have ht := s.hb.separate s.hz (by linarith [s.d_le,s.hu]) (by linarith [s.pos_u,s.hd])
        (by linarith [s.pos_u,s.hd])
      exact ht (by rw [e,div_self s.hz.1];simp)
    rw [he,s.point_end]
    exact ⟨sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq s.hx.1).mp hb)),
      sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq s.hy.1).mp hb')),
      sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq s.hz.1).mp hz))⟩
  · obtain ⟨h₁,h₂,h₃⟩ := s.point_off ⟨h.1,he⟩ hx
    have aux {P : ℂ} (hv : Separate (s.point t) P) : 1-s.point t/P ≠ 0 := by
      simpa using hv.factor (show (0:ℝ) < 1 by norm_num)
    exact ⟨aux h₁,aux h₂,aux h₃⟩

end HeunSpectralTrees.LowContact.Sector
