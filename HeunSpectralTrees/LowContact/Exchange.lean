module
public import HeunSpectralTrees.LowContact.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Bounds in the sector of a single exchange -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

structure Sector where
  A : ℂ
  B : ℂ
  X : ℂ
  Y : ℂ
  Z : ℂ
  x : ℝ
  y : ℝ
  d : ℝ
  u : ℝ
  γ : ℝ
  ha : Phase A 0
  hb : Phase B (-d)
  hx : Phase X (-x)
  hy : Phase Y (-y)
  hz : Phase Z u
  hc : Phase (B-A) (-γ)
  hd : 0 ≤ d
  hdx : d ≤ x
  hxy : x ≤ y
  hsum : x+y+d ≤ 1
  hu : u < 1
  gap : 1 < u+y
  hg : 0 ≤ γ
  hg' : γ ≤ 1/2

theorem Phase.delta_upper {z : ℂ} {a : ℝ} (h : Phase z a)
    (ha : 0 ≤ a) (ha' : a < 1) : delta z ≤ 1-a := by
  rcases ha.eq_or_lt with e|h'
  · subst a
    rw [sub_zero,delta,div_le_iff₀ pi_pos,one_mul]
    linarith [Complex.neg_pi_lt_arg (1-z)]
  · exact (h.delta_pos h' ha').2.le

theorem Phase.delta_back {z : ℂ} {a : ℝ} (h : Phase z a)
    (ha : 0 < a) (ha' : a ≤ 1) : 0 ≤ delta z ∧ delta z ≤ 1-a := by
  rcases ha'.eq_or_lt with e|h'
  · subst a
    have hz := h.2
    rw [turn_one] at hz
    have hi : z.im = 0 := by rw [hz]; simp
    have hr : z.re ≤ 0 := by rw [hz]; simp
    rw [delta_opp hi hr]; simp
  · exact ⟨(h.delta_pos ha h').1.le,(h.delta_pos ha h').2.le⟩

theorem Phase.delta_Z {z : ℂ} {a : ℝ} (h : Phase z (-a))
    (ha : 0 < a) (ha' : a < 2) : delta z ≤ max 0 (a-1) := by
  rcases lt_trichotomy a 1 with he|he|he
  · exact (h.delta_neg (by linarith) (by linarith)).2.le.trans (le_max_left _ _)
  · subst a
    have hm := h.plus_two
    rw [show (-1:ℝ)+2=1 by norm_num] at hm
    exact (hm.delta_back (by norm_num) le_rfl).2.trans (by norm_num)
  · have hm := (h.plus_two.delta_pos (by linarith) (by linarith)).2
    linarith [le_max_right 0 (a-1)]

namespace Sector

variable (s : Sector)

theorem d_le : s.d ≤ 1/3 := by linarith [s.hsum,s.hdx,s.hxy]
theorem x_le : s.x ≤ 1/2 := by linarith [s.hsum,s.hd,s.hxy]
theorem y_le : s.y ≤ 1 := by linarith [s.hsum,s.hdx,s.hd]
theorem pos_u : 0 < s.u := by linarith [s.y_le,s.gap]
theorem angle_le : s.d ≤ s.γ :=
  chord_angle s.ha s.hb s.hc s.hd (by linarith [s.d_le]) s.hg s.hg'

def chord (p : ℂ) (ψ : ℝ) :=
  -1-2*s.γ-s.d-ψ+δ s.X p+δ s.Y p+δ s.Z p

def radialA (q : ℂ) := δ s.B q+δ s.X q+δ s.Y q+δ s.Z q
def radialZ (q : ℂ) := δ s.A q+δ s.B q+δ s.X q+δ s.Y q

theorem radial_nonneg {q : ℂ} (hq : Phase q 0) (hd : 0 < s.d) :
    0 ≤ δ s.B q ∧ 0 ≤ δ s.X q ∧ 0 ≤ δ s.Y q := by
  have hd' := s.d_le
  have hx := s.hdx
  have hy := s.hxy
  exact ⟨((hq.div s.hb).delta_back (by linarith) (by linarith)).1,
    ((hq.div s.hx).delta_back (by linarith) (by linarith [s.x_le])).1,
    ((hq.div s.hy).delta_back (by linarith) (by linarith [s.y_le])).1⟩

theorem radial_diff {p q : ℂ} (hp : Phase p s.u) (hq : Phase q 0)
    (hp' : ‖p‖ ≤ ‖s.Z‖) (hq' : ‖q‖ ≤ ‖s.A‖) (hd : 0 < s.d)
    (hu : s.u < 1/2) :
    s.radialZ p - s.radialA q ≤ 3-3*s.u-s.d-s.x := by
  obtain ⟨hb,hx,hy⟩ := s.radial_nonneg hq hd
  have hz := s.pos_u
  have h₁ := ((hp.div s.hb).delta_back (by linarith) (by linarith [s.d_le])).2
  have h₂ := ((hp.div s.hx).delta_back (by linarith [s.hdx]) (by linarith [s.x_le])).2
  have h₃ := ((hp.div s.hy).minus_two.delta_neg (by linarith [s.gap]) (by linarith [s.y_le])).2
  have he : Phase (s.Z/s.A) s.u := by simpa using s.hz.div s.ha
  have hc := reciprocal hz s.hu (he.arg_eq (by linarith) s.hu.le)
    (div_nonneg (norm_nonneg q) (norm_nonneg s.A))
    ((div_le_one (norm_pos_iff.mpr s.ha.1)).mpr hq')
    (div_nonneg (norm_nonneg p) (norm_nonneg s.Z))
    ((div_le_one (norm_pos_iff.mpr s.hz.1)).mpr hp')
  have scale : ∀ {z w : ℂ} {a : ℝ}, Phase z a → Phase w a →
      ((↑(‖z‖/‖w‖):ℂ)*w) = z := by
    intro z w a hz' hw
    conv => lhs; rhs; rw [hw.2]
    rw [Complex.ofReal_div,div_mul_eq_mul_div,←mul_assoc,mul_comm (‖z‖:ℂ),mul_assoc]
    have hn : (‖w‖:ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hw.1).ne'
    rw [mul_div_cancel_left₀ _ hn]
    exact hz'.2.symm
  rw [scale hp s.hz,scale hq s.ha] at hc
  have h₅ : δ s.A p - δ s.Z q ≤ 1-s.u := by
    linarith [le_abs_self (δ s.A p),neg_le_abs (δ s.Z q)]
  unfold radialZ radialA δ at *
  linarith

end Sector

end HeunSpectralTrees.LowContact
