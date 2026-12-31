module
public import HeunSpectralTrees.LowContact.Edge
import Mathlib.Tactic.Linarith

/-! # The open angular sector is free of tips and branch cuts -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector
open Set Real Filter
open scoped Topology Classical

variable (s : Sector)

def cone := {z : ℂ | z.im ≤ 0 ∧ 0 ≤ (z/s.B).im}
def middle := s.A+s.B
def tips : Finset ℂ := {s.A,s.B,s.X,s.Y,s.Z}

theorem convex_cone : Convex ℝ s.cone := by
  intro x hx y hy a b ha hb _
  rw [Complex.real_smul,Complex.real_smul]
  simp only [cone,mem_ofPred]
  simp only [add_div,mul_div_assoc,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,add_zero]
  exact ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.1)
    (mul_nonpos_of_nonneg_of_nonpos hb hy.1),
    add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩

theorem origin : 0 ∈ s.cone := by simp [cone]

theorem im_A (hd : 0 < s.d) : 0 < (s.A/s.B).im :=
  (s.ha.div s.hb).im_pos (by linarith) (by linarith [s.d_le])

theorem im_B (hd : 0 < s.d) : s.B.im < 0 :=
  s.hb.im_neg (by linarith [s.d_le]) (by linarith)

theorem cone_A (hd : 0 < s.d) : s.A ∈ s.cone := ⟨s.ha.im_eq.le,(s.im_A hd).le⟩
theorem cone_B (hd : 0 < s.d) : s.B ∈ s.cone :=
  ⟨(s.im_B hd).le,by simp [s.hb.1]⟩

theorem middle_left (hd : 0 < s.d) : s.middle.im < 0 := by
  simpa [middle,s.ha.im_eq] using s.im_B hd

theorem middle_right (hd : 0 < s.d) : 0 < (s.middle/s.B).im := by
  simpa [middle,add_div,s.hb.1] using s.im_A hd

theorem cone_iff (hd : 0 < s.d) (z : ℂ) :
    z ∈ interior s.cone ↔ z.im < 0 ∧ 0 < (z/s.B).im := by
  constructor
  · intro hz
    have ht : Tendsto (fun r : ℝ => z-r*s.middle) (𝓝[>] 0) (𝓝 z) := by
      simpa using ((show ContinuousAt (fun r : ℝ => z-r*s.middle) 0 by fun_prop).continuousWithinAt
        (s := Ioi (0:ℝ))).tendsto
    obtain ⟨r,hr,he⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually (mem_interior_iff_mem_nhds.mp hz))).exists
    have h₁ : 0 < r := hr
    simp only [sub_div,mul_div_assoc,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero] at he
    exact ⟨by linarith [mul_neg_of_pos_of_neg h₁ (s.middle_left hd)],
      by linarith [mul_pos h₁ (s.middle_right hd)]⟩
  · rintro ⟨h₁,h₂⟩
    apply mem_interior_iff_mem_nhds.mpr
    have hc : ContinuousAt (fun v : ℂ => (v/s.B).im) z := by fun_prop
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h₁),
      hc.eventually (lt_mem_nhds h₂)] with x hx hx' using ⟨le_of_lt hx,le_of_lt hx'⟩

theorem middle_mem (hd : 0 < s.d) : s.middle ∈ interior s.cone :=
  (s.cone_iff hd _).mpr ⟨s.middle_left hd,s.middle_right hd⟩

theorem im_below {P : ℂ} {x : ℝ} (hp : Phase P (-x))
    (hd : 0 < s.d) (hl : s.d ≤ x) (hu : x ≤ 1) : (P/s.B).im ≤ 0 := by
  rcases hl.eq_or_lt with e|e
  · subst x
    rw [hp.ratio s.hb]
    simp
  exact ((hp.div s.hb).im_neg (by linarith) (by linarith)).le

theorem tip_properties (hd : 0 < s.d) (P : ℂ) (hP : P ∈ s.tips) :
    P ≠ 0 ∧ P ∉ interior s.cone := by
  rw [s.cone_iff hd]
  simp only [tips,Finset.mem_insert,Finset.mem_singleton] at hP
  rcases hP with rfl|rfl|rfl|rfl|rfl
  · exact ⟨s.ha.1,fun h => (lt_irrefl _) (s.ha.im_eq ▸ h.1)⟩
  · exact ⟨s.hb.1,fun h => by simpa [s.hb.1] using h.2⟩
  · exact ⟨s.hx.1,fun h => (s.im_below s.hx hd s.hdx (s.hxy.trans s.y_le)).not_gt h.2⟩
  · exact ⟨s.hy.1,fun h => (s.im_below s.hy hd (s.hdx.trans s.hxy) s.y_le).not_gt h.2⟩
  · exact ⟨s.hz.1,fun h => (s.hz.im_pos s.pos_u s.hu).not_gt h.1⟩

theorem tip_slit (hd : 0 < s.d) {z P : ℂ} (hz : z ∈ interior s.cone)
    (hP : P ∈ s.tips) : 1-z/P ∈ Complex.slitPlane := by
  obtain ⟨hn,hout⟩ := s.tip_properties hd P hP
  by_cases h : (z/P).im=0
  · apply Or.inl
    rw [Complex.sub_re,Complex.one_re,sub_pos]
    by_contra! he
    let r := (z/P).re
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one he
    have hm : (r:ℂ)*P=z := by
      rw [show (r:ℂ)=z/P by exact Complex.ext rfl (by simp [h]),div_mul_cancel₀ _ hn]
    rw [← hm,s.cone_iff hd] at hz
    simp only [mul_div_assoc,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,add_zero] at hz
    exact hout ((s.cone_iff hd _).mpr ⟨neg_of_mul_neg_right hz.1 hr.le,
      pos_of_mul_pos_right hz.2 hr.le⟩)
  · exact Or.inr (by simpa using h)

end HeunSpectralTrees.LowContact.Sector
