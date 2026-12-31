module
public import HeunSpectralTrees.LowContact.Collinear
public import HeunSpectralTrees.LowContact.LowerLip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Approaching the two pieces of a boundary ray from inside the cone -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector
open Real Set Filter MeasureTheory
open scoped Topology Classical

variable (s : Sector) {r : ℝ}

def smoothX (z : ℂ) := fourth z * pole s.A z * pole s.B z * pole s.Y z * pole s.Z z

theorem smooth_pullback (hd : 0 < s.d) (hx : s.x=s.d) (hr : 0 < r) (hr' : r < ‖s.B‖) :
    s.smoothX (r*turn (-s.x)) = (↑(r^((4:ℝ)⁻¹)):ℂ)*turn ((-s.x)/4)*
      (↑((1-r/‖s.B‖)^(-((4:ℝ)⁻¹))):ℂ)*s.factorXB r := by
  rw [smoothX,ray_fourth (by linarith [s.x_le]) (by linarith) hr,ray_pole (s.ray_B hx) hr',
    ray_slanted,ray_slanted,ray_slanted]
  unfold factorXB trio
  ring

theorem flux_smooth (z : ℂ) : s.flux z = s.smoothX z * pole s.X z := by
  unfold flux smoothX
  ring

theorem smooth_cont_X (hd : 0 < s.d) (hx : s.x=s.d) (hy : s.x < s.y)
    (hr : 0 < r) (hr' : r < ‖s.B‖) :
    ContinuousAt s.smoothX (r*turn (-s.x)) := by
  have hl := (phase_real_mul (a := -s.x) hr).slit (by linarith [s.x_le]) (by linarith)
  obtain ⟨ha,hy',hz⟩ := s.other_poles hy (hd.trans_le s.hdx) hr
  have hb := ray_slit (s.ray_B hx) hr'
  exact (((((fourth_differentiable hl).mul (pole_differentiable ha)).mul
    (pole_differentiable hb)).mul (pole_differentiable hy')).mul
    (pole_differentiable hz)).continuousAt

theorem X_regular (hd : 0 < s.d) (hx : s.x=s.d) (hy : s.x < s.y)
    (hr : 0 < r) (hr' : r < ‖s.X‖) (hn : ‖s.X‖ < ‖s.B‖) :
    s.regular (r*turn (-s.x)) := by
  refine ⟨(phase_real_mul hr).slit (by linarith [s.x_le]) (by linarith),?_⟩
  intro P hP
  obtain ⟨ha,hy',hz⟩ := s.other_poles hy (hd.trans_le s.hdx) hr
  simp only [tips,Finset.mem_insert,Finset.mem_singleton] at hP
  rcases hP with rfl|rfl|rfl|rfl|rfl
  · exact ha
  · exact ray_slit (s.ray_B hx) (hr'.trans hn)
  · exact ray_slit s.hx hr'
  · exact hy'
  · exact hz

theorem edge_X (hd : 0 < s.d) (he : s.distinct) (hx : s.x=s.d) (hy : s.x < s.y)
    (hn : ‖s.X‖ < ‖s.B‖) {F : ℂ → ℂ}
    (hF : ∀ z ∈ interior s.cone, HasDerivAt F (s.flux z) z) :
    Edge F s.middle 0 s.X (s.wx*s.smallX) := by
  rw [smallX,prefixW,← integral_const_mul]
  apply s.regular_edge hd he s.origin (s.X_in_cone hd hx) s.hx.1.symm hF
  intro t ht
  have hx' := norm_pos_iff.mpr s.hx.1
  have hr := mul_pos hx' ht.1
  have hr' := mul_lt_of_lt_one_right hx' ht.2
  rw [s.open_X,sub_zero]
  refine ⟨s.X_regular hd hx hy hr hr' hn,?_⟩
  rw [s.flux_smooth,ray_pole s.hx hr',s.smooth_pullback hd hx hr (hr'.trans hn),opening_eq hx' ht,
    s.pullback_turn]
  conv => lhs;lhs;rw [s.hx.2]
  simp only [Complex.ofReal_mul]
  ring

theorem below_X (hd : 0 < s.d) (hx : s.x=s.d)
    {v : ℂ} (hv : v ∈ interior s.cone) : (1-v/s.X).im < 0 := by
  have h := ((s.cone_iff hd v).mp hv).2
  have hx' := norm_pos_iff.mpr s.hx.1
  have hb' := norm_pos_iff.mpr s.hb.1
  rw [show v/s.X=v/s.B*(s.B/s.X) by rw [← mul_div_assoc,div_mul_cancel₀ _ s.hb.1],
    (s.ray_B hx).ratio s.hx,Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add]
  exact sub_neg.mpr (mul_pos h (div_pos hb' hx'))

theorem X_limit (hd : 0 < s.d) (hx : s.x=s.d)
    (hr : ‖s.X‖ < r) :
    Tendsto (fun h => pole s.X (inside s.middle h (r*turn (-s.x)))) (𝓝[>] (0:ℝ))
      (𝓝 ((↑((r/‖s.X‖-1)^(-((4:ℝ)⁻¹))):ℂ)*turn (1/4))) := by
  have ha := norm_pos_iff.mpr s.hx.1
  apply lower_pole (f := fun h => 1-inside s.middle h (r*turn (-s.x))/s.X)
    (sub_pos.mpr ((one_lt_div ha).mpr hr))
  · rw [Complex.ofReal_sub,Complex.ofReal_one,neg_sub,← ray_ratio s.hx]
    exact tendsto_const_nhds.sub ((inside_limit _ _).div_const _)
  filter_upwards [(nhdsGT_basis_Ioc (0:ℝ)).mem_of_mem zero_lt_one] with h hh
  have hz : r*turn (-s.x) ∈ s.cone := by
    have hm : Phase (r*turn (-s.x)) (-s.x) := phase_real_mul (ha.trans hr)
    refine ⟨(hm.im_neg (by linarith [s.x_le]) (by linarith)).le,?_⟩
    rw [hm.ratio (s.ray_B hx)]
    simp
  exact s.below_X hd hx (inside_mem s.convex_cone (s.middle_mem hd) hz hh.1 hh.2)

end HeunSpectralTrees.LowContact.Sector
