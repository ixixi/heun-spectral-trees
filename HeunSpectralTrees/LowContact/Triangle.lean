module
public import HeunSpectralTrees.LowContact.SlitEdge
import Mathlib.Tactic.Linarith

/-! # Deforming to the chord when the ray to B is unobstructed -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Set Real MeasureTheory

theorem Phase.smooth_ratio {P X : ℂ} {x t : ℝ} (hp : Phase P x) (hx : Phase X x)
    (ht : t ∈ Ioo (0:ℝ) 1) (hn : ‖P‖ ≤ ‖X‖) : 1-t*P/X ∈ Complex.slitPlane := by
  rw [mul_div_assoc,hp.ratio hx,← Complex.ofReal_mul]
  exact Or.inl (by
    simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re,sub_pos]
    exact (mul_le_of_le_one_right ht.1.le ((div_le_one (norm_pos_iff.mpr hx.1)).mpr hn)).trans_lt ht.2)

namespace Sector
variable (s : Sector)

def periodB := ∫ t, fourDensity s.B (-s.d) s.A s.X s.Y s.Z t ∂pieceMeasure

theorem regular_B (hd : 0 < s.d) (hy : s.d < s.y)
    (hx : s.x=s.d → ‖s.B‖ < ‖s.X‖) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    s.regular (t*s.B) := by
  have ht' := s.y_le
  have hu := s.hu
  have hu' := s.pos_u
  have hd' := s.d_le
  have hxy := s.hxy
  refine ⟨(s.hb.scale ht.1).slit (by linarith) (by linarith),?_⟩
  intro P hP
  simp only [tips,Finset.mem_insert,Finset.mem_singleton] at hP
  rcases hP with rfl|rfl|rfl|rfl|rfl
  · exact (s.hb.separate s.ha (by linarith) (by linarith) (by linarith)).slit ht.1.le
  · exact tip_self s.hb.1 ht.2
  · rcases s.hdx.eq_or_lt with he|he
    · exact s.hb.smooth_ratio (by rw [he];exact s.hx) ht (hx he.symm).le
    · exact (s.hb.separate s.hx (by linarith) (by linarith) (by linarith)).slit ht.1.le
  · exact (s.hb.separate s.hy (by linarith) (by linarith) (by linarith)).slit ht.1.le
  · exact (s.hb.separate s.hz (by linarith) (by linarith) (by linarith)).slit ht.1.le

theorem edge_B (hd : 0 < s.d) (he : s.distinct) (hy : s.d < s.y)
    (hx : s.x=s.d → ‖s.B‖ < ‖s.X‖)
    {F : ℂ → ℂ} (hF : ∀ z ∈ interior s.cone, HasDerivAt F (s.flux z) z) :
    Edge F s.middle 0 s.B s.periodB := by
  apply s.regular_edge hd he s.origin (s.cone_B hd) s.hb.1.symm hF
  intro t ht
  rw [side,sub_zero,zero_add]
  refine ⟨s.regular_B hd hy hx ht,?_⟩
  have hh := s.hb.scale ht.1
  rw [fourDensity,liftPow_cpow hh.1 (hh.arg_eq (by linarith [s.d_le]) (by linarith)),
    Complex.ofReal_inv,Complex.ofReal_ofNat]
  unfold flux pole fourth
  rw [mul_div_cancel_right₀ _ s.hb.1]
  ring

theorem radial_difference (hd : 0 < s.d) (he : s.distinct) (hy : s.d < s.y)
    (hx : s.x=s.d → ‖s.B‖ < ‖s.X‖) : s.periodD=s.periodB-s.periodA := by
  obtain ⟨_,hF⟩ := primitive s.convex_cone (s.flux_differentiable hd)
  exact (s.edge_A hd he hF).triangle (s.edge_D hd he hF) (s.edge_B hd he hy hx hF)

theorem strict_radial {C : ℂ} {a b z : ℝ}
    (hd : 0 < s.d) (he : s.distinct) (hy : s.d < s.y)
    (hx : s.x=s.d → ‖s.B‖ < ‖s.X‖) (hc : C ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (hA : s.periodA=C*a) (hB : s.periodB=C*(b+(1+Complex.I)*a)) (hZ : s.periodZ= -(C*z)) :
    s.x+s.y+s.d < 1 ∧ s.γ < 1/2 :=
  s.strict_periods hd he.1 he.2.1 hc ha hb hz hA hZ (by
    rw [s.radial_difference hd he hy hx,hB,hA];ring)

end Sector
end HeunSpectralTrees.LowContact
