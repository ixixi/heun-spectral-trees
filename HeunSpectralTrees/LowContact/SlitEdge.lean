module
public import HeunSpectralTrees.LowContact.Flux
public import HeunSpectralTrees.LowContact.Forced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Boundary integration off the cuts -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set MeasureTheory Filter
open scoped Topology Classical

theorem Phase.slit {z : ℂ} {a : ℝ} (h : Phase z a) (hl : -1 < a) (hu : a < 1) :
    z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff_arg.mpr ⟨by rw [h.arg_eq hl hu.le]; exact (mul_lt_of_lt_one_right pi_pos hu).ne,h.1⟩

theorem tip_self {P : ℂ} (hn : P ≠ 0) {t : ℝ} (ht : t < 1) :
    1-t*P/P ∈ Complex.slitPlane := by
  rw [mul_div_cancel_right₀ _ hn]
  exact Or.inl (by simp [ht])

namespace Sector
variable (s : Sector) {F : ℂ → ℂ} {p q : ℂ}

def regular (z : ℂ) := z ∈ Complex.slitPlane ∧ ∀ P ∈ s.tips, 1-z/P ∈ Complex.slitPlane

theorem regular_avoids (hd : 0 < s.d) {z : ℂ} (h : s.regular z) : z ∉ s.tips := by
  intro hz
  have hh := Complex.slitPlane_ne_zero (h.2 z hz)
  exact hh (by rw [div_self (s.tip_properties hd z hz).1,sub_self])

theorem regular_edge (hd : 0 < s.d) (he : s.distinct) (hp : p ∈ s.cone) (hq : q ∈ s.cone)
    (hpq : p ≠ q) (hF : ∀ z ∈ interior s.cone, HasDerivAt F (s.flux z) z)
    {g : ℝ → ℂ} (hg : ∀ t ∈ Ioo (0:ℝ) 1, s.regular (side p q t) ∧
      (q-p)*s.flux (side p q t) = g t) :
    Edge F s.middle p q (∫ t, g t ∂pieceMeasure) := by
  refine edge_limit s.convex_cone (s.middle_mem hd) hp hq hpq
    (fun P h => (s.tip_properties hd P h).2)
    (fun t ht => s.regular_avoids hd (hg t ht).1) (by unfold mass;positivity)
    (s.flux_bound hd he) (s.flux_differentiable hd) hF ?_
  intro t ht
  obtain ⟨⟨h₁,h₂⟩,ht'⟩ := hg t ht
  rw [← ht']
  exact tendsto_const_nhds.mul
    ((s.flux_diff h₁ h₂).continuousAt.tendsto.comp (inside_limit _ _))

theorem A_regular (hd : 0 < s.d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    s.regular (t*s.A) := by
  have hx := s.hdx
  have hy := s.hxy
  have ht' := s.y_le
  have hu := s.hu
  have hu' := s.pos_u
  refine ⟨(s.ha.scale ht.1).slit (by norm_num) (by norm_num),?_⟩
  intro P hP
  simp only [tips,Finset.mem_insert,Finset.mem_singleton] at hP
  rcases hP with rfl|rfl|rfl|rfl|rfl
  · exact tip_self s.ha.1 ht.2
  · exact (s.ha.separate s.hb (by linarith) (by linarith) (by linarith)).slit ht.1.le
  · exact (s.ha.separate s.hx (by linarith) (by linarith) (by linarith)).slit ht.1.le
  · exact (s.ha.separate s.hy (by linarith) (by linarith) (by linarith)).slit ht.1.le
  · exact (s.ha.separate s.hz (by linarith) (by linarith) (by linarith)).slit ht.1.le

theorem edge_A (hd : 0 < s.d) (he : s.distinct)
    (hF : ∀ z ∈ interior s.cone, HasDerivAt F (s.flux z) z) :
    Edge F s.middle 0 s.A s.periodA := by
  apply s.regular_edge hd he s.origin (s.cone_A hd) s.ha.1.symm hF
  intro t ht
  rw [side,sub_zero,zero_add]
  refine ⟨s.A_regular hd ht,?_⟩
  have hh := s.ha.scale ht.1
  rw [fourDensity,liftPow_cpow hh.1 (hh.arg_eq (by norm_num) (by norm_num)),
    Complex.ofReal_inv,Complex.ofReal_ofNat]
  unfold flux pole fourth
  rw [mul_div_cancel_right₀ _ s.ha.1]
  ring

theorem edge_D (hd : 0 < s.d) (he : s.distinct)
    (hF : ∀ z ∈ interior s.cone, HasDerivAt F (s.flux z) z) :
    Edge F s.middle s.A s.B s.periodD := by
  apply s.regular_edge hd he (s.cone_A hd) (s.cone_B hd) (sub_ne_zero.mp s.hc.1).symm hF
  intro t ht
  refine ⟨⟨Or.inl (s.point_re ht.1.le),?_⟩,by unfold chordForm flux fourth pole side point;ring⟩
  intro P hP
  obtain ⟨hA,hB⟩ := s.factors ht.1 ht.2 rfl
  obtain ⟨hX,hY,hZ⟩ := s.point_slit ht (hd.trans_le s.hdx)
  simp only [tips,Finset.mem_insert,Finset.mem_singleton] at hP
  rcases hP with rfl|rfl|rfl|rfl|rfl
  · exact hA.slit (by linarith [s.hg']) (by linarith [s.angle_le])
  · exact hB.slit (by linarith [s.hg']) (by linarith [s.angle_le])
  · exact hX
  · exact hY
  · exact hZ

end Sector
end HeunSpectralTrees.LowContact
