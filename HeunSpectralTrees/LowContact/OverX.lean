module
public import HeunSpectralTrees.LowContact.AtX
import Mathlib.Tactic.Linarith

/-! # The chord formula through a limiting alignment of X and B -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector
open Real Set Filter MeasureTheory
open scoped Topology Classical

variable (s : Sector) {t r : ℝ}

theorem past_X_avoids (hd : 0 < s.d) (hx : s.x=s.d) (hy : s.x < s.y)
    (hr : ‖s.X‖ < r) (hr' : r < ‖s.B‖) : r*turn (-s.x) ∉ s.tips := by
  have hr₀ := (norm_pos_iff.mpr s.hx.1).trans hr
  obtain ⟨ha,hy',hz⟩ := s.other_poles hy (hd.trans_le s.hdx) hr₀
  have hu : ∀ P : ℂ, P ≠ 0 → 1-r*turn (-s.x)/P ∈ Complex.slitPlane →
      r*turn (-s.x) ≠ P := by
    intro P hP h e
    exact Complex.slitPlane_ne_zero h (by rw [e,div_self hP,sub_self])
  have hX : r*turn (-s.x) ≠ s.X := by
    intro e
    have he := congrArg norm e
    rw [norm_mul,norm_turn,mul_one,Complex.norm_real,Real.norm_of_nonneg hr₀.le] at he
    exact hr.ne he.symm
  simpa only [tips,Finset.mem_insert,Finset.mem_singleton,not_or] using
    (show r*turn (-s.x) ≠ s.A ∧ r*turn (-s.x) ≠ s.B ∧ r*turn (-s.x) ≠ s.X ∧
      r*turn (-s.x) ≠ s.Y ∧ r*turn (-s.x) ≠ s.Z from
      ⟨hu _ s.ha.1 ha,hu _ s.hb.1 (ray_slit (s.ray_B hx) hr'),hX,hu _ s.hy.1 hy',hu _ s.hz.1 hz⟩)

theorem between_XB (hn : ‖s.X‖ < ‖s.B‖) (ht : t ∈ Ioo (0:ℝ) 1) :
    ‖s.X‖ < ‖s.X‖+(‖s.B‖-‖s.X‖)*t ∧ ‖s.X‖+(‖s.B‖-‖s.X‖)*t < ‖s.B‖ := by
  exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hn) ht.1),
    by linarith [mul_lt_of_lt_one_right (sub_pos.mpr hn) ht.2]⟩

theorem tail_limit (hd : 0 < s.d) (hx : s.x=s.d) (hy : s.x < s.y) (hn : ‖s.X‖ < ‖s.B‖)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun h => (s.B-s.X)*s.flux (inside s.middle h (side s.X s.B t))) (𝓝[>] (0:ℝ))
      (𝓝 (s.wx*second 4 ‖s.X‖ ‖s.B‖ 1 s.factorXB t)) := by
  have ha := norm_pos_iff.mpr s.hx.1
  obtain ⟨hr,hr'⟩ := s.between_XB hn ht
  have hr₀ := ha.trans hr
  have hs := (s.smooth_cont_X hd hx hy hr₀ hr').tendsto.comp (inside_limit s.middle _)
  have h := (hs.mul (s.X_limit hd hx hr)).const_mul (s.B-s.X)
  rw [s.smooth_pullback hd hx hr₀ hr'] at h
  have hv : s.B-s.X = (↑(‖s.B‖-‖s.X‖):ℂ)*turn (-s.x) := by
    rw [Complex.ofReal_sub,sub_mul,← s.hx.2,← (s.ray_B hx).2]
  rw [s.beyond_X hx,second_eq ha hn ht]
  simp only [s.flux_smooth]
  convert h using 2 <;> try rfl
  rw [s.pullback_turn,hv]
  simp only [Complex.ofReal_mul]
  ring

theorem edge_XB (hd : 0 < s.d) (he : s.distinct) (hx : s.x=s.d) (hy : s.x < s.y)
    (hn : ‖s.X‖ < ‖s.B‖) {F : ℂ → ℂ}
    (hF : ∀ z ∈ interior s.cone, HasDerivAt F (s.flux z) z) :
    Edge F s.middle s.X s.B (s.wx*tailW 4 ‖s.X‖ ‖s.B‖ 1 s.factorXB) := by
  rw [tailW,← integral_const_mul]
  refine edge_limit s.convex_cone (s.middle_mem hd) (s.X_in_cone hd hx) (s.cone_B hd)
    he.1.symm (fun P h => (s.tip_properties hd P h).2) ?_ (by unfold mass;positivity)
    (s.flux_bound hd he) (s.flux_differentiable hd) hF (fun _ ht => s.tail_limit hd hx hy hn ht)
  intro t ht
  rw [s.beyond_X hx]
  exact s.past_X_avoids hd hx hy (s.between_XB hn ht).1 (s.between_XB hn ht).2

theorem split_difference (hd : 0 < s.d) (he : s.distinct) (hx : s.x=s.d) (hy : s.x < s.y)
    (hn : ‖s.X‖ < ‖s.B‖) : s.periodD=s.wx*s.largeB-s.periodA := by
  obtain ⟨_,hF⟩ := primitive s.convex_cone (s.flux_differentiable hd)
  rw [largeB,mul_add]
  exact (s.edge_A hd he hF).triangle (s.edge_D hd he hF)
    ((s.edge_X hd he hx hy hn hF).add (s.edge_XB hd he hx hy hn hF))

end HeunSpectralTrees.LowContact.Sector
