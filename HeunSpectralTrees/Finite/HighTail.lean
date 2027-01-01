module

public import HeunSpectralTrees.Finite.HighIntegral

@[expose] public section

/-! # The tail of the normalized mass

The two comparisons with h/R follow by differentiating R-h and
h-(1-b(x))R on the ray starting at x. This avoids a separate
exponential comparison on each ray.
-/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology Set

noncomputable section

structure Mass (k : ℕ) where
  p : ℝ → ℝ
  b : ℝ → ℝ
  H : ℝ → ℝ
  hk : 5 ≤ k
  hb : ∀ t, 0 < b t
  hbp : ∀ t, b t < p t
  hp' : ∀ t, p t ≤ P k
  hH : ∀ t, 0 < H t
  decreasing : Antitone b
  dp : ∀ t, HasDerivAt p (-(p t)*(p t-b t)) t
  dH : ∀ t, HasDerivAt H (-(1-p t)*H t) t
  mass : (∫ t, p t*H t) = (k:ℝ)+1
  pBot : Tendsto p atBot (𝓝 (P k))
  HBot : Tendsto H atBot (𝓝 0)
  pTop : Tendsto p atTop (𝓝 0)
  HTop : Tendsto H atTop (𝓝 0)

private theorem ray_nonneg {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (ht : Tendsto f atTop (𝓝 0)) {a : ℝ} (h : ∀ t, a ≤ t → g t ≤ 0) :
    0 ≤ f a := by
  have hn := antitoneOn_of_hasDerivWithinAt_nonpos
    (f := f) (f' := g) (convex_Ici a)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t e => h t (interior_subset e))
  exact le_of_tendsto ht ((eventually_ge_atTop a).mono fun t e =>
    hn self_mem_Ici (mem_Ici.mpr e) e)

namespace Mass

variable {k : ℕ} (s : Mass k)

def h (t : ℝ) := s.p t*s.H t
def R (t : ℝ) := ∫ y in Ioi t, s.h y

theorem hp (t : ℝ) : 0 < s.p t := (s.hb t).trans (s.hbp t)
theorem hh (t : ℝ) : 0 < s.h t := mul_pos (s.hp t) (s.hH t)

theorem dh (t : ℝ) : HasDerivAt s.h ((s.b t-1)*s.h t) t := by
  convert (s.dp t).fun_mul (s.dH t) using 1
  · rfl
  · unfold h
    ring

theorem continuous_h : Continuous s.h :=
  continuous_iff_continuousAt.mpr fun t => (s.dh t).continuousAt

theorem integrable_h : Integrable s.h := by
  by_contra h
  have h0 : (∫ t, s.h t) = (k:ℝ)+1 := s.mass
  rw [integral_undef h] at h0
  have hk : (0:ℝ) ≤ k := by positivity
  linarith

theorem R_top : Tendsto s.R atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id

theorem R_bot : Tendsto s.R atBot (𝓝 ((k:ℝ)+1)) := by
  rw [← s.mass]
  exact (aecover_Ioi tendsto_id).integral_tendsto_of_countably_generated s.integrable_h

theorem dR (t : ℝ) : HasDerivAt s.R (-s.h t) t := by
  have he : s.R = fun u => s.R 0 - ∫ x in (0:ℝ)..u, s.h x := by
    funext u
    have h := intervalIntegral.integral_interval_add_Ioi
      (s.integrable_h.integrableOn (s := Ioi 0)) (s.integrable_h.integrableOn (s := Ioi u))
    exact eq_sub_of_add_eq (add_comm _ _ |>.trans h)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (s.continuous_h.intervalIntegrable 0 t)
    s.continuous_h.aestronglyMeasurable.stronglyMeasurableAtFilter
    s.continuous_h.continuousAt).const_sub _

theorem h_top : Tendsto s.h atTop (𝓝 0) := by
  unfold h
  simpa using s.pTop.mul s.HTop

theorem h_le_R (a : ℝ) : s.h a ≤ s.R a := by
  have h0 : Tendsto (fun t => s.R t-s.h t) atTop (𝓝 0) := by
    simpa using s.R_top.sub s.h_top
  apply sub_nonneg.mp
  refine ray_nonneg (fun t => (s.dR t).fun_sub (s.dh t)) h0 (a := a) ?_
  intro t _
  linarith only [mul_pos (s.hb t) (s.hh t)]

theorem hR (t : ℝ) : 0 < s.R t := (s.hh t).trans_le (s.h_le_R t)

theorem R_compare (a : ℝ) : (1-s.b a)*s.R a ≤ s.h a := by
  have h0 : Tendsto (fun t => s.h t-(1-s.b a)*s.R t) atTop (𝓝 0) := by
    simpa using s.h_top.sub (s.R_top.const_mul (1-s.b a))
  apply sub_nonneg.mp
  refine ray_nonneg (fun t => (s.dh t).fun_sub ((s.dR t).const_mul (1-s.b a))) h0
    (a := a) ?_
  intro t ht
  linarith only [mul_le_mul_of_nonneg_right (s.decreasing ht) (s.hh t).le]

theorem D_le (a : ℝ) : s.H a+s.R a*invN k ≤ 1 := by
  have hd := fun t => (s.dH t).fun_add ((s.dR t).mul_const (invN k))
  have hn : Antitone (fun t => s.H t+s.R t*invN k) := by
    refine antitone_of_hasDerivAt_nonpos hd ?_
    intro t
    obtain ⟨_,hi,_,hP⟩ := range_order s.hk
    have hh : (1-invN k)*s.p t ≤ 1 :=
      (mul_le_mul_of_nonneg_left (s.hp' t) (sub_nonneg.mpr hi)).trans hP.le
    change -(1-s.p t)*s.H t + -(s.p t*s.H t)*invN k ≤ 0
    linarith only [mul_le_mul_of_nonneg_right hh (s.hH t).le]
  have hs : Tendsto (fun t => s.H t+s.R t*invN k) atBot (𝓝 1) := by
    have h1 : 0+((k:ℝ)+1)*invN k = 1 := by
      unfold invN
      field_simp
      norm_num
    rw [← h1]
    exact s.HBot.add (s.R_bot.mul_const (invN k))
  exact ge_of_tendsto hs ((eventually_le_atBot a).mono fun _ h => hn h)

def profile (t : ℝ) : Profile k :=
  ⟨s.p t,s.b t,s.H t,s.R t,s.hk,s.hb t,s.hbp t,s.hp' t,s.hH t,s.hR t,s.D_le t,
    (le_div_iff₀ (s.hR t)).mpr (s.R_compare t),(div_le_one (s.hR t)).mpr (s.h_le_R t)⟩

theorem dynamics : Dynamics s.profile := ⟨s.dp,s.dH,s.dR⟩
theorem ends : Ends s.profile := ⟨s.pBot,s.HBot,s.R_bot,s.pTop,s.HTop,s.R_top⟩

theorem integral_H : Integrable s.H ∧ (∫ t, s.H t) = (k:ℝ)+1 := by
  have hder : ∀ t, HasDerivAt (fun t => -s.R t-s.H t) (s.H t) t := by
    intro t
    convert (s.dR t).neg.sub (s.dH t) using 1
    unfold h
    ring
  simpa using nonneg_primitive hder (fun t => (s.hH t).le)
    (s.R_bot.neg.sub s.HBot) (s.R_top.neg.sub s.HTop)

theorem integral_F :
    Integrable (fun t => (s.profile t).F) ∧ (∫ t, (s.profile t).F) = 1 :=
  probability s.dynamics s.ends

end Mass
end
end HeunSpectralTrees.Finite.High
