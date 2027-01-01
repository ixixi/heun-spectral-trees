module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Uniform control of an arc by a small relative derivative -/

namespace HeunSpectralTrees.Finite.High

open Set Filter Topology

noncomputable section

variable {a b L : ℝ} {f : ℝ → ℂ}

theorem arc_change (hb : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (h : ∀ x ∈ Ioo a b, ‖deriv f x‖ ≤ L) (hp : 0 ≤ L) {y : ℝ} (hy : y ∈ Icc a b) :
    ‖f y-f a‖ ≤ L*(b-a) := by
  have hh {x t : ℝ} (hx : x ∈ Ioo a b) (ht : t ∈ Ioo a b) : ‖f t-f x‖ ≤ L*(b-a) := by
    apply ((convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le hd h hx ht).trans
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [hx.2,ht.1],by linarith [hx.1,ht.2]⟩) hp
  have hz : a ∈ Icc a b := left_mem_Icc.mpr hb.le
  rw [← closure_Ioo hb.ne] at hy hz hc
  exact le_on_closure (f := fun t => ‖f t-f a‖) (g := fun _ => L*(b-a))
    (fun t ht => le_on_closure (f := fun x => ‖f t-f x‖) (g := fun _ => L*(b-a))
      (fun _ hx => hh hx ht) (continuousOn_const.sub hc).norm continuousOn_const hz)
    (hc.sub continuousOn_const).norm continuousOn_const hy

theorem arc_except (hp : 0 ≤ L) (s : Finset ℝ) (hb : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ s → DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ L) :
    ‖f b-f a‖ ≤ L*(b-a) := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    exact arc_change hb hc (fun x hx => (hd x hx (by simp)).1)
      (fun x hx => (hd x hx (by simp)).2) hp (right_mem_Icc.mpr hb.le)
  | @insert z s _ ih =>
    by_cases hz : z ∈ Ioo a b
    · have hl := ih hz.1 (hc.mono (Icc_subset_Icc_right hz.2.le))
        (fun x hx h => hd x ⟨hx.1,hx.2.trans hz.2⟩
          (by simp [hx.2.ne,h]))
      have hr := ih hz.2 (hc.mono (Icc_subset_Icc_left hz.1.le))
        (fun x hx h => hd x ⟨hz.1.trans hx.1,hx.2⟩
          (by simp [hx.1.ne',h]))
      have hh := dist_triangle (f b) (f z) (f a)
      simp only [dist_eq_norm] at hh
      linarith only [hl,hr,hh]
    exact ih hb hc (fun x hx h => hd x hx
      (by have he : x ≠ z := fun e => hz (e ▸ hx); simp [he,h]))

theorem arc_from_zero (hb : 0 < b) (hc : ContinuousOn f (Icc 0 b))
    (s : Finset ℝ) (hd : ∀ x ∈ Ioo 0 b, x ∉ s → DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ L)
    (hp : 0 ≤ L) {y : ℝ} (hy : y ∈ Icc 0 b) : ‖f y-f 0‖ ≤ L*b := by
  rcases hy.1.eq_or_lt with he | he
  · rw [← he,sub_self,norm_zero]
    exact mul_nonneg hp hb.le
  refine (arc_except hp s he (hc.mono (Icc_subset_Icc_right hy.2))
    (fun x hx => hd x ⟨hx.1,hx.2.trans_le hy.2⟩)).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left hy.2 hp

theorem relative_arc (hb : 0 < b) (hc : ContinuousOn f (Icc 0 b))
    (s : Finset ℝ) (hd : ∀ x ∈ Ioo 0 b, x ∉ s → DifferentiableAt ℝ f x ∧ ‖deriv f x‖ ≤ L * ‖f x‖) (hp : 0 ≤ L)
    (hL : 2*L*b ≤ 1) {y : ℝ} (hy : y ∈ Icc 0 b) :
    ‖f y-f 0‖ ≤ L*(2*‖f 0‖)*b := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.le) hc.norm
  have h₁ (x : ℝ) (hx : x ∈ Ioo 0 b) (hs : x ∉ s) : ‖deriv f x‖ ≤ L * ‖f u‖ :=
    (hd x hx hs).2.trans (mul_le_mul_of_nonneg_left (hm (Ioo_subset_Icc_self hx)) hp)
  have he := arc_from_zero hb hc s (fun x hx hs => ⟨(hd x hx hs).1,h₁ x hx hs⟩) (by positivity) hu
  have h₂ : ‖f u‖ ≤ 2*‖f 0‖ := by
    linarith only [he,norm_le_norm_sub_add (f u) (f 0),
      mul_le_mul_of_nonneg_right hL (norm_nonneg (f u))]
  exact arc_from_zero hb hc s
    (fun x hx hs => ⟨(hd x hx hs).1,(h₁ x hx hs).trans (mul_le_mul_of_nonneg_left h₂ hp)⟩) (by positivity) hy

theorem arc_limit {F : ℝ → ℝ → ℂ} {l : Filter ℝ} {c : ℂ}
    (hb : 0 < b) (hc : ∀ t, ContinuousOn (F t) (Icc 0 b))
    (h : ∀ ε > 0, ∀ᶠ t in l, ∃ s : Finset ℝ, ∀ x ∈ Ioo 0 b, x ∉ s →
      DifferentiableAt ℝ (F t) x ∧ ‖deriv (F t) x‖ ≤ ε * ‖F t x‖)
    (h₀ : Tendsto (fun t => F t 0) l (𝓝 c)) : TendstoUniformlyOn F (fun _ => c) l (Icc 0 b) := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε he
  let L := min (1/(2*b)) (ε/(4*b*(‖c‖+1)))
  have hp : 0 < L := by unfold L; positivity
  have hL : 2*L*b ≤ 1 := by
    have h' := (le_div_iff₀ (show 0 < 2*b by positivity)).mp
      (show L ≤ 1/(2*b) from min_le_left _ _)
    linarith
  have he' : L*(2*(‖c‖+1))*b ≤ ε/2 := by
    have h' := (le_div_iff₀ (show 0 < 4*b*(‖c‖+1) by positivity)).mp
      (show L ≤ ε/(4*b*(‖c‖+1)) from min_le_right _ _)
    linarith
  filter_upwards [h L hp,h₀.eventually (Metric.ball_mem_nhds _ (half_pos he)),
    h₀.norm.eventually (gt_mem_nhds (show ‖c‖ < ‖c‖+1 by linarith))] with t ht ht₀ ht₁ y hy
  obtain ⟨s,hs⟩ := ht
  have hh := relative_arc hb (hc t) s hs hp.le hL hy
  have ha : ‖F t 0‖ ≤ ‖c‖+1 := (show ‖F t 0‖ < ‖c‖+1 from ht₁).le
  have hh' : dist (F t y) (F t 0) ≤ ε/2 := by
    rw [dist_eq_norm]
    exact hh.trans ((by gcongr : L*(2*‖F t 0‖)*b ≤ L*(2*(‖c‖+1))*b).trans he')
  rw [dist_comm]
  exact (dist_triangle _ (F t 0) _).trans_lt ((add_lt_add_of_le_of_lt hh'
    (show dist (F t 0) c < ε/2 from ht₀)).trans_eq (add_halves ε))

end
end HeunSpectralTrees.Finite.High
