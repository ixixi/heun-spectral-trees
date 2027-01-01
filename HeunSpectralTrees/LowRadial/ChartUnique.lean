module

public import HeunSpectralTrees.LowRadial.ChartRegion

@[expose] public section

/-! # Uniqueness of a continuous holomorphic chart from its trace on the horizontal seam -/

namespace HeunSpectralTrees.LowRadial
open Set Metric Filter Topology Complex LowContact.Hull HeunSpectralTrees.Finite.High.Strip
noncomputable section

variable {T : ℂ} {f g : ℂ → ℂ}

theorem chart_real (h : 0 < T.im) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 2) :
    (x:ℂ) ∈ closure (chartRegion T) := by
  apply crossed_closed h _ (by simp)
  exact ⟨by simp [ht,pos,hx.1],mem_ball_zero_iff.mpr (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1];exact hx.2)⟩

theorem chart_unique (h : 0 < T.im)
    (hc : ContinuousOn f (closure (chartRegion T)))
    (hc' : ContinuousOn g (closure (chartRegion T)))
    (hf : DifferentiableOn ℂ f (chartRegion T))
    (hg : DifferentiableOn ℂ g (chartRegion T))
    (he : ∀ x ∈ Ioo (0:ℝ) 2, f x = g x) :
    EqOn f g (closure (chartRegion T)) := by
  let F := splice 0 (fun _ => 0) (f-g)
  have he' (z : ℂ) (hz : z ∈ crossed T) (hi : z.im = 0) : (0:ℂ) = (f-g) z := by
    have hp := hz.1.2
    simp [pos,ht,hi] at hp
    have h₂ := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz.2)
    have hm : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hi]
    rw [Pi.sub_apply,← hm,he z.re ⟨hp,h₂⟩,sub_self]
  have ha : AnalyticOnNhd ℂ F (crossed T) := by
    refine splice_analytic (crossed_open T) he' continuousOn_const
      ((hc.sub hc').mono (fun _ hz => crossed_closed h hz.1 hz.2))
      (fun _ _ _ => differentiableAt_const _) ?_
    intro z hz hi
    exact (hf.sub hg).differentiableAt (((open_W T).inter isOpen_ball).mem_nhds
      ⟨⟨div_pos hi h,hz.1⟩,hz.2⟩)
  have h₁ : (1:ℂ) ∈ crossed T := by
    exact ⟨by simp [ht,pos],mem_ball_zero_iff.mpr (by simp)⟩
  have hh : Tendsto (fun r : ℝ => 1 - (r:ℂ)*I) (𝓝[>] 0) (𝓝 (1:ℂ)) := by
    simpa using (show Continuous (fun r : ℝ => 1 - (r:ℂ)*I) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨r,hr,hr'⟩ := ((hh.eventually ((crossed_open T).mem_nhds h₁)).and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)).exists
  have hn : (1-(r:ℂ)*I).im < 0 := by simpa using hr'
  have hh' : EqOn F (fun _ => 0) (crossed T) :=
    ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      (crossed_convex T).isPreconnected hr (by
        filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hn)] with w hw
        exact splice_lower hw.le)
  refine EqOn.of_subset_closure ?_ hc hc' subset_closure (Subset.refl _)
  intro z hz
  have hz' : z ∈ crossed T := ⟨hz.1.2,hz.2⟩
  have hi : 0 < z.im := by simpa using (lt_div_iff₀ h).mp hz.1.1
  exact sub_eq_zero.mp ((splice_upper (he' _ hz') hi.le).symm.trans (hh' hz'))

end
end HeunSpectralTrees.LowRadial
