module

public import HeunSpectralTrees.Velocity.Winding

@[expose] public section

/-! # A single logarithm chart near each end of the cylinder -/

namespace HeunSpectralTrees.Velocity
open Complex Real Set Filter Topology Finite.High MeasureTheory
noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}
variable {u : Transported v} (a : Branch u)
variable {L : Filter ℝ} {c : ℂ}

theorem tail_region {p : ℝ → Prop} (hL : L = atTop ∨ L = atBot) (hp : ∀ᶠ t in L, p t) :
    ∃ s : Set ℝ, s.Nonempty ∧ IsPreconnected s ∧ s ∈ L ∧ ∀ t ∈ s, p t := by
  rcases hL with rfl|rfl
  · obtain ⟨b,hb⟩ := eventually_atTop.1 hp
    exact ⟨Ici b,nonempty_Ici,isPreconnected_Ici,Ici_mem_atTop _,fun t ht => hb t ht⟩
  · obtain ⟨b,hb⟩ := eventually_atBot.1 hp
    exact ⟨Iic b,nonempty_Iic,isPreconnected_Iic,Iic_mem_atBot _,fun t ht => hb t ht⟩

theorem end_near (h : u.End L c) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in L, ∀ w ∈ Icc (0:ℝ) 1, ‖unwound u t (2*π*w)-c‖ < r := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.G r hr] with t ht w hw
  rw [unwound_dist,← dist_eq_norm,dist_comm]
  exact ht w hw

theorem end_chart (hL : L = atTop ∨ L = atBot) (h : u.End L c) (hc : c ≠ 0) :
    ∃ K : ℂ, ∀ᶠ t in L, ∀ w ∈ Icc (0:ℝ) 1,
      -disp a t (2*π*w)-Complex.log (unwound u t (2*π*w)/c) = K ∧
      ‖Complex.log (unwound u t (2*π*w)/c)‖ ≤ 3/2*‖unwound u t (2*π*w)-c‖/‖c‖ := by
  have hn := norm_pos_iff.mpr hc
  obtain ⟨s,⟨t₀,ht₀⟩,hs,hs',hbound⟩ :=
    tail_region hL (end_near h (show 0 < ‖c‖/2 by positivity))
  let z : ℝ × ℝ → ℝ × ℝ := fun y => (y.1,2*π*y.2)
  have hz : Continuous z := by unfold z; fun_prop
  let F : ℝ × ℝ → ℂ := fun y => -disp a y.1 (2*π*y.2)-Complex.log c
  let G : ℝ × ℝ → ℂ := fun y => unwound u y.1 (2*π*y.2)/c
  let S := s ×ˢ Icc (0:ℝ) 1
  have hf : Continuous F := ((disp_cont a).comp hz).neg.sub continuous_const
  have he (y : ℝ × ℝ) : Complex.exp (F y) = G y := by
    unfold F G
    rw [Complex.exp_sub,disp_exp,exp_log hc]
  have hg : Continuous G := by rw [show G = _ from (funext he).symm]; fun_prop
  have hb (y : ℝ × ℝ) (hy : y ∈ S) : ‖G y-1‖ ≤ 1/2 := by
    unfold G
    rw [div_sub' hc,mul_one,norm_div,div_le_iff₀ hn]
    linarith only [hbound y.1 hy.1 y.2 hy.2]
  have hl : ContinuousOn (fun y => Complex.log (G y)) S :=
    hg.continuousOn.clog (fun y hy => (disk_log (hb y hy)).1)
  have he' (y : ℝ × ℝ) (hy : y ∈ S) : Complex.exp (F y) = Complex.exp (Complex.log (G y)) := by
    rw [← he,exp_log (exp_ne_zero _)]
  let y₀ := (t₀,(0:ℝ))
  have hy₀ : y₀ ∈ S := ⟨ht₀,left_mem_Icc.mpr zero_le_one⟩
  refine ⟨F y₀-Complex.log (G y₀)+Complex.log c,?_⟩
  filter_upwards [hs'] with t ht w hw
  have hy : (t,w) ∈ S := ⟨ht,hw⟩
  constructor
  · rw [← unique_log (hs.prod isPreconnected_Icc) hf.continuousOn hl he' hy hy₀]
    unfold F G
    ring
  · have b := (disk_log (hb _ hy)).2
    unfold G at b
    rw [div_sub' hc,mul_one,norm_div,← mul_div_assoc] at b
    exact b

end
end HeunSpectralTrees.Velocity
