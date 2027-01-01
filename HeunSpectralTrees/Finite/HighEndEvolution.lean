module

public import HeunSpectralTrees.Finite.HighEndpoints
public import HeunSpectralTrees.Velocity.Bounds

@[expose] public section

/-! # Uniform decay of the velocity and the derivative in time at both ends -/

namespace HeunSpectralTrees.Finite.High

open Real Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {L : Filter ℝ}

theorem Sectors.q_end (x : Sectors k) (hL : L = atBot ∨ L = atTop) :
    Tendsto (fun t => x.p t-x.b t) L (𝓝 0) := by
  rcases hL with rfl | rfl
  · have hb : Tendsto x.b atBot (𝓝 (P k)) := by
      have he := (tendsto_finsetSum Finset.univ (fun i _ => x.A_bot i)).div_const (k:ℝ)
      unfold b P
      simpa using he
    simpa using x.p_bot.sub hb
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds x.p_top
      (fun t => sub_nonneg.mpr (x.b_lt_p t).le) (fun t => sub_le_self _ (x.hb t).le)

theorem Trace.velocity_end (v : Trace x j l) (hL : L = atBot ∨ L = atTop) :
    TendstoUniformly (fun t => v.v t) (fun _ => (0:ℝ)) L := by
  have he : Tendsto (fun t => 2*(π*(x.p t-x.b t))) L (𝓝 0) := by
    simpa using ((x.q_end hL).const_mul π).const_mul 2
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [he.eventually (gt_mem_nhds hε)] with t ht θ
  have h₀ : v.v t 0 = 0 := by simpa using v.plus t 0 (left_mem_Icc.mpr zero_le_one)
  have hb (y : ℝ) := ((Velocity.bounds x v t).1 y).trans (mul_le_of_le_one_right
    (mul_nonneg pi_pos.le (sub_nonneg.mpr (x.b_lt_p t).le))
    (sub_le_self _ (x.mass.profile t).hu.le))
  have h := dist_triangle (v.v t 0) (Phase.velocityMean (v.v t)) (v.v t θ)
  rw [dist_comm (Phase.velocityMean (v.v t)) (v.v t θ),h₀] at h
  have h' := hb 0
  rw [h₀] at h'
  simp only [Real.dist_eq] at h ⊢
  exact lt_of_le_of_lt (h.trans (add_le_add h' (hb θ))) (by linarith only [ht])

theorem Transported.End.evolution {v : Trace x j l} {u : Transported v} {c : ℂ}
    (h : u.End L c) (hL : L = atBot ∨ L = atTop) :
    TendstoUniformlyOn (fun t w => evolve v u.G u.d t (2*π*w))
      (fun _ => (0:ℂ)) L (Icc (0:ℝ) 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hs : 0 < ε/3 := by positivity
  have hc : 0 < ‖c‖+1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.G _ hs,
    Metric.tendstoUniformlyOn_iff.mp h.d _ hs, h.d_bounded,
    Metric.tendstoUniformly_iff.mp (v.velocity_end hL) _ (div_pos hs hc)]
    with t hg hd hb hv w hw
  let y := 2*π*w
  let z := c*phaseFactor (-1) y
  have h₁ : ‖u.G t y-z‖ < ε/3 := by rw [← dist_eq_norm,dist_comm]; exact hg w hw
  have h₂ : ‖-Complex.I*(u.d t y-(-Complex.I*z))‖ < ε/3 := by
    rw [norm_mul,norm_neg,Complex.norm_I,one_mul,← dist_eq_norm,dist_comm]
    exact hd w hw
  have h₃ : ‖(v.v t y:ℂ)*u.d t y‖ < ε/3 := by
    have h' := hv y
    rw [Real.dist_eq,zero_sub,abs_neg] at h'
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hb w hw) (abs_nonneg _)).trans_lt ((lt_div_iff₀ hc).mp h')
  rw [dist_zero_left,show evolve v u.G u.d t (2*π*w) =
      (u.G t y-z)+(-Complex.I*(u.d t y-(-Complex.I*z)))+(v.v t y:ℂ)*u.d t y from by
    change u.G t y+((v.v t y:ℂ)-Complex.I)*u.d t y = _
    linear_combination z * Complex.I_sq]
  refine (norm_add_le _ _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add_left (norm_add_le _ _) _) ?_
  linarith only [h₁,h₂,h₃]

end
end HeunSpectralTrees.Finite.High
