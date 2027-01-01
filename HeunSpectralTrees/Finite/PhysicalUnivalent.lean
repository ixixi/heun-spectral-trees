module

public import HeunSpectralTrees.Finite.HighTipOrder
public import HeunSpectralTrees.Finite.HighFrames
public import HeunSpectralTrees.Geometry.CircularOrder

@[expose] public section

/-! # Nonvanishing derivative of a univalent physical chart -/

namespace HeunSpectralTrees.Finite

open High Geometry Filter Topology Set
open scoped Real

noncomputable section

theorem power_collapse {n : ℕ} (hn : 0 < n) {V : Set ℂ} (hv : V ∈ 𝓝 (0:ℂ)) :
    ¬ InjOn (fun w : ℂ => w^(n+1)) V := by
  have h : 2*argument n-0 ∈ Ioo (0:ℝ) (2*π) := by
    rw [argument,sub_zero,← mul_div_assoc]
    exact ⟨by positivity,div_lt_self Real.two_pi_pos (by
      have : (0:ℝ) < n := by exact_mod_cast hn
      linarith)⟩
  have hne : frameStep n ≠ 1 := by
    simpa [phase,frameStep] using phase_gap_ne h
  have ht : Tendsto (fun z : ℂ => frameStep n*z) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => frameStep n*z) := by fun_prop
    simpa using! (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  obtain ⟨z,hz,hz',hz₀⟩ := ((ht.eventually hv).and
    ((eventually_nhdsWithin_of_eventually_nhds hv).and self_mem_nhdsWithin)).exists
  intro hi
  have he : frameStep n*z = z := hi hz hz' (by simp only [mul_pow,frame_order,one_mul])
  exact hne (mul_right_cancel₀ (show z ≠ 0 from hz₀) (he.trans (one_mul z).symm))

theorem derivative_of_inj {A : ℂ → ℂ} {V : Set ℂ} {p : ℂ}
    (ho : IsOpen V) (ha : DifferentiableOn ℂ A V) (hi : InjOn A V) (hp : p ∈ V) :
    deriv A p ≠ 0 := by
  let f := fun z => A z - A p
  have hf : AnalyticAt ℂ f p := (ha.analyticOnNhd ho p hp).sub analyticAt_const
  have hne : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (ho.mem_nhds hp)] with z hz hz'
    exact sub_ne_zero.mpr (fun e => hz (hi hz' hp e))
  have htop : analyticOrderAt f p ≠ ⊤ := by
    intro e
    obtain ⟨_,h,h'⟩ := (hne.and ((analyticOrderAt_eq_top.mp e).filter_mono nhdsWithin_le_nhds)).exists
    exact h h'
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp htop
  have hn' : 0 < n := by
    by_contra! h
    exact ((hf.analyticOrderAt_eq_zero).mp (by simpa [Nat.eq_zero_of_le_zero h] using hn.symm))
      (sub_self _)
  obtain ⟨b,hb,hb₀,hb',he⟩ := Strip.tip_coordinate hn' hf hn.symm
  have hV : b '' {z | z ∈ V ∧ b z ^ n = f z} ∈ 𝓝 (0:ℂ) := by
    rw [← hb₀,← hb.hasStrictDerivAt.map_nhds_eq hb']
    exact image_mem_map ((eventually_mem_set.mpr (ho.mem_nhds hp)).and he)
  have hh : InjOn (fun w : ℂ => w^n) (b '' {z | z ∈ V ∧ b z ^ n = f z}) := by
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩ _ ⟨y,⟨hy,hy'⟩,rfl⟩ e
    exact congrArg b (hi hx hy (sub_left_inj.mp (hx'.symm.trans (e.trans hy'))))
  have hn₁ : n = 1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    by_contra h
    exact power_collapse (by omega : 0 < m) hV hh
  have he' : b =ᶠ[𝓝 p] f := by simpa [hn₁,EventuallyEq] using he
  have hd := ((ha.differentiableAt (ho.mem_nhds hp)).hasDerivAt.sub_const (A p)).deriv
  rw [show deriv A p = deriv f p from hd.symm,← he'.deriv_eq]
  exact hb'

end
end HeunSpectralTrees.Finite
