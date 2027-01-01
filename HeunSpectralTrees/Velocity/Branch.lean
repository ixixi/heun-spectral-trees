module

public import HeunSpectralTrees.Velocity.Lift

@[expose] public section

/-! # The two logarithmic derivatives in unwrapped coordinates -/

namespace HeunSpectralTrees.Velocity
open Complex Real Set Filter Topology Finite.High MeasureTheory
noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}

/-- A logarithm of the transported field before removing its winding. -/
structure Branch (u : Transported v) where
  W : ℝ → ℝ → ℂ
  continuous : Continuous (Function.uncurry W)
  eq : ∀ t y, Complex.exp (W t y) = u.G t y

theorem branch_exists (u : Transported v) (hn : ∀ t y, u.G t y ≠ 0) : Nonempty (Branch u) := by
  obtain ⟨W,hc,he⟩ := log_lift u.continuous (fun z => hn z.1 z.2)
  exact ⟨⟨Function.curry W,hc,fun t y => he (t,y)⟩⟩

variable {u : Transported v} (a : Branch u)

include a in
theorem field_ne (t y : ℝ) : u.G t y ≠ 0 := by
  rw [← a.eq]
  exact exp_ne_zero _

def disp (t y : ℝ) := -(a.W t y) - (y:ℂ)*I

def angleRate (u : Transported v) (t y : ℝ) := -(u.d t y/u.G t y) - I

def timeRate (u : Transported v) (t y : ℝ) := -(evolve v u.G u.d t y/u.G t y)

theorem disp_cont : Continuous (Function.uncurry (disp a)) := by
  exact a.continuous.neg.sub (Complex.continuous_ofReal.comp continuous_snd |>.mul continuous_const)

theorem disp_norm (t y : ℝ) : ‖u.G t y‖ = Real.exp (-(disp a t y).re) := by
  rw [← a.eq,Complex.norm_exp]
  simp [disp]

theorem disp_dθ (t : ℝ) : ∀ᵐ w ∂turn, HasDerivAt (disp a t) (angleRate u t (2*π*w)) (2*π*w) := by
  filter_upwards [u.re.ae t,u.im.ae t] with w hr hi
  have h : HasDerivAt (u.G t) (u.d t (2*π*w)) (2*π*w) := by
    simpa only [Complex.re_add_im] using hr.1.ofReal_comp.fun_add (hi.1.ofReal_comp.mul_const I)
  have hc : Continuous (a.W t) := a.continuous.comp (continuous_const.prodMk continuous_id')
  have ht := dlog hc (a.eq t) h
  simpa [angleRate,disp] using! ht.neg.fun_sub ((hasDerivAt_id' (2*π*w)).ofReal_comp.mul_const I)

theorem disp_dt (t : ℝ) : ∀ᵐ w ∂turn, HasDerivAt (fun s => disp a s (2*π*w))
    (timeRate u t (2*π*w)) t := by
  filter_upwards [u.dt t] with w hw
  have hc : Continuous (fun s => a.W s (2*π*w)) :=
    a.continuous.comp (continuous_id'.prodMk continuous_const)
  exact (dlog hc (fun s => a.eq s _) hw).neg.sub_const _

include a in
theorem angleRate_cont (t : ℝ) : ∀ᵐ w ∂turn, ContinuousAt (fun s => angleRate u s (2*π*w)) t := by
  filter_upwards [u.re.ae t,u.im.ae t] with w hr hi
  have h : ContinuousAt (fun s => u.d s (2*π*w)) t := by
    simpa only [ContinuousAt,Complex.re_add_im] using
      hr.2.2.ofReal.add (hi.2.2.ofReal.mul (continuousAt_const (y := I)))
  have hc : Continuous (fun s => u.G s (2*π*w)) :=
    u.continuous.comp (continuous_id'.prodMk continuous_const)
  exact (h.div hc.continuousAt (field_ne a _ _)).neg.sub continuousAt_const

end
end HeunSpectralTrees.Velocity
