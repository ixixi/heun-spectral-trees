module

public import HeunSpectralTrees.Velocity.Components
public import HeunSpectralTrees.Velocity.Asymptotic
public import HeunSpectralTrees.Velocity.LogData

@[expose] public section

/-! # Supplying logarithmic displacement from the nonvanishing transported field -/

namespace HeunSpectralTrees.Velocity
open Complex Real Set Filter Topology Finite.High MeasureTheory
noncomputable section
variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}
variable {u : Transported v} (a : Branch u)

include a in
theorem rate_eq (t y : ℝ) : timeRate u t y =
    ((v.v t y:ℂ)-I)*(angleRate u t y+I)-1 := by
  unfold timeRate angleRate evolve
  rw [sub_add_cancel,add_div,div_self (field_ne a t y)]
  ring

include a in
theorem rate_equations (t : ℝ) :
    equations (fun t y => (timeRate u t y).re) (fun t y => (timeRate u t y).im)
      (fun t y => (angleRate u t y).re) (fun t y => (angleRate u t y).im) v.v t := by
  exact Eventually.of_forall fun w => by
    dsimp only
    rw [rate_eq a]
    simp [mul_re,mul_im]
    ring_nf
    exact ⟨trivial,trivial⟩

theorem disp_end {L : Filter ℝ} {c : ℂ} (hL : L = atTop ∨ L = atBot)
    (h : u.End L c) (hc : c ≠ 0) :
    LogEnd (fun t y => (disp a t y).re) (fun t y => (angleRate u t y).re)
      (fun t y => (disp a t y).im) L (-Real.log ‖c‖) := by
  refine ⟨disp_limit a h hc,rate_limit h hc,?_⟩
  obtain ⟨K,hK⟩ := end_chart a hL h hc
  refine ⟨|K.im|+π,by positivity,?_⟩
  filter_upwards [hK] with t ht w hw
  have he := congrArg Complex.im (ht w hw).1
  rw [sub_im,neg_im] at he
  have hp := abs_arg_le_pi (unwound u t (2*π*w)/c)
  rw [← log_im] at hp
  rw [show (disp a t (2*π*w)).im = -K.im -
      (Complex.log (unwound u t (2*π*w)/c)).im by linarith only [he]]
  exact (abs_sub _ _).trans (add_le_add (abs_neg _).le hp)

def liftedLog (h₀ : u.End atBot 1) {c : ℂ} (h : u.End atTop c) (hc : c ≠ 0)
    (a : Branch u) : LogBand v.v where
  f t y := (disp a t y).re
  a t y := (angleRate u t y).re
  ft t y := (timeRate u t y).re
  g t y := (disp a t y).im
  b t y := (angleRate u t y).im
  gt t y := (timeRate u t y).im
  D := -Real.log ‖c‖
  hf := disp_regular_re a h₀
  hg := disp_regular_im a h₀
  he := rate_equations a
  bot := by simpa using disp_end a (Or.inr rfl) h₀ one_ne_zero
  top := disp_end a (Or.inl rfl) h hc

theorem logBand_exists (hn : ∀ t y, u.G t y ≠ 0) (h₀ : u.End atBot 1)
    {c : ℂ} (h : u.End atTop c) (hc : c ≠ 0) :
    ∃ d : LogBand v.v, d.D = -Real.log ‖c‖ ∧ ∀ t y, ‖u.G t y‖ = Real.exp (-d.f t y) := by
  obtain ⟨a⟩ := branch_exists u hn
  exact ⟨liftedLog h₀ h hc a,rfl,disp_norm a⟩

end
end HeunSpectralTrees.Velocity
