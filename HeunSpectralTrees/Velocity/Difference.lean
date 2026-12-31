module
public import HeunSpectralTrees.Velocity.Product
public import HeunSpectralTrees.Velocity.Dominated
import Mathlib.Tactic.Ring

/-! An exact identity for the angular mean of the difference quotient. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity
open MeasureTheory Filter Set Real Topology

variable {f fθ ft g gθ gt : ℝ → ℝ → ℝ}

def quotient (f : ℝ → ℝ → ℝ) (t s w : ℝ) := slope (fun u => f u (2*π*w)) t s

def diff (f fθ g gθ : ℝ → ℝ → ℝ) (t s w : ℝ) :=
  fθ s (2*π*w)*quotient g t s w - quotient f t s w*gθ t (2*π*w)

theorem diffInt (hf : Regular f fθ ft) (hg : Regular g gθ gt) (t s : ℝ) :
    Integrable (diff f fθ g gθ t s) turn := by
  obtain ⟨_,hB⟩ := angle_bdd hf s
  obtain ⟨_,hC⟩ := angle_bdd hg t
  exact ((time_quotient hg s t).bdd_mul (angle_meas hf s) hB).sub
    ((time_quotient hf s t).mul_bdd (angle_meas hg t) hC)

theorem slope_parts (hf : Regular f fθ ft) (hg : Regular g gθ gt) (t s : ℝ) :
    (∫ w, diff f fθ g gθ t s w ∂turn) =
      slope (fun u => ∫ w, fθ u (2*π*w)*g u (2*π*w) ∂turn) t s := by
  have hi (a b : ℝ) : Integrable (fun w => fθ a (2*π*w)*g b (2*π*w)) turn :=
    int_angle.mp ((angleInt hf a).mul_continuousOn (cont hg b).continuousOn)
  have hj (a b : ℝ) : Integrable (fun w => f a (2*π*w)*gθ b (2*π*w)) turn :=
    int_angle.mp ((angleInt hg b).continuousOn_mul (cont hf a).continuousOn)
  have e : diff f fθ g gθ t s = fun w =>
      ((fθ s (2*π*w)*g s (2*π*w) - fθ s (2*π*w)*g t (2*π*w)) -
      (f s (2*π*w)*gθ t (2*π*w) - f t (2*π*w)*gθ t (2*π*w))) / (s-t) := by
    funext w
    unfold diff quotient
    simp_rw [slope_def_field]
    ring
  rw [e,integral_div,integral_sub ((hi s s).sub' (hi s t)) ((hj s t).sub' (hj t t)),
    integral_sub (hi s s) (hi s t),integral_sub (hj s t) (hj t t),
    parts hf hg s t,slope_def_field,parts hf hg t t]
  ring

theorem diff_limit (hf : Regular f fθ ft) (hg : Regular g gθ gt) (t : ℝ) :
    ∀ᵐ w ∂turn, Tendsto (fun s => diff f fθ g gθ t s w) (𝓝[≠] t)
      (𝓝 (fθ t (2*π*w)*gt t (2*π*w) - ft t (2*π*w)*gθ t (2*π*w))) := by
  filter_upwards [hf.ae t,hg.ae t] with w hf' hg'
  exact ((hf'.2.2.tendsto.mono_left nhdsWithin_le_nhds).mul
    (hasDerivAt_iff_tendsto_slope.mp hg'.2.1)).sub
      ((hasDerivAt_iff_tendsto_slope.mp hf'.2.1).mul tendsto_const_nhds)

end HeunSpectralTrees.Velocity
