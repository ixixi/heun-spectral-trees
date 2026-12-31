module
public import HeunSpectralTrees.Velocity.Jacobian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The logarithmic displacement identities at a fixed time -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity
open MeasureTheory Filter Set Real Topology

def energy (a b : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ w in (0:ℝ)..1, (a t (2*π*w))^2 + (b t (2*π*w))^2

def cross (v a : ℝ → ℝ → ℝ) (t : ℝ) := ∫ w in (0:ℝ)..1, v t (2*π*w)*a t (2*π*w)

variable {f a ft g b gt v : ℝ → ℝ → ℝ}

theorem angleSq (hf : Regular f a ft) (t : ℝ) :
    IntervalIntegrable (fun w => (a t (2*π*w))^2) volume 0 1 := by
  simp_rw [sq]
  obtain ⟨_,hb⟩ := angle_bdd hf t
  exact int_angle.mpr ((int_angle.mp (angleInt hf t)).mul_bdd (angle_meas hf t) hb)

theorem energyInt (hf : Regular f a ft) (hg : Regular g b gt) (t : ℝ) :
    IntervalIntegrable (fun w => (a t (2*π*w))^2 + (b t (2*π*w))^2) volume 0 1 :=
  (angleSq hf t).add (angleSq hg t)

theorem crossInt (hf : Regular f a ft) {t : ℝ} (hv : Continuous (v t)) :
    IntervalIntegrable (fun w => v t (2*π*w)*a t (2*π*w)) volume 0 1 :=
  (angleInt hf t).continuousOn_mul (hv.comp (continuous_const.mul continuous_id')).continuousOn

theorem energy_nonneg (a b : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ energy a b t :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Both transport equations hold off the seams. -/
def equations (f₁ f₂ a b v : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∀ᵐ w ∂turn,
    f₁ t (2*π*w) = v t (2*π*w)*a t (2*π*w)+b t (2*π*w) ∧
    f₂ t (2*π*w) = v t (2*π*w)*(1+b t (2*π*w))-a t (2*π*w)

theorem displacement_mean (hf : Regular f a ft) (hg : Regular g b gt)
    {t : ℝ} (hv : Continuous (v t)) (he : equations ft gt a b v t) :
    HasDerivAt (fun u => ∫ w in (0:ℝ)..1, f u (2*π*w)) (cross v a t) t := by
  have h : (∫ w in (0:ℝ)..1, ft t (2*π*w)) = cross v a t := by
    have h₀ : (∫ w in (0:ℝ)..1, v t (2*π*w)*a t (2*π*w)+b t (2*π*w)) = cross v a t := by
      rw [intervalIntegral.integral_add (crossInt hf hv) (angleInt hg t),angle_zero hg t,add_zero]
      rfl
    rw [← h₀,mean_turn,mean_turn]
    exact integral_congr_ae (he.mono fun _ h' => h'.1)
  rw [← h]
  exact (dmean hf t).2

theorem displacement_area (hf : Regular f a ft) (hg : Regular g b gt)
    {t : ℝ} (hv : Continuous (v t)) (he : equations ft gt a b v t) :
    HasDerivAt (fun u => ∫ w in (0:ℝ)..1, a u (2*π*w)*g u (2*π*w))
      (cross v a t-energy a b t) t := by
  have h := jacobian hf hg t
  unfold cross energy
  rw [← intervalIntegral.integral_sub (crossInt hf hv) (energyInt hf hg t)]
  convert h using 1
  rw [mean_turn,mean_turn]
  apply integral_congr_ae
  filter_upwards [he] with w hw
  rw [hw.1,hw.2]
  ring

end HeunSpectralTrees.Velocity
