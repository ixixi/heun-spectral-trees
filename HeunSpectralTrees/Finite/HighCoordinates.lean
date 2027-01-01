module

public import HeunSpectralTrees.Finite.HighHolomorphic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! # Continuous first derivatives of the time and angular changes of variable -/

namespace HeunSpectralTrees.Finite.High

open Real Set Velocity

noncomputable section

variable {k : ℕ} (x : Sectors k) (e : Equiv.Perm (Fin (k+1)))

private theorem smooth_one {f d : ℝ → ℝ} (h : ∀ t, HasDerivAt f (d t) t)
    (hd : Continuous d) : ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_deriv,show deriv f = d from funext fun t => (h t).deriv]
  exact ⟨fun t => (h t).differentiableAt,hd⟩

theorem Sectors.smooth_s : ContDiff ℝ 1 x.s :=
  smooth_one x.ds ((continuous_iff_continuousAt.mpr fun t => (x.ds t).continuousAt).mul
    (show Continuous x.p from continuous_iff_continuousAt.mpr fun t => (x.dp t).continuousAt))

theorem Sectors.smooth_ρ (j : Fin (k+1)) : ContDiff ℝ 1 (x.ρ j) := by
  have hρ : Continuous (x.ρ j) := continuous_iff_continuousAt.mpr fun t => (x.dρ j t).continuousAt
  have hp : Continuous x.p := continuous_iff_continuousAt.mpr fun t => (x.dp t).continuousAt
  exact smooth_one (x.dρ j) ((continuous_const.sub ((hρ.div_const _).pow _)).mul
    (x.smooth_s.continuous.mul hp))

theorem Sectors.smooth_p : ContDiff ℝ 1 x.p := by
  unfold p meanSpeed
  apply ContDiff.div_const
  exact ContDiff.sum fun j _ => (x.smooth_ρ j).div x.smooth_s fun t => (x.hs t).ne'

theorem Radii.smooth_coordinate (r : Radii k) (j : Fin (k+1)) :
    ContDiff ℝ 1 (fun t => r.coordinate j (r.sectors.clock.s t)) := by
  let y := r.sectors.clock
  have hd (t : ℝ) := (r.dcoordinate_clock j t).comp t (y.ds t)
  exact smooth_one hd (((y.smooth_ρ j).continuous.inv₀ fun t => (y.hρ j t).ne').mul
    (y.smooth_s.continuous.mul y.smooth_p.continuous))

theorem smooth_lengths (i : Fin (k+1)) : ContDiff ℝ 1 (fun t => lengths x e t i) := by
  unfold lengths Phase.width Sectors.u
  exact contDiff_const.mul (((x.smooth_ρ (e i)).div x.smooth_s fun t => (x.hs t).ne').div
    (contDiff_const.mul x.smooth_p) fun t => (mul_pos x.hkR (x.hp t)).ne')

theorem smooth_cut (i : Fin (k+1)) : ContDiff ℝ 1 (fun t => cut (lengths x e t) i) :=
  ContDiff.sum fun j _ => smooth_lengths x e j

def angleInv (i : Fin (k+1)) (p : ℝ × ℝ) :=
  (2*π/k)*((p.2-cut (lengths x e p.1) i)/lengths x e p.1 i)

theorem smooth_angleInv (i : Fin (k+1)) : ContDiff ℝ 1 (angleInv x e i) :=
  contDiff_const.mul ((contDiff_snd.sub ((smooth_cut x e i).comp contDiff_fst)).div
    ((smooth_lengths x e i).comp contDiff_fst) fun p => (lengths_pos x e p.1 i).ne')

theorem angleInv_theta (i : Fin (k+1)) (t φ : ℝ) :
    angleInv x e i (t,theta x e i φ t) = φ := by
  have hp := lengths_pos x e t i
  have hk := x.hkR
  simp only [angleInv,theta,position,add_sub_cancel_left]
  field_simp

theorem theta_angleInv (i : Fin (k+1)) (p : ℝ × ℝ) :
    theta x e i (angleInv x e i p) p.1 = p.2 := by
  have hp := lengths_pos x e p.1 i
  have hk := x.hkR
  unfold theta position angleInv
  field_simp
  ring

end
end HeunSpectralTrees.Finite.High
