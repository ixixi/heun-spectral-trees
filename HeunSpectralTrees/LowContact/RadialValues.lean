module

public import HeunSpectralTrees.LowContact.RadialTrack
public import HeunSpectralTrees.LowContact.EtaMoment
public import HeunSpectralTrees.Finite.LowRays

@[expose] public section

/-! # Primitive and reciprocal moments of the radial cut -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ}

def radialMoment (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (n : ℕ) :=
  Complex.exp (Q i / (k:ℂ)) * ∫ t in Ioo (0:ℝ) 1,
    ((t:ℂ)*Complex.exp (Q i))^(n+1) * LowRadial.kernel i Q t

def radialArm (hk : 1 < k) (hQ : Good Q) (i : Fin (k+1)) : Arm :=
  arm (radial_track hk hQ i)

theorem radial_moment (hk : 1 < k) (hQ : Good Q) (i : Fin (k+1)) (n : ℕ) :
    (radialArm hk hQ i).moment n = scalar Q * radialMoment Q i n := by
  rw [Arm.moment,Arm.eval,radialMoment,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [radialArm,arm,radialArc,tips,pow_succ]
  ring

theorem radial_weight (hk : 1 < k) (hQ : Good Q) (i : Fin (k+1))
    (t : ℝ) (ht : t ∈ core) :
    (radialArm hk hQ i).weight t / (radialArm hk hQ i).curve t =
      scalar Q * Complex.exp (Q i / (k:ℂ)) * LowRadial.kernel i Q t := by
  simp only [radialArm,arm,radialArc]
  have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hx := tips_ne Q i
  field_simp

theorem radial_integrable (hk : 1 < k) (hQ : Good Q) (i : Fin (k+1)) :
    HasEta (radialArm hk hQ i) := by
  have hi : IntegrableOn
      (fun t => scalar Q * Complex.exp (Q i/(k:ℂ)) * LowRadial.kernel i Q t) core :=
    Integrable.const_mul (kernel_integrableOn hk i hQ) _
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (radial_weight hk hQ i t ht).symm

theorem radial_eta (hk : 1 < k) (hQ : Good Q) (i : Fin (k+1)) :
    eta (radialArm hk hQ i) =
      scalar Q * phase k (2*i.val) * periods Q i := by
  rw [eta,setIntegral_congr_fun measurableSet_Ioo (radial_weight hk hQ i),
    integral_const_mul,periods,radialFactor]
  rw [← mul_assoc,← mul_assoc,mul_assoc (scalar Q) (phase k _),← phase_add,
    add_neg_cancel,phase_zero,mul_one]

end Broken
end HeunSpectralTrees.LowContact.Motion
