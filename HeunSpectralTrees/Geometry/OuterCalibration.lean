module

public import HeunSpectralTrees.Geometry.AnnularCoordinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Calibration on the rays after cancellation -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ z b : ℂ} {γ : ℝ → ℂ}
    {θ α ρ r s : ℝ} {V R : AnnularPair → ℂ} {ι : Type*} {l : Filter ι} {u : ι → ℂ}


theorem unitDirection_phase (θ : ℝ) : unitDirection (phase θ) = phase θ := by
  rw [unitDirection,phase_one,Complex.ofReal_one,div_one]

theorem unitDirection_positive (hr : 0 < r) : unitDirection (r:ℂ) = 1 := by
  rw [unitDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    div_self (Complex.ofReal_ne_zero.mpr hr.ne')]

theorem outerRate_direction {v : ℂ} (hp : P.eval ξ ≠ 0) (hz : z ≠ 0)
    (h : rayLog θ z = (Real.log ‖z‖:ℂ) + (rayArg θ z:ℂ)*Complex.I) :
    unitDirection (outerRate k m P ξ θ 0 z * v) =
      phase (collisionExponent k m * rayArg θ z) / phase (collisionExponent k m * θ) *
        unitDirection (collisionUnit k P ξ z) * (unitDirection v / unitDirection z) := by
  have h₁ : 0 < ‖P.eval ξ‖ ^ (1/(k:ℝ)) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _
  have h₂ : 0 < ‖z‖ ^ collisionExponent k m :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _
  rw [outerRate,zero_div,binomialRoot_one,mul_one,branchScale,h,
    polar_exponential (norm_pos_iff.mpr hz),← Complex.ofReal_inv,
    show ∀ a b c d : ℂ, a * (b*c*z⁻¹) * d = a*(b*c)*(d/z) from fun _ _ _ _ => by
      rw [div_eq_mul_inv]; ring]
  simp only [unitDirection_mul,unitDirection_quotient,unitDirection_phase,
    unitDirection_positive h₂,unitDirection_positive (inv_pos.mpr h₁)]
  ring

theorem IsShortestRay.outer_calibration (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hm : m < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0) (ht : initialDirection ξ γ = phase θ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), outerRate k m P ξ θ 0 (γ s-ξ) * deriv γ s = 1 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show m ≤ k+1 by omega)
  obtain ⟨hpow,hv⟩ := hγ.departure_pow hk hm hd hQ hM h hp hn.symm
  have hu := hγ.initial_direction hk hd hQ hM
  rw [ht] at hpow hv hu
  have hnz : ∀ᶠ s in 𝓝[>] (0:ℝ), γ s - ξ ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs using
      sub_ne_zero.mpr (hγ.regular hk hd hM hs).1
  have hz := hγ.tendsto_start.sub_const ξ
  rw [sub_self] at hz
  have hf := (collisionUnit_analytic k hp).continuousAt.tendsto.comp hz
  rw [collisionUnit_zero k hp] at hf
  have hg := unitDirection_tendsto hf one_ne_zero
  have hA := (continuous_phase.tendsto _).comp ((rayArg_limit hu).const_mul (collisionExponent k m))
  have hlim := ((hA.div_const (phase (collisionExponent k m * θ))).mul hg).mul
    (hv.div hu (phase_ne _))
  rw [div_self (phase_ne _),div_self (phase_ne _),
    show unitDirection 1 = 1 by simp [unitDirection],one_mul,one_mul] at hlim
  filter_upwards [eventually_one_power hk (w := 1) hlim,rayLog_limit hnz hu,
    hnz,self_mem_nhdsWithin] with s hs hlog hnz' hs'
  let v := outerRate k m P ξ θ 0 (γ s-ξ) * deriv γ s
  have hvk : v ^ k = 1 := by
    unfold v
    rw [mul_pow,outerRate_pow hk hn.symm hp h hpow _ hnz',sub_zero,add_sub_cancel]
    exact hγ.phase_eq_one hk hd hQ hM hs'
  have hvn : ‖v‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp
    rw [← norm_pow,hvk,norm_one,one_pow]
  have hvu : unitDirection v = 1 := by
    unfold v
    rw [outerRate_direction hp hnz' hlog.1]
    apply hs
    simp only [Function.comp_apply,Pi.div_apply]
    rw [← outerRate_direction hp hnz' hlog.1]
    change unitDirection v ^ k = 1
    rw [← unitDirection_pow,hvk]
    simp [unitDirection]
  rw [unitDirection,hvn,Complex.ofReal_one,div_one] at hvu
  exact hvu

end HeunSpectralTrees.Geometry
