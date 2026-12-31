module

public import HeunSpectralTrees.Geometry.InnerEnd
public import HeunSpectralTrees.Geometry.InnerArguments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The phase of a minimizing ray in the upper or lower half-plane -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology Real

variable {k m : ℕ} {γ : ℝ → ℂ} {s : ℝ}

def innerAngle (k m : ℕ) (γ : ℝ → ℂ) (s : ℝ) : ℝ :=
  coneExponent k * (γ s-1).arg - ((m:ℝ)/k)*(γ s).arg

theorem innerAngle_continuous (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) :
    ContinuousOn (innerAngle k m γ) (Ioi 0) := by
  obtain ⟨ha,hb,_⟩ := inner_arguments hk hm hm' hγ
  exact (continuousOn_const.mul ha).sub (continuousOn_const.mul hb)

theorem inner_ratio_ne (hk : 0 < k) (hm : m < k)
    (hγ : IsGeodesicRay k (X^m) 1 γ) (hs : 0 < s) :
    departureRatio 1 γ s ≠ 0 := by
  have hQ : (X:Polynomial ℂ)^m ≠ 0 := pow_ne_zero _ X_ne_zero
  have hM := inner_multiplicity hm
  exact div_ne_zero (sub_ne_zero.mpr (hγ.regular hk hQ hM hs).1)
    (hγ.velocity_ne_zero hk hQ hM hs)

theorem inner_angle_power (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) {c : ℂ}
    (hc : ‖c‖ = 1) (he : (γ s-1)*deriv γ s ^ k = γ s ^ m * c) (hs : 0 < s) :
    (phase (innerAngle k m γ s) / unitDirection (departureRatio 1 γ s)) ^ k = c := by
  have hz := inner_nonzero hk hm hm' hγ hs
  have ht := Complex.slitPlane_ne_zero (inner_slit hk hm hm' hγ s hs).2
  have h₁ : (k:ℝ)*innerAngle k m γ s =
      ((k+1:ℕ):ℝ)*(γ s-1).arg - (m:ℝ)*(γ s).arg := by
    unfold innerAngle coneExponent
    push_cast
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have h₂ : (γ s-1)^(k+1) / γ s^m / departureRatio 1 γ s ^ k = c := by
    rw [departureRatio,div_pow,pow_succ']
    have hz' := pow_ne_zero m hz
    have ht' := pow_ne_zero k ht
    rw [div_div_eq_mul_div,show ((γ s-1)*(γ s-1)^k / γ s^m) * deriv γ s ^ k =
      c * (γ s-1)^k by rw [div_mul_eq_mul_div,mul_right_comm,he]; field_simp]
    exact mul_div_cancel_right₀ _ ht'
  rw [div_pow,← phase_nat_mul,h₁,phase_sub,phase_nat_mul,phase_nat_mul,phase_arg ht,phase_arg hz,
    ← unitDirection_pow,← unitDirection_pow,← unitDirection_pow,
    ← unitDirection_quotient,← unitDirection_quotient,h₂,unitDirection,hc,Complex.ofReal_one,div_one]

theorem inner_phase (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ s > 0,
      phase (innerAngle k m γ s) = u * unitDirection (departureRatio 1 γ s) := by
  let V := fun s => phase (innerAngle k m γ s) / unitDirection (departureRatio 1 γ s)
  have hQ : (X:Polynomial ℂ)^m ≠ 0 := pow_ne_zero _ X_ne_zero
  have hM := inner_multiplicity hm
  obtain ⟨c,hc,he⟩ := hγ.constant_phase hk hQ hM
  have hn (s : ℝ) (hs : 0 < s) : unitDirection (departureRatio 1 γ s) ≠ 0 :=
    div_ne_zero (inner_ratio_ne hk hm hγ hs)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (inner_ratio_ne hk hm hγ hs)))
  have hd : ContinuousOn (fun s => unitDirection (departureRatio 1 γ s)) (Ioi 0) := by
    intro s hs
    exact unitDirection_tendsto ((hγ.ratio_deriv hk hQ hM hs).continuousAt.continuousWithinAt)
      (inner_ratio_ne hk hm hγ hs)
  have hv : ContinuousOn V (Ioi 0) :=
    (continuous_phase.comp_continuousOn (innerAngle_continuous hk hm hm' hγ)).div hd hn
  have hpow (s : ℝ) (hs : 0 < s) : V s ^ k = c := by
    have h₁ := he s hs
    rw [eval_pow,eval_X] at h₁
    exact inner_angle_power hk hm hm' hγ hc h₁ hs
  have hf : (V '' Ioi 0).Finite := by
    apply (nthRootsFinset k c).finite_toSet.subset
    rintro _ ⟨s,hs,rfl⟩
    exact (mem_nthRootsFinset hk _).mpr (hpow s hs)
  have hu : (V '' Ioi 0).Subsingleton := Set.not_nontrivial_iff.mp fun h =>
    (isPreconnected_Ioi.image V hv).infinite_of_nontrivial h hf
  refine ⟨V 1,?_,fun s hs => (div_eq_iff (hn s hs)).mp
    (hu (mem_image_of_mem V hs) (mem_image_of_mem V zero_lt_one))⟩
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp
  rw [← norm_pow,hpow 1 zero_lt_one,hc,one_pow]

end HeunSpectralTrees.Geometry
