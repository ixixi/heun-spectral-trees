module

public import HeunSpectralTrees.Geometry.Subarc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds

/-! # Cancellation at a simple moving root in the path metric -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open MeasureTheory Set Filter Polynomial Geometry
open scoped Interval Topology

variable {k : ℕ} {P : ℂ[X]} {u t z : ℂ} {v : ℝ → ℂ} {L : ℝ}

theorem velocity_zero_at_level (hv : IntervalIntegrable v volume 0 L) (z t : ℂ) :
    ∀ᵐ x : ℝ, x ∈ Ι 0 L → position z v x = t → v x = 0 := by
  let S := {x | position z v x = t}
  have ha : ∀ᵐ x : ℝ, x ∉ {x ∈ S | 𝓝[S ∩ Ioi x] x = ⊥} :=
    (countable_setOfPred_isolated_right_within (s := S)).ae_notMem volume
  filter_upwards [ha,hv.ae_hasDerivAt_integral] with x hx hdx hI h
  have hn : NeBot (𝓝[S ∩ Ioi x] x) := ⟨fun hh => hx ⟨h,hh⟩⟩
  have hd : HasDerivAt (position z v) (v x) x :=
    (hdx (uIoc_subset_uIcc hI) 0 left_mem_uIcc).const_add z
  have hf := hd.tendsto_slope.mono_left
    ((nhdsWithin_mono x (inter_subset_right (s := S) (t := Ioi x))).trans
      (nhdsGT_le_nhdsNE x))
  apply tendsto_nhds_unique hf
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp [slope,h,show position z v y = t from hy.1]

def moving (P : ℂ[X]) (t : ℂ) : ℂ[X] := (X-C t)*P

theorem cancel_density (k : ℕ) (P : ℂ[X]) (hz : z ≠ t) :
    density k (moving P t) t z = ‖(P.eval z)⁻¹‖ ^ (1/(k:ℝ)) := by
  simp [density,moving,div_eq_mul_inv,← mul_assoc]
  rw [mul_right_comm,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)),one_mul]

theorem cancel_costs (k : ℕ) (P : ℂ[X]) (t u z : ℂ) (S : Set ℂ) :
    pathCosts k (moving P t) t z S ⊆ pathCosts k (moving P u) u z S := by
  rintro r ⟨L,v,hL,hv,he,hi,rfl⟩
  have hh : ∀ᵐ x, x ∈ Ι 0 L →
      speed k (moving P t) t z v x = speed k (moving P u) u z v x := by
    filter_upwards [velocity_zero_at_level hv z t,velocity_zero_at_level hv z u]
      with x ht hu hx
    by_cases h : v x = 0
    · simp [speed,h]
    rw [speed,speed,cancel_density k P (mt (ht hx) h),cancel_density k P (mt (hu hx) h)]
  exact ⟨L,v,hL,hv,he,hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hh),
    intervalIntegral.integral_congr_ae hh⟩

theorem cancel_distance (k : ℕ) (P : ℂ[X]) (t u z : ℂ) (S : Set ℂ) :
    distanceTo k (moving P t) t z S = distanceTo k (moving P u) u z S := by
  exact congrArg sInf (Subset.antisymm (cancel_costs k P t u z S) (cancel_costs k P u t z S))

end HeunSpectralTrees.Planar
