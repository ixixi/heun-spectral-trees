module

public import HeunSpectralTrees.Selection.GlueSector
public import HeunSpectralTrees.Selection.GlueRoot
import Mathlib.Tactic.Ring

/-!
# Development from the unique tip on the ramified plane
-/

@[expose] public noncomputable section

open Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {U : Set ℂ} {a : ℂ} {B P : ℂ → ℂ}

def tipDifferential (k : ℕ) (a : ℂ) (B : ℂ → ℂ) (u : ℂ) :=
  (k:ℂ) * u^(k-2) * B (tipLift k a u)

def TipDevelopment (k : ℕ) (a : ℂ) (B P : ℂ → ℂ) (U : Set ℂ) : Prop :=
  P 0 = 0 ∧ ∀ u ∈ tipLift k a ⁻¹' U, HasDerivAt P (tipDifferential k a B u) u

theorem tipLift_analytic (k : ℕ) (a z : ℂ) : AnalyticAt ℂ (tipLift k a) z :=
  analyticAt_const.add (analyticAt_id.pow _)

theorem develop_tip (hk : 0 < k) (hu : IsOpen U) (hn : NoHoles U)
    (ha : a ∈ U) (hb : AnalyticOnNhd ℂ B U) :
    ∃ P, TipDevelopment k a B P U := by
  have h : AnalyticOnNhd ℂ (tipDifferential k a B) (tipLift k a ⁻¹' U) :=
    fun u h ↦ (analyticAt_const.mul (analyticAt_id.pow _)).mul
      ((hb _ h).comp (tipLift_analytic k a u))
  exact (primitive_no_holes (hu.preimage (tipLift_continuous _ _))
    (tipLift_no_holes hk hn ha) h).with_val_at 0 0

theorem TipDevelopment.analytic (h : TipDevelopment k a B P U) (hu : IsOpen U) :
    AnalyticOnNhd ℂ P (tipLift k a ⁻¹' U) :=
  DifferentiableOn.analyticOnNhd (fun u h' ↦ (h.2 u h').differentiableAt.differentiableWithinAt)
    (hu.preimage (tipLift_continuous _ _))

theorem TipDevelopment.rotate (h : TipDevelopment k a B P U)
    (hk : 2 ≤ k) (hu : IsOpen U) (hc : IsPreconnected U) (ha : a ∈ U)
    {c : ℂ} (he : c^k = 1) (u : ℂ) (hx : tipLift k a u ∈ U) :
    c * P (c*u) = P u := by
  let V := tipLift k a ⁻¹' U
  let F := fun v ↦ c * P (c*v) - P v
  have hd (v : ℂ) (hv : v ∈ V) : HasDerivAt F 0 v := by
    have he' : tipLift k a (c*v) = tipLift k a v := by
      rw [tipLift,tipLift,mul_pow,he,one_mul]
    have hv' : c*v ∈ V := show tipLift k a _ ∈ U by rwa [he']
    have hg : HasDerivAt (fun z ↦ c*z) c v := by simpa using (hasDerivAt_id' v).const_mul c
    have hh := ((h.2 _ hv').comp v hg).const_mul c |>.sub (h.2 v hv)
    have he'' : c^(k-2)*c^2 = 1 := by rw [← pow_add,Nat.sub_add_cancel hk,he]
    have hzero : c * (tipDifferential k a B (c*v)*c) - tipDifferential k a B v = 0 := by
      simp only [tipDifferential,mul_pow,he']
      calc
        _ = (c^(k-2)*c^2 - 1) * ((k:ℂ)*v^(k-2)*B (tipLift k a v)) := by ring
        _ = 0 := by rw [he'',sub_self,zero_mul]
    rw [hzero] at hh
    exact hh
  have hv : (0:ℂ) ∈ V := by simpa [V,tipLift,zero_pow (show k ≠ 0 by omega)] using ha
  have hh := (hu.preimage (tipLift_continuous k a)).is_const_of_deriv_eq_zero
    (tipLift_preconnected (by omega : 0 < k) hu hc ha)
    (show DifferentiableOn ℂ F V from fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hd z hz).deriv) hx hv
  simpa [F,h.1,sub_eq_zero] using hh

end HeunSpectralTrees.Selection
