module

public import HeunSpectralTrees.Selection.RankInitial
public import HeunSpectralTrees.Selection.RankWindow
import Mathlib.Tactic.LinearCombination

/-!
# A first variation formula for every continued sample
-/

@[expose] public section

open Polynomial Filter Topology Set MeasureTheory
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {s : ℝ} {γ : ℝ → ℂ}
    {g : Marked k → ℂ}

theorem sample_variation (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0)
    (hs : SampleHistory p γ s g) (v : Marked k) :
    (k:ℂ) * (fderiv ℂ g p v / deriv γ s) = -(∫ r in (0:ℝ)..s, fieldVariation p v (γ r)) := by
  induction hs with
  | initial hs hg hbase hzero hu he =>
    exact initial_variation hγ hk hm ht hs hg hbase hzero hu he v
  | @step x y f g U before hx hxy hf hbase hg hnext hu he ih =>
    obtain ⟨hn,hv,hi⟩ := regular_variation hγ hk hm ht hx hxy hu v
    have h₁ := speed_chain hf hbase (hu x (left_mem_Icc.mpr hxy)).self_of_nhds.1 hn v
    have h₂ := speed_chain hg hnext (hu y (right_mem_Icc.mpr hxy)).self_of_nhds.1
      (hv.trans_ne hn) v
    have hv' := (marked_line p v).continuousAt.tendsto
    rw [zero_smul,add_zero] at hv'
    have hh := (h₂.sub h₁).unique ((hasDerivAt_const (0:ℂ)
      (U (p,γ y) - U (p,γ x))).congr_of_eventuallyEq (hv'.eventually he))
    rw [hv,← mul_sub] at hh
    have h := (mul_eq_zero.mp hh).resolve_left hn
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (variation_interval hγ hk hm ht v le_rfl hx.le) (variation_interval hγ hk hm ht v hx.le hxy),
      hi]
    linear_combination (k:ℂ)*h + ih

end HeunSpectralTrees.Selection
