module

public import HeunSpectralTrees.Selection.RankEndVariation
public import HeunSpectralTrees.Selection.RankEndChain
public import HeunSpectralTrees.Geometry.LocalAction
import Mathlib.Tactic.Ring

/-!
# Differential of each actual local action, including the moving mark
-/

@[expose] public section

open Polynomial Filter Topology Set MeasureTheory
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {P : Marked k × ℂ → ℂ}

theorem action_variation (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0) (h₀ : ∀ q, P (q,0) = 0)
    (hp : ∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ P q ∧
      HasDerivAt (fun w ↦ P (q.1,w))
        (dslope (endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2) :
    ∀ᶠ s in atTop, ∀ F, ActionAt p γ P s F → ∀ v : Marked k,
      fderiv ℂ F p v = (k:ℂ)⁻¹ *
        (v.2 * rayMoment γ p.2 - ∑ j, v.1 j * rayMoment γ (p.1 j)) := by
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  have h := tendsto_const_nhds (x := p) |>.prodMk_nhds (hγ.inverse_limit hk hd hQ hm)
  filter_upwards [h.eventually hp,end_shift_integral hγ hk hm ht h₀ hp,
    hγ.end_velocity hk hd hQ hm,(hγ.escape hk hd hQ hm).eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 0] with s hs he hv hn hs' F hF v
  obtain ⟨g,L,hh,hL,hdef⟩ := hF.2.2.2
  have hh' : AnalyticAt ℂ g p ∧ g p = γ s := by
    cases hh with
    | initial _ hg hg' => exact ⟨hg,hg'⟩
    | step _ _ _ _ _ hg hg' => exact ⟨hg,hg'⟩
  have hchain := end_log_chain hh'.1 (hh'.2.trans_ne (norm_pos_iff.mp hn))
    (P := P) (by rw [hh'.2]; exact hs.1) (by rw [hh'.2]; exact hs.2) hL hF.1 hdef v
  have hvel := hv.1.deriv
  have hdiff : endDifferential k (rootPolynomial p.1) p.2 (γ s) = (deriv γ s)⁻¹ := by
    rw [hvel,inv_inv]
  have hhist := sample_variation hγ hk hm ht hh v
  obtain ⟨hi,hi'⟩ := variation_integral hγ hk hm ht v
  rw [← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hs')),
    he v] at hi'
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [hchain,hh'.2,hdiff,mul_comm (deriv γ s)⁻¹,← div_eq_mul_inv]
  apply mul_left_cancel₀ hk'
  rw [mul_inv_cancel_left₀ hk',mul_sub,hhist,
    show ∀ x y : ℂ, -x - y = -(x+y) from fun x y ↦ by ring,hi',neg_sub]

end HeunSpectralTrees.Selection
