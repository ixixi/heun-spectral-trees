module

public import HeunSpectralTrees.Geometry.Projection
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Half-plane control of every chord reaching a sufficiently early or late point -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology Real ComplexConjugate

variable {k : ℕ} {Q : Polynomial ℂ} {t a : ℂ} {γ : ℝ → ℂ} {s r : ℝ}

theorem IsShortestRay.project_mono (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hr : 0 ≤ r) (hp : ∀ x ∈ Ioo r s, 0 < (a * deriv γ x).re) :
    StrictMonoOn (fun x => (a * γ x).re) (Icc r s) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (Complex.continuous_re.comp (continuous_const.mul hγ.2.1)).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have h : HasDerivAt (fun x => (a * γ x).re) (a * deriv γ x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hγ.differentiableAt hk hd hm (hr.trans_lt hx.1)).hasDerivAt.const_mul a)
  rw [h.deriv]
  exact hp x hx

theorem project_dslope_pos (hr : r ≤ s)
    (hp : 0 < (a * deriv γ s).re) (hp' : r < s → (a * γ r).re < (a * γ s).re) :
    0 < (a * dslope γ r s).re := by
  rcases hr.eq_or_lt with he|he
  · rw [he,dslope_same]
    exact hp
  have hh := sub_pos.mpr (hp' he)
  rw [← Complex.sub_re,← mul_sub,← sub_smul_dslope γ r s,Complex.real_smul,
    mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr he.le)

theorem conj_unit_pos (ha : ‖a‖ = 1) : 0 < (conj a * a).re := by
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,ha]
  simp

theorem IsShortestRay.initial_chords (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hm : ∀ z, Q.rootMultiplicity z < k)
    (ha : ‖a‖ = 1) (h : Tendsto (fun s => unitDirection (deriv γ s)) (𝓝[>] 0) (𝓝 a)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 s, 0 < (conj a * dslope γ r s).re := by
  obtain ⟨R,hR,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (positive_projection_limit h (conj_unit_pos ha))
  filter_upwards [Ioo_mem_nhdsGT hR] with s hs
  intro r h'
  refine project_dslope_pos h'.2 (hr hs) ?_
  intro he
  exact hγ.project_mono hk hd hm le_rfl (a := conj a) (s := s)
    (fun x hx => hr ⟨hx.1,hx.2.trans hs.2⟩) h' (right_mem_Icc.mpr hs.1.le) he

theorem IsShortestRay.terminal_chords (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∀ᶠ s : ℝ in atTop, ∀ r ∈ Icc 0 s,
      0 < (conj (terminalDirection γ) * dslope γ r s).re := by
  obtain ⟨hn,_,ht⟩ := hγ.terminal_directions hk hd hQ hm
  let b := conj (terminalDirection γ)
  have hp := conj_unit_pos hn
  obtain ⟨R,hR⟩ := eventually_atTop.1 (positive_projection_limit ht hp)
  let R' := max 0 R
  have hr : 0 ≤ R' := le_max_left _ _
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr)
    (show ContinuousOn (fun x => (b * γ x).re) _ from
      (Complex.continuous_re.comp (continuous_const.mul hγ.2.1)).continuousOn)
  filter_upwards [eventually_ge_atTop R',(hγ.projection_limit hk hd hQ hm hp).eventually
    (eventually_gt_atTop (b * γ u).re)] with s hs hs'
  intro r h
  refine project_dslope_pos h.2 (hR s ((le_max_right _ _).trans hs)) ?_
  intro he
  rcases le_total r R' with h₁|h₁
  · exact (hmax (show r ∈ Icc 0 R' from ⟨h.1,h₁⟩)).trans_lt hs'
  · exact hγ.project_mono hk hd hm hr (a := b) (s := s)
      (fun x hx => hR x ((le_max_right _ _).trans hx.1.le))
      ⟨h₁,h.2⟩ (right_mem_Icc.mpr hs) he

end HeunSpectralTrees.Geometry
