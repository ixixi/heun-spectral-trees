module

public import HeunSpectralTrees.Geometry.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Straightness at a regular point -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ F : ℝ → ℂ} {s : ℝ}

/-- Two distances from distinct real points determine a point of the
same real line when the distances come from a collinear triple. -/
theorem real_of_two_distances {w : ℂ} {r h : ℝ} (hh : 0 < h)
    (h₀ : ‖w‖ = |r|) (h₁ : ‖w - (h:ℂ)‖ = |r-h|) : w = (r : ℂ) := by
  have hw := Complex.sq_norm_sub_sq_re w
  have hw' := Complex.sq_norm_sub_sq_re (w - (h:ℂ))
  rw [h₀,sq_abs] at hw
  rw [h₁,sq_abs,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at hw'
  have he : w.re = r := mul_left_cancel₀ hh.ne' (show h * w.re = h * r by linarith)
  exact (displacement_eq_real (by rw [he,h₀])).trans (congrArg Complex.ofReal he)

/-- A local isometry from an interval into the complex plane has a
constant unit tangent on a neighborhood. -/
theorem line_of_local_isometry
    (he : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,s), ‖F p.2 - F p.1‖ = |p.2-p.1|) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ᶠ r in 𝓝 s, F r - F s = ((r-s:ℝ):ℂ) * v := by
  rw [nhds_prod_eq] at he
  obtain ⟨a₀,ha₁,b,hb,h⟩ := eventually_prod_iff.mp he
  obtain ⟨u,hu,hu'⟩ := ((ha₁.filter_mono (nhdsWithin_le_nhds (s := Ioi s))).and
    (show ∀ᶠ u in 𝓝[>] s, s < u from self_mem_nhdsWithin)).exists
  have hh : 0 < u-s := sub_pos.mpr hu'
  have hnorm : ‖F u - F s‖ = u-s := by
    rw [norm_sub_rev,show ‖F s - F u‖ = |s-u| from h hu hb.self_of_nhds,abs_sub_comm,
      abs_of_pos hh]
  obtain ⟨a,ha,he⟩ := rotate_to_real (F u - F s)
  rw [hnorm] at he
  have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  refine ⟨a⁻¹,by rw [norm_inv,ha,inv_one],?_⟩
  filter_upwards [hb] with r hr
  have h₀ : ‖a * (F r - F s)‖ = |r-s| := by
    rw [norm_mul,ha,one_mul]
    exact h (x := s) ha₁.self_of_nhds hr
  have h₁ : ‖a * (F r-F s) - ((u-s:ℝ):ℂ)‖ = |(r-s)-(u-s)| := by
    rw [← he,← mul_sub,sub_sub_sub_cancel_right,norm_mul,ha,one_mul,sub_sub_sub_cancel_right]
    exact h hu hr
  have hreal := real_of_two_distances hh h₀ h₁
  rw [← hreal,mul_comm _ a⁻¹,inv_mul_cancel_left₀ ha₀]

theorem IsShortestRay.local_line (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s)
    {P : ℂ → ℂ} (hP : ∀ᶠ x in 𝓝 (γ s), IsFlatAt (density k Q t) P x) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ᶠ r in 𝓝 s, P (γ r) - P (γ s) = ((r-s:ℝ):ℂ) * v := by
  apply line_of_local_isometry (F := fun r => P (γ r))
  have hc : ContinuousAt (fun p : ℝ × ℝ => (γ p.1,γ p.2)) (s,s) :=
    ((hγ.2.1.comp continuous_fst).prodMk (hγ.2.1.comp continuous_snd)).continuousAt
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,s), 0 < p.1 ∧ 0 < p.2 :=
    (show ∀ᶠ u in 𝓝 s, 0 < u from lt_mem_nhds hs).prod_nhds (show ∀ᶠ u in 𝓝 s, 0 < u from lt_mem_nhds hs)
  filter_upwards [hc.eventually (flat_distance hk hd hm hP),hpos] with p hp hp'
  apply hp.symm.trans
  rcases le_total p.1 p.2 with h|h
  · exact (hγ.2.2.1 _ _ hp'.1.le h).trans (abs_of_nonneg (sub_nonneg.mpr h)).symm
  · exact (distanceTo_symm k Q t (γ p.1) (γ p.2)).trans
      ((hγ.2.2.1 _ _ hp'.2.le h).trans ((abs_of_nonneg (sub_nonneg.mpr h)).symm.trans
        (abs_sub_comm _ _)))

end HeunSpectralTrees.Geometry
