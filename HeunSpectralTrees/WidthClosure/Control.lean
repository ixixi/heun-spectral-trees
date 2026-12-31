module

public import HeunSpectralTrees.WidthClosure.Boundary
public import HeunSpectralTrees.WidthClosure.Imaginary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # No loss of reality in a uniformly small perturbation on a bounded time interval -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric Complex

variable {k : ℕ} {a b ρ ε : ℝ} {w e : ℝ → ℂ}

theorem small_imaginary (hk : 2 ≤ k) (ha : a ≤ b) (hρ : 0 < ρ)
    (hd : ∀ t ∈ Icc a b, HasDerivAt w (drift k (w t) (e t)) t)
    (he : ∀ t ∈ Icc a b, ‖e t‖ ≤ ρ) (hw : ∀ t ∈ Ico a b, ‖w t‖ ≤ 2)
    (h₀ : ‖w a‖ ≤ ρ) :
    |(w b).im| ≤ 2*ρ * Real.exp (2^k*(b-a)) := by
  let v (t : ℝ) := (w t).im
  let d (t : ℝ) := (drift k (w t) (e t)).im
  have hv (t) (ht : t ∈ Icc a b) : HasDerivAt v (d t) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hc : ContinuousOn v (Icc a b) :=
    fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have hb (t) (ht : t ∈ Ico a b) : ‖d t‖ ≤ 2^k * ‖v t‖ + 2^k*ρ := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact drift_im hk (hw t ht) (he t (Ico_subset_Icc_self ht))
  have hl : ‖v a‖ ≤ ρ := by rw [Real.norm_eq_abs];exact (abs_im_le_norm _).trans h₀
  have hu := norm_le_gronwallBound_of_norm_deriv_right_le hc
    (fun t ht => (hv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hl hb b
    (right_mem_Icc.mpr ha)
  have hk' : (2:ℝ)^k ≠ 0 := by positivity
  simp only [v,Real.norm_eq_abs,gronwallBound_of_K_ne_0 hk',
    mul_div_cancel_left₀ _ hk'] at hu
  linarith

theorem bounded_perturbation (hk : 2 ≤ k) (b : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (a : ℝ) (w e : ℝ → ℂ), 0 ≤ a → a ≤ b →
      (∀ t ∈ Icc a b, HasDerivAt w (drift k (w t) (e t)) t) →
      (∀ t ∈ Icc a b, ‖e t‖ ≤ δ) → ‖w a‖ ≤ δ →
      ‖w b‖ ≤ 2 ∧ |(w b).im| < ε := by
  obtain ⟨η,hη,hsgn⟩ := small_drift hk
  let μ := min (min ε η) (1/2)
  have hμ : 0 < μ := by unfold μ;positivity
  have hμε : μ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hμη : μ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hμ' : μ ≤ 1/2 := min_le_right _ _
  let D := Real.exp (2^k*b)
  have hp : 0 < D := Real.exp_pos _
  let δ := min (μ/2) (μ/(4*D))
  have hδ : 0 < δ := by unfold δ;positivity
  have hδ' : δ < μ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hμ)
  have hd' : 2*δ*D < μ := by
    have hu := (le_div_iff₀ (by positivity : 0 < 4*D)).mp
      (show δ ≤ μ/(4*D) from min_le_right _ _)
    linarith
  let S := {z : ℂ | -(1/2) < z.re ∧ z.re < 3/2 ∧ |z.im| < μ}
  have ho : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im.abs continuous_const))
  have hn (z : ℂ) (hz : z ∈ S) : ‖z‖ ≤ 2 := by
    apply (norm_le_abs_re_add_abs_im z).trans
    exact add_le_add (abs_le.mpr ⟨by linarith [hz.1],hz.2.1.le⟩)
      (hz.2.2.le.trans hμ') |>.trans (by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro a w e ha hab hd he h₀
  have hc : ContinuousOn w (Icc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hu : w a ∈ S := by
    have hh := ((abs_re_le_norm _).trans h₀).trans_lt hδ'
    refine ⟨?_,?_,((abs_im_le_norm _).trans h₀).trans_lt hδ'⟩
    · linarith [(abs_lt.mp hh).1]
    · linarith [(abs_lt.mp hh).2]
  suffices hw : w b ∈ S from ⟨hn _ hw,hw.2.2.trans_le hμε⟩
  refine stay_in_open ho hc hu ?_ _ (right_mem_Icc.mpr hab)
  intro t ht hh
  have hsub := Icc_subset_Icc (le_refl a) ht.2
  have hb := small_imaginary hk ht.1.le hδ (fun u hu => hd u (hsub hu))
    (fun u hu => he u (hsub hu)) (fun u hu => hn _ (hh u hu)) h₀
  have hi : |(w t).im| < μ := by
    refine hb.trans_lt (lt_of_le_of_lt ?_ hd')
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((sub_le_self t ha).trans ht.2) (by positivity))) (by positivity)
  have ht' := Ioc_subset_Icc_self ht
  have hs := hsgn _ _ (hi.le.trans hμη) ((he t ht').trans (hδ'.le.trans hμη))
  have hr : HasDerivAt (fun t => (w t).re) (drift k (w t) (e t)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht')
  exact ⟨push_up ht.1 hr (fun u hu => (hh u hu).1) hs.1,
    push_down ht.1 hr (fun u hu => (hh u hu).2.1) hs.2,hi⟩

end HeunSpectralTrees.WidthClosure
