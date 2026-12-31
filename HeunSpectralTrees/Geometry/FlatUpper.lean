module

public import HeunSpectralTrees.Geometry.FlatLower
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Short chords in the inverse of a flat coordinate -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter MeasureTheory Metric
open scoped Topology Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t z x y : ℂ} {F G : ℂ → ℂ}

/-- A continuously differentiable curve of constant weighted speed
gives a competitor of that cost on the unit time interval. -/
theorem path_of_deriv {p v : ℝ → ℂ} {a : ℝ}
    (hv : ContinuousOn v (Icc 0 1)) (hp : ∀ s ∈ Icc 0 1, HasDerivAt p (v s) s)
    (hcost : ∀ s ∈ Icc 0 1, density k Q t (p s) * ‖v s‖ = a) :
    a ∈ pathCosts k Q t (p 0) {p 1} := by
  have hi : IntervalIntegrable v volume 0 1 := hv.intervalIntegrable_of_Icc zero_le_one
  have he (s : ℝ) (hs : s ∈ Icc 0 1) : position (p 0) v s = p s := by
    have hsub : [[(0:ℝ),s]] ⊆ Icc 0 1 := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2
    have hi' : IntervalIntegrable v volume 0 s := (hv.mono hsub).intervalIntegrable
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hp u (hsub hu)) hi'
    rw [position,hh,add_sub_cancel]
  have hconst : EqOn (speed k Q t (p 0) v) (fun _ => a) [[(0:ℝ),1]] := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    unfold speed
    rw [he s hs]
    exact hcost s hs
  refine ⟨1,v,zero_le_one,hi,mem_singleton_iff.mpr (he 1 (right_mem_Icc.mpr zero_le_one)),
    intervalIntegrable_const.congr (hconst.symm.mono uIoc_subset_uIcc),?_⟩
  change a = ∫ u in (0:ℝ)..1, speed k Q t (p 0) v u
  rw [intervalIntegral.integral_congr hconst]
  simp

/-- The analytic inverse has reciprocal density on a neighborhood. -/
theorem flat_inverse {ρ : ℂ → ℝ} (hF : ∀ᶠ x in 𝓝 z, IsFlatAt ρ F x) :
    ∃ G : ℂ → ℂ, (∀ᶠ x in 𝓝 z, G (F x) = x) ∧
      ∀ᶠ y in 𝓝 (F z), AnalyticAt ℂ G y ∧ ρ (G y) * ‖deriv G y‖ = 1 := by
  have ha : AnalyticAt ℂ F z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hF.mono fun x hx => by obtain ⟨_,_,d,hd,_⟩ := hx; exact hd.differentiableAt)
  have hn : deriv F z ≠ 0 := by
    obtain ⟨hp,_,d,hd,he⟩ := hF.self_of_nhds
    rw [hd.deriv]
    exact norm_pos_iff.mp (hp.trans_eq he.symm)
  let G := ha.hasStrictDerivAt.localInverse F _ z hn
  have hg : AnalyticAt ℂ G (F z) := ha.analyticAt_localInverse hn
  have h₁ : ∀ᶠ x in 𝓝 z, G (F x) = x := ha.hasStrictDerivAt.eventually_left_inverse hn
  have h₂ : ∀ᶠ y in 𝓝 (F z), F (G y) = y := ha.hasStrictDerivAt.eventually_right_inverse hn
  have ht : Tendsto G (𝓝 (F z)) (𝓝 z) := by
    have ht := hg.continuousAt.tendsto
    rwa [h₁.self_of_nhds] at ht
  refine ⟨G,h₁,?_⟩
  filter_upwards [hg.eventually_analyticAt,ht.eventually hF,eventually_eventually_nhds.mpr h₂]
    with y hy hf hy'
  obtain ⟨hp,_,d,hd,he⟩ := hf
  have hd₀ : d ≠ 0 := norm_pos_iff.mp (hp.trans_eq he.symm)
  have hh := HasDerivAt.of_local_left_inverse hy.continuousAt hd hd₀ hy'
  exact ⟨hy,by rw [hh.deriv,norm_inv,he,mul_inv_cancel₀ hp.ne']⟩

/-- Lift the chord from x to y inside a disk in the image of the chart. -/
theorem flat_inverse_chord {r : ℝ} (hx : x ∈ ball z r) (hy : y ∈ ball z r)
    (hG : ∀ u ∈ ball z r, AnalyticAt ℂ G u ∧ density k Q t (G u) * ‖deriv G u‖ = 1) :
    distanceTo k Q t (G x) {G y} ≤ ‖y-x‖ := by
  let U := fun s : ℂ => x + s * (y-x)
  let p := fun s : ℝ => G (U s)
  let v := fun s : ℝ => deriv G (U s) * (y-x)
  have hu (s : ℝ) (hs : s ∈ Icc 0 1) : U s ∈ ball z r := by
    have hh := convex_ball z r hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    rwa [Complex.real_smul,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,
      show (1-(s:ℂ))*x + (s:ℂ)*y = U s by unfold U; ring] at hh
  have hp (s : ℝ) (hs : s ∈ Icc 0 1) : HasDerivAt p (v s) s := by
    have hd : HasDerivAt U (y-x) (s:ℂ) := by
      simpa only [one_mul] using (((hasDerivAt_id' (s:ℂ)).mul_const (y-x)).const_add x)
    exact (((hG _ (hu _ hs)).1.differentiableAt.hasDerivAt).comp (s:ℂ) hd).comp_ofReal
  have hv : ContinuousOn v (Icc 0 1) := by
    have hc : Continuous (fun s : ℝ => U s) := by unfold U; fun_prop
    intro s hs
    exact (((hG _ (hu _ hs)).1.deriv.continuousAt.comp'
      (f := fun s : ℝ => U s) (hc.continuousAt (x := s))).mul_const _).continuousWithinAt
  have hh (s : ℝ) (hs : s ∈ Icc 0 1) : density k Q t (p s) * ‖v s‖ = ‖y-x‖ := by
    unfold p v
    rw [norm_mul,← mul_assoc,(hG _ (hu _ hs)).2,one_mul]
  have h := distanceTo_le k Q t (path_of_deriv hv hp hh)
  simpa [p,U] using h

theorem flat_upper (hF : ∀ᶠ x in 𝓝 z, IsFlatAt (density k Q t) F x) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), distanceTo k Q t p.1 {p.2} ≤ ‖F p.2 - F p.1‖ := by
  obtain ⟨G,h₁,h₂⟩ := flat_inverse hF
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp h₂
  have h := h₁.and (hF.self_of_nhds.continuousAt.eventually (ball_mem_nhds _ hr))
  filter_upwards [continuous_fst.continuousAt.eventually h,
    continuous_snd.continuousAt.eventually h] with p hp hq
  have hh := flat_inverse_chord hp.2 hq.2 hball
  rwa [hp.1,hq.1] at hh

theorem flat_distance (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hF : ∀ᶠ x in 𝓝 z, IsFlatAt (density k Q t) F x) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), distanceTo k Q t p.1 {p.2} = ‖F p.2 - F p.1‖ :=
  ((flat_upper hF).and (flat_lower hk hd hm hF)).mono fun _ h => le_antisymm h.1 h.2

end HeunSpectralTrees.Geometry
