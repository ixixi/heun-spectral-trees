module

public import HeunSpectralTrees.Geometry.Normal
public import HeunSpectralTrees.Geometry.FlatUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Flat coordinates on the regular locus of the moving differential -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t z : ℂ}

/-- Choose the branch by first dividing by the value at the centre. -/
theorem local_kth_root (hk : 0 < k) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z) (hn : f z ≠ 0) :
    ∃ g : ℂ → ℂ, ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ g u ∧ g u ^ k = f u := by
  let a := f z
  let g := fun u : ℂ => (a ^ ((k:ℂ)⁻¹)) * ((f u / a) ^ ((k:ℂ)⁻¹))
  have hs : f z / a ∈ Complex.slitPlane := by
    rw [show f z / a = 1 from div_self hn]
    exact Complex.one_mem_slitPlane
  refine ⟨g,?_⟩
  filter_upwards [hf.eventually_analyticAt,(hf.continuousAt.div_const a).eventually
    (Complex.isOpen_slitPlane.mem_nhds hs)] with u hu hu'
  refine ⟨((hu.differentiableAt.div_const a).cpow_const hu').const_mul _,?_⟩
  unfold g
  rw [mul_pow,Complex.cpow_nat_inv_pow _ hk.ne',Complex.cpow_nat_inv_pow _ hk.ne',
    mul_div_cancel₀ _ hn]

theorem density_of_kth_power (hk : 0 < k) {d : ℂ} (he : d ^ k = (z-t) / Q.eval z) :
    ‖d‖ = density k Q t z := by
  apply (pow_left_inj₀ (norm_nonneg _) (density_nonneg _ _ _ _) hk.ne').mp
  rw [← norm_pow,he,density,one_div,Real.rpow_inv_natCast_pow (norm_nonneg _) hk.ne']

/-- The phase of the flat differential is a local k-th root of the
specified rational function, including when its value lies on the cut
of the principal root. -/
theorem regular_coordinate (hk : 0 < k) (ht : z ≠ t) (hq : Q.eval z ≠ 0) :
    ∃ F : ℂ → ℂ, F z = 0 ∧ ∀ᶠ y in 𝓝 z,
      IsFlatAt (density k Q t) F y ∧ deriv F y ^ k = (y-t) / Q.eval y := by
  let f := fun y : ℂ => (y-t) / Q.eval y
  have ha : AnalyticAt ℂ f z := Complex.analyticAt_iff_eventually_differentiableAt.mpr (by
    filter_upwards [Q.continuous.continuousAt.eventually_ne hq] with y hy
    exact (((hasDerivAt_id' y).differentiableAt.sub_const t).div (Q.differentiable y) hy))
  have hn : f z ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht) hq
  obtain ⟨g,hg⟩ := local_kth_root hk ha hn
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hg
  have hd : DifferentiableOn ℂ g (ball z r) := fun u hu =>
    (hball u hu).1.differentiableWithinAt
  obtain ⟨F,hF₀,hF⟩ := hd.isExactOn_ball.with_val_at z 0
  refine ⟨F,hF₀,?_⟩
  filter_upwards [ball_mem_nhds z hr,ha.eventually_analyticAt,ha.continuousAt.eventually_ne hn]
    with y hy ha' hn'
  have he := (hball y hy).2
  refine ⟨⟨Real.rpow_pos_of_pos (norm_pos_iff.mpr hn') _,?_,g y,hF _ hy,
    density_of_kth_power hk he⟩,?_⟩
  · exact ha'.continuousAt.norm.rpow_const (Or.inr (by positivity))
  · rw [(hF y hy).deriv]
    exact he

theorem endDifferential_pow (hk : 0 < k) (hd : Q.natDegree = k+1)
    (t : ℂ) (hz : z ≠ 0) :
    endDifferential k Q t z ^ k = (z-t) / Q.eval z := by
  rw [endDifferential,div_pow,← endFactor_inv hd t hz,one_div,
    Complex.cpow_nat_inv_pow _ hk.ne',mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ hz)]

end HeunSpectralTrees.Geometry
