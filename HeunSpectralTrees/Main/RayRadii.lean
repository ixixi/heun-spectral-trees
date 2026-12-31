module

public import HeunSpectralTrees.Main.RayCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transverse and unique crossings at each end -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Geometry Polynomial Set Filter Topology Metric Complex

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ} {a r : ℝ}

def SimpleCrossing (γ : ℝ → ℂ) (t : ℂ) (r : ℝ) : Prop :=
  let s := crossingTime γ t r
  0 < r ∧ 0 < s ∧ ‖γ s-t‖ = r ∧ 0 < (departureRatio t γ s).re ∧
    ∀ u : ℝ, 0 < u → ‖γ u-t‖ = r → u = s

theorem transverse_tip (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    ∀ᶠ s in 𝓝[>] 0, 0 < (departureRatio t γ s).re := by
  have h := (continuous_re.tendsto _).comp (hγ.ratio_limit hk hd hQ hm hq)
  filter_upwards [h.eventually (lt_mem_nhds (show 0 < (coneExponent k : ℂ).re by
    rw [ofReal_re]; exact coneExponent_pos _)),self_mem_nhdsWithin] with s hs hs'
  change 0 < (departureRatio t γ s / (s:ℂ)).re at hs
  rw [div_ofReal_re] at hs
  exact (div_pos_iff_of_pos_right (show 0 < s from hs')).mp hs

theorem transverse_end (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∀ᶠ s in atTop, 0 < (departureRatio t γ s).re := by
  obtain ⟨hb,h₁,h₂⟩ := hγ.terminal_limit hk hd hQ hm
  have ht : Tendsto (fun s : ℝ => t / (Real.exp s:ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.tendsto_exp_atTop.const_div_atTop _
  have hu := (h₁.sub ht).div h₂ hb
  rw [sub_zero,div_self hb] at hu
  have hv : Tendsto (departureRatio t γ) atTop (𝓝 1) := by
    refine hu.congr (fun s => ?_)
    have he := ofReal_ne_zero.mpr (Real.exp_pos s).ne'
    simp only [Pi.div_apply,←sub_div,div_div_div_cancel_right₀ he,departureRatio]
  exact ((continuous_re.tendsto _).comp hv).eventually (lt_mem_nhds (by simp))

theorem radius_strict (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) {s : Set ℝ} (hc : Convex ℝ s)
    (h : ∀ u ∈ s, 0 < u ∧ 0 < (departureRatio t γ u).re) :
    StrictMonoOn (fun u => ‖γ u-t‖^2) s := by
  apply strictMonoOn_of_deriv_pos hc ((hγ.2.1.sub continuous_const).norm.pow 2).continuousOn
  intro u hu
  obtain ⟨hu',hv⟩ := h u (interior_subset hu)
  have hn := hγ.velocity_ne_zero hk hd hQ hm hu'
  have hp := (Complex.normSq_pos.mpr hn).ne'
  have he := ((hγ.differentiableAt hk hd hm hu').hasDerivAt.sub_const t).norm_sq
  have hder : HasDerivAt (fun x => ‖γ x-t‖^2)
      (2 * ‖deriv γ u‖^2 * (departureRatio t γ u).re) u := by
    convert he using 1
    change _ = 2 * (deriv γ u * star (γ u-t)).re
    rw [departureRatio, ← Complex.normSq_eq_norm_sq, Complex.div_re,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    field_simp
    ring
  change 0 < deriv (fun x => ‖γ x-t‖^2) u
  rw [hder.deriv]
  exact mul_pos (by positivity) hv

theorem crossing_tip (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    ∀ᶠ r in 𝓝[>] 0, SimpleCrossing γ t r := by
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (transverse_tip hγ hk hd hQ hm hq)
  have h₁ := radius_strict hγ hk hd hQ hm (convex_Ioo 0 a) (fun _ hs => ⟨hs.1,h hs⟩)
  have h₂ := small_crossings hγ hk hQ hm (P := fun s => s ∈ Ioo 0 a) (Ioo_mem_nhdsGT ha)
  filter_upwards [h₂,self_mem_nhdsWithin] with r hr hr'
  obtain ⟨hs,he⟩ := crossing hγ hk hd hQ hm hr'
  have hu := hr _ hs he
  refine ⟨hr',hs,he,h hu,fun u hu' he' => ?_⟩
  exact h₁.injOn (hr _ hu' he') hu (congrArg (·^2) (he'.trans he.symm))

theorem crossing_end (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∀ᶠ r in atTop, SimpleCrossing γ t r := by
  obtain ⟨a,h⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (transverse_end hγ hk hd hQ hm))
  have h₁ := radius_strict hγ hk hd hQ hm (convex_Ici a) h
  have h₂ := large_crossings hγ (P := fun s => s ∈ Ici a) (Ici_mem_atTop a)
  filter_upwards [h₂,eventually_gt_atTop 0] with r hr hr'
  obtain ⟨hs,he⟩ := crossing hγ hk hd hQ hm hr'
  have hu := hr _ hs he
  refine ⟨hr',hs,he,(h _ hu).2,fun u hu' he' => ?_⟩
  exact h₁.injOn (hr _ hu' he') hu (congrArg (·^2) (he'.trans he.symm))

end HeunSpectralTrees.Energy
