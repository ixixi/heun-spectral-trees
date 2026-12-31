module

public import HeunSpectralTrees.Geometry.FlatLower
public import HeunSpectralTrees.Geometry.Ray
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # End coordinates and normality of all shortest rays at infinity -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t z : ℂ} {γ : ℝ → ℂ}

/-- The normalized branch of the differential on the end. -/
def endDifferential (k : ℕ) (Q : Polynomial ℂ) (t z : ℂ) : ℂ :=
  endFactor k Q t z⁻¹ / z

/-- A single primitive near each point of the end, with fixed phase. -/
theorem end_coordinate (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (t : ℂ) :
    ∃ R : ℝ, ∀ x : ℂ, R < ‖x‖ → ∃ F : ℂ → ℂ, ∀ᶠ y in 𝓝 x,
      HasDerivAt F (endDifferential k Q t y) y ∧ IsFlatAt (density k Q t) F y ∧
      endHeight k Q t y - endHeight k Q t x = (F y - F x).re := by
  obtain ⟨A,P,hA,hP⟩ := endHeight_primitive hd hQ t
  obtain ⟨B,_,hB⟩ := end_chart hk hd hQ t
  refine ⟨max A B,fun x hx => ?_⟩
  obtain ⟨hAx,hBx⟩ := max_lt_iff.mp hx
  have hx₀ := norm_pos_iff.mp (hA.trans hAx)
  let F := fun y : ℂ => Complex.log (y / x) + -P y⁻¹
  have hlog : x / x ∈ Complex.slitPlane := by rw [div_self hx₀]; exact Complex.one_mem_slitPlane
  refine ⟨F,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx),
    (continuousAt_id.div_const x).eventually (Complex.isOpen_slitPlane.mem_nhds hlog)] with y hy hy'
  obtain ⟨hAy,hBy⟩ := max_lt_iff.mp hy
  have hy₀ := norm_pos_iff.mp (hA.trans hAy)
  have hder : HasDerivAt F (endDifferential k Q t y) y := by
    have hc : HasDerivAt (fun u : ℂ => u / x) (1 / x) y := (hasDerivAt_id' y).div_const x
    have hh := (hc.clog hy').add (hP y hAy).2
    convert! hh using 1
    unfold endDifferential
    field_simp
    ring
  refine ⟨hder,⟨(hB y hBy).1,(hB y hBy).2.1,_,hder,?_⟩,?_⟩
  · unfold endDifferential
    rw [norm_div, norm_endFactor hk hd t hy₀, mul_div_cancel_left₀ _
      (norm_ne_zero_iff.mpr hy₀)]
  · rw [(hP y hAy).1, (hP x hAx).1]
    unfold F
    rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hy₀) (norm_ne_zero_iff.mpr hx₀),
      div_self hx₀,Complex.log_one,Complex.zero_re]
    ring

theorem displacement_eq_real {v : ℂ} (h : ‖v‖ ≤ |v.re|) : v = (v.re : ℂ) := by
  have him := Complex.abs_re_eq_norm.mp (le_antisymm (Complex.abs_re_le_norm _) h)
  exact Complex.ext (by simp) (by simp [him])

/-- The terminal portion of every shortest ray is locally a horizontal
unit-speed line in the normalized primitive, in both time directions. -/
theorem IsShortestRay.normal (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    ∀ᶠ s in atTop, ∃ F : ℂ → ℂ,
      (∀ᶠ y in 𝓝 (γ s), HasDerivAt F (endDifferential k Q t y) y ∧
        IsFlatAt (density k Q t) F y) ∧
      ∀ᶠ r in 𝓝 s, F (γ r) - F (γ s) = ((r-s:ℝ):ℂ) := by
  obtain ⟨R,hR⟩ := end_coordinate hk hd hQ t
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hγ.eventually_height hk hd hQ hm)
  filter_upwards [(hγ.escape hk hd hQ hm).eventually (eventually_gt_atTop R),
    eventually_gt_atTop (max 0 A)] with s hs hsa
  obtain ⟨F,hF⟩ := hR (γ s) hs
  obtain ⟨hs₀,hsA⟩ := max_lt_iff.mp hsa
  refine ⟨F,hF.mono (fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  have hc : ContinuousAt (fun r => (γ s, γ r)) s :=
    continuousAt_const.prodMk hγ.2.1.continuousAt
  have hlow := flat_lower hk hd hm (hF.mono fun _ h => h.2.1)
  filter_upwards [hc.eventually hlow, hγ.2.1.continuousAt.eventually hF,lt_mem_nhds hsa]
    with r hr hr' hra
  obtain ⟨hr₀,hrA⟩ := max_lt_iff.mp hra
  have he : (F (γ r) - F (γ s)).re = r-s := by
    rw [← hr'.2.2,(hA _ hrA.le).2,(hA _ hsA.le).2]
    ring
  have hd' : distanceTo k Q t (γ s) {γ r} = |r-s| := by
    rcases le_total s r with h|h
    · rw [hγ.2.2.1 s r hs₀.le h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [distanceTo_symm,hγ.2.2.1 r s hr₀.le h,abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h)]
  exact (displacement_eq_real ((hr.trans_eq hd').trans_eq (congrArg abs he.symm))).trans
    (congrArg Complex.ofReal he)

/-- An analytic coordinate with nonzero derivative recovers the velocity
from the displacement in its image. -/
theorem velocity_of_flat {s : ℝ} {F : ℂ → ℂ} {d v : ℂ}
    (hγ : ContinuousAt γ s) (hF : ∀ᶠ y in 𝓝 (γ s), DifferentiableAt ℂ F y)
    (hd : HasDerivAt F d (γ s)) (hd₀ : d ≠ 0)
    (hline : ∀ᶠ r in 𝓝 s, F (γ r) - F (γ s) = ((r-s:ℝ):ℂ) * v) :
    HasDerivAt γ (d⁻¹ * v) s := by
  have h := (Complex.analyticAt_iff_eventually_differentiableAt.mpr hF).hasStrictDerivAt
  rw [hd.deriv] at h
  let G := h.localInverse F d (γ s) hd₀
  have hg : HasDerivAt G d⁻¹ (F (γ s)) := (h.to_localInverse hd₀).hasDerivAt
  have hp : HasDerivAt (fun z : ℂ => (z-(s:ℂ))*v + F (γ s)) v (s:ℂ) := by
    simpa using ((((hasDerivAt_id' (s:ℂ)).sub_const (s:ℂ)).mul_const v).add_const (F (γ s)))
  have hg' : HasDerivAt G d⁻¹ (((s:ℂ)-(s:ℂ))*v + F (γ s)) := by simpa using hg
  apply (hg'.comp (s:ℂ) hp).comp_ofReal.congr_of_eventuallyEq
  filter_upwards [hline,hγ.eventually (h.eventually_left_inverse hd₀)] with r hr hr'
  change γ r = G (((r:ℂ)-(s:ℂ))*v + F (γ s))
  rw [← Complex.ofReal_sub,← hr,sub_add_cancel]
  exact hr'.symm

theorem IsShortestRay.end_velocity (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    ∀ᶠ s in atTop, HasDerivAt γ ((endDifferential k Q t (γ s))⁻¹) s ∧
      endDifferential k Q t (γ s) * deriv γ s = 1 := by
  filter_upwards [hγ.normal hk hd hQ hm] with s hs
  obtain ⟨F,hF,hline⟩ := hs
  obtain ⟨hd',hpos,_,d,hder,he⟩ := hF.self_of_nhds
  have hne : endDifferential k Q t (γ s) ≠ 0 := by
    rw [hd'.unique hder]
    exact norm_pos_iff.mp (hpos.trans_eq he.symm)
  have hv := velocity_of_flat (v := 1) hγ.2.1.continuousAt
    (hF.mono fun y hy => hy.1.differentiableAt) hd' hne (by simpa using hline)
  rw [mul_one] at hv
  exact ⟨hv,by rw [hv.deriv,mul_inv_cancel₀ hne]⟩

end HeunSpectralTrees.Geometry
