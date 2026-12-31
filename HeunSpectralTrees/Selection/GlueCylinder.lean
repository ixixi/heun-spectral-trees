module

public import HeunSpectralTrees.Selection.GluePair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Analytic inverse of the cylindrical chart
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Bornology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {P U : ℂ → ℂ}

theorem exteriorMap_derivative (hz : z ≠ 0)
    (h : HasDerivAt (endMap P) (Complex.exp (P z⁻¹) * endFactor k Q t z⁻¹) z⁻¹) :
    HasDerivAt (exteriorMap P) (exteriorMap P z * endDifferential k Q t z) z := by
  have hn : endMap P z⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hz) (Complex.exp_ne_zero _)
  convert! (hasDerivAt_inv hn).comp z (h.comp z (hasDerivAt_inv hz)) using 1
  unfold exteriorMap endMap endDifferential
  field_simp

structure CylinderChart (k : ℕ) (Q : ℂ[X]) (t : ℂ) (P U : ℂ → ℂ) : Prop where
  escape : Tendsto (exteriorMap P) (cobounded ℂ) (cobounded ℂ)
  escape_inv : Tendsto U (cobounded ℂ) (cobounded ℂ)
  inverse : ∀ᶠ z in cobounded ℂ, AnalyticAt ℂ U z ∧ U (exteriorMap P z) = z ∧
    exteriorMap P (U z) = z
  differential : ∀ᶠ z in cobounded ℂ,
    HasDerivAt (exteriorMap P) (exteriorMap P z * endDifferential k Q t z) z
  normalization : Tendsto (fun z ↦ U z / z) (cobounded ℂ) (𝓝 1)
  ray : ∀ γ, IsShortestRay k Q t γ →
    ∀ᶠ s in atTop, exteriorMap P (γ s) = (Real.exp s:ℂ) * terminalCoefficient γ

theorem cylinder_chart (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t : ℂ) :
    ∃ P U, CylinderChart k Q t P U := by
  obtain ⟨P,V,hV,h₀,ha,_,hp⟩ := endMap_local k hQ t
  have he : AnalyticAt ℂ (endMap P) 0 := analyticAt_id.mul ha.cexp
  have hd₀ : deriv (endMap P) 0 ≠ 0 := by
    rw [(hp _ (mem_of_mem_nhds hV)).deriv,h₀,Complex.exp_zero,endFactor_zero k hQ t]
    simp
  let G := he.hasStrictDerivAt.localInverse _ _ _ hd₀
  have he₀ : endMap P 0 = 0 := by simp [endMap]
  have hga : AnalyticAt ℂ G 0 := he₀ ▸ he.analyticAt_localInverse hd₀
  have hl : ∀ᶠ u in 𝓝 0, G (endMap P u) = u := he.hasStrictDerivAt.eventually_left_inverse hd₀
  have hr : ∀ᶠ u in 𝓝 0, endMap P (G u) = u := he₀ ▸ he.hasStrictDerivAt.eventually_right_inverse hd₀
  have hg₀ : G 0 = 0 := by rw [← he₀,hl.self_of_nhds,he₀]
  have hi := tendsto_inv₀_cobounded (α := ℂ)
  have hz : ∀ᶠ z in cobounded ℂ, z ≠ 0 :=
    ((eventually_gt_atTop (0:ℝ)) |>
      tendsto_norm_cobounded_atTop.eventually).mono fun _ h ↦ norm_pos_iff.mp h
  have hne : ∀ᶠ z in cobounded ℂ, G z⁻¹ ≠ 0 := by
    filter_upwards [hi.eventually hr,hz] with z he' hn'
    exact fun h ↦ inv_ne_zero hn' (he'.symm.trans ((congrArg _ h).trans he₀))
  let U := fun z : ℂ ↦ (G z⁻¹)⁻¹
  have hg := hga.continuousAt.tendsto.comp hi
  rw [hg₀] at hg
  refine ⟨P,U,?_,?_,?_,?_,?_,?_⟩
  · apply tendsto_inv₀_nhdsNE_zero.comp
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨he₀ ▸ he.continuousAt.tendsto.comp hi,
      hz.mono fun z hz' ↦ mul_ne_zero (inv_ne_zero hz') (Complex.exp_ne_zero _)⟩
  · exact tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hg,hne⟩)
  · filter_upwards [hz,hne,hi.eventually hl,hi.eventually hr,hi.eventually hga.eventually_analyticAt]
      with z hz' hn' hl' hr' ha'
    have hh : AnalyticAt ℂ (fun x : ℂ ↦ x⁻¹) z := analyticAt_id.inv hz'
    exact ⟨(ha'.comp hh).inv hn',
      by simp [U,exteriorMap,hl'],by simp [U,exteriorMap,hr']⟩
  · filter_upwards [hz,hi.eventually hV] with z hz' hz''
    exact exteriorMap_derivative hz' (hp _ hz'')
  · have ht := (Complex.continuous_exp.tendsto _).comp (ha.continuousAt.tendsto.comp hg)
    rw [h₀,Complex.exp_zero] at ht
    apply ht.congr'
    filter_upwards [hi.eventually hr,hne] with z hr' hn'
    change Complex.exp (P (G z⁻¹)) = (G z⁻¹)⁻¹ / z
    rw [div_eq_mul_inv,← hr',endMap]
    rw [show G (G z⁻¹ * Complex.exp (P (G z⁻¹))) = G z⁻¹ from congrArg G hr']
    exact (inv_mul_cancel_left₀ hn' _).symm
  · intro γ hγ
    filter_upwards [(hγ.terminal_formula hk hd hQ hm hV h₀ ha hp).2.2] with s hs
    have he' := Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'
    have h := congrArg ((Real.exp s:ℂ)⁻¹ * ·) hs.symm
    rw [inv_mul_cancel_left₀ he'] at h
    rw [exteriorMap,← h,mul_inv,inv_inv,inv_inv]

end HeunSpectralTrees.Selection
