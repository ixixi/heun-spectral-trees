module

public import HeunSpectralTrees.Geometry.Turn
public import HeunSpectralTrees.Geometry.RelativeEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # An injective coordinate at the cylindrical end -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ}

def endMap (P : ℂ → ℂ) (w : ℂ) : ℂ := w * Complex.exp (P w)

theorem endMap_deriv {P : ℂ → ℂ} {w : ℂ} (hQ : Q.Monic)
    (hp : HasDerivAt P (dslope (endFactor k Q t) 0 w) w) :
    HasDerivAt (endMap P) (Complex.exp (P w) * endFactor k Q t w) w := by
  have he : 1 + w * dslope (endFactor k Q t) 0 w = endFactor k Q t w := by
    by_cases hw : w = 0
    · simp [hw,endFactor_zero k hQ]
    rw [dslope_of_ne _ hw,slope_def_field,endFactor_zero k hQ,sub_zero,
      mul_div_cancel₀ _ hw,add_sub_cancel]
  convert! (hasDerivAt_id' w).fun_mul hp.cexp using 1
  rw [← he]
  ring

theorem endMap_local (k : ℕ) (hQ : Q.Monic) (t : ℂ) :
    ∃ (P : ℂ → ℂ) (V : Set ℂ), V ∈ 𝓝 0 ∧ P 0 = 0 ∧ AnalyticAt ℂ P 0 ∧
      InjOn (endMap P) V ∧
      ∀ w ∈ V, HasDerivAt (endMap P) (Complex.exp (P w) * endFactor k Q t w) w := by
  obtain ⟨r,P,hr,h₀,hp⟩ := normalized_primitive k hQ t
  have hder (w) (hw : w ∈ ball 0 r) := endMap_deriv hQ (hp w hw)
  have ha : AnalyticAt ℂ (endMap P) 0 := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Eventually.mono (ball_mem_nhds _ hr) fun _ hw => (hder _ hw).differentiableAt)
  have hn : deriv (endMap P) 0 ≠ 0 := by
    rw [(hder _ (mem_ball_self hr)).deriv,h₀,Complex.exp_zero,endFactor_zero k hQ t]
    simp
  let G := ha.hasStrictDerivAt.localInverse _ _ _ hn
  have hg : ∀ᶠ w in 𝓝 (0:ℂ), G (endMap P w) = w :=
    ha.hasStrictDerivAt.eventually_left_inverse hn
  refine ⟨P,ball 0 r ∩ {w | G (endMap P w) = w}, inter_mem (ball_mem_nhds _ hr) hg,
    h₀,Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_,?_,fun w hw => hder w hw.1⟩
  · exact Eventually.mono (ball_mem_nhds _ hr) fun _ hw => (hp _ hw).differentiableAt
  · intro w hw v hv he
    exact hw.2.symm.trans ((congrArg G he).trans hv.2)

theorem IsShortestRay.inverse_limit (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    Tendsto (fun s => (γ s)⁻¹) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [norm_inv]
  exact (hγ.escape hk hd hQ hm).inv_tendsto_atTop

theorem endMap_along_ray {P : ℂ → ℂ} {s : ℝ} (hγ : DifferentiableAt ℝ γ s)
    (hv : endDifferential k Q t (γ s) * deriv γ s = 1) (hs : γ s ≠ 0)
    (hp : HasDerivAt (endMap P)
      (Complex.exp (P (γ s)⁻¹) * endFactor k Q t (γ s)⁻¹) (γ s)⁻¹) :
    HasDerivAt (fun r : ℝ => (Real.exp r:ℂ) * endMap P (γ r)⁻¹) 0 s := by
  have hi := (hasDerivAt_inv hs).comp s hγ.hasDerivAt
  have he := (Real.hasDerivAt_exp s).ofReal_comp.fun_mul (hp.comp s hi)
  convert! he using 1
  dsimp only [Function.comp_apply]
  unfold endMap
  unfold endDifferential at hv
  field_simp at hv ⊢
  rw [hv]
  field_simp
  ring

end HeunSpectralTrees.Geometry
