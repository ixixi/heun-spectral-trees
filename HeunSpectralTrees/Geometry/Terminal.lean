module

public import HeunSpectralTrees.Geometry.EndMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The nonzero leading coefficient of a shortest ray at the end -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ} {P : ℂ → ℂ} {V : Set ℂ}

def terminalCoefficient (γ : ℝ → ℂ) : ℂ :=
  limUnder atTop (fun s : ℝ => γ s / (Real.exp s:ℂ))

def terminalDirection (γ : ℝ → ℂ) : ℂ := unitDirection (terminalCoefficient γ)

theorem IsShortestRay.end_nonzero (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) : ∀ᶠ s in atTop, γ s ≠ 0 :=
  ((hγ.escape hk hd hQ hm).eventually (eventually_gt_atTop 0)).mono fun _ h =>
    norm_pos_iff.mp h

theorem IsShortestRay.end_constant (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hV : V ∈ 𝓝 0)
    (hp : ∀ w ∈ V, HasDerivAt (endMap P)
      (Complex.exp (P w) * endFactor k Q t w) w) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ᶠ s in atTop, (Real.exp s:ℂ) * endMap P (γ s)⁻¹ = b := by
  let f := fun s : ℝ => (Real.exp s:ℂ) * endMap P (γ s)⁻¹
  have he : ∀ᶠ s in atTop, HasDerivAt f 0 s := by
    filter_upwards [hγ.end_velocity hk hd hQ hm,hγ.end_nonzero hk hd hQ hm,
      (hγ.inverse_limit hk hd hQ hm).eventually hV] with s hs hn hv
    exact endMap_along_ray hs.1.differentiableAt hs.2 hn (hp _ hv)
  obtain ⟨R,hR⟩ := eventually_atTop.mp he
  obtain ⟨b,hb⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (s := Ioi R)
    isPreconnected_Ioi (f := f) (𝕜 := ℝ)
    (fun s hs => (hR s (le_of_lt hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => (hR s (le_of_lt hs)).deriv)
  refine ⟨b,?_,(eventually_gt_atTop R).mono hb⟩
  obtain ⟨s,hs,hn⟩ := ((eventually_gt_atTop R).and (hγ.end_nonzero hk hd hQ hm)).exists
  rw [← hb s hs]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (mul_ne_zero (inv_ne_zero hn) (Complex.exp_ne_zero _))

theorem IsShortestRay.terminal_formula (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hV : V ∈ 𝓝 0)
    (h₀ : P 0 = 0) (ha : AnalyticAt ℂ P 0)
    (hp : ∀ w ∈ V, HasDerivAt (endMap P)
      (Complex.exp (P w) * endFactor k Q t w) w) :
    terminalCoefficient γ ≠ 0 ∧
    Tendsto (fun s : ℝ => γ s / (Real.exp s:ℂ)) atTop (𝓝 (terminalCoefficient γ)) ∧
    ∀ᶠ s in atTop, (Real.exp s:ℂ) * endMap P (γ s)⁻¹ = (terminalCoefficient γ)⁻¹ := by
  obtain ⟨b,hb,h⟩ := hγ.end_constant hk hd hQ hm hV hp
  have ht := ((Complex.continuous_exp.tendsto _).comp
    (ha.continuousAt.tendsto.comp (hγ.inverse_limit hk hd hQ hm))).div_const b
  rw [h₀,Complex.exp_zero,one_div] at ht
  have hlim : Tendsto (fun s : ℝ => γ s / (Real.exp s:ℂ)) atTop (𝓝 b⁻¹) := by
    apply ht.congr'
    filter_upwards [h,hγ.end_nonzero hk hd hQ hm] with s hs hn
    have he := Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'
    change Complex.exp (P (γ s)⁻¹) / b = _
    rw [div_eq_div_iff hb he,← hs,endMap]
    field_simp
  unfold terminalCoefficient
  rw [hlim.limUnder_eq,inv_inv]
  exact ⟨inv_ne_zero hb,hlim,h⟩

theorem IsShortestRay.terminal_limit (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    terminalCoefficient γ ≠ 0 ∧
    Tendsto (fun s : ℝ => γ s / (Real.exp s:ℂ)) atTop (𝓝 (terminalCoefficient γ)) ∧
    Tendsto (fun s : ℝ => deriv γ s / (Real.exp s:ℂ)) atTop (𝓝 (terminalCoefficient γ)) := by
  obtain ⟨P,V,hV,h₀,ha,_,hp⟩ := endMap_local k hQ t
  obtain ⟨hn,ht,_⟩ := hγ.terminal_formula hk hd hQ hm hV h₀ ha hp
  have hg := (endFactor_differentiable k hQ t).continuousAt.tendsto.comp
    (hγ.inverse_limit hk hd hQ hm)
  rw [endFactor_zero k hQ] at hg
  have hv := ht.div hg one_ne_zero
  rw [div_one] at hv
  refine ⟨hn,ht,hv.congr' ?_⟩
  filter_upwards [hγ.end_velocity hk hd hQ hm] with s hs
  rw [hs.1.deriv,endDifferential,inv_div,div_right_comm]
  rfl

end HeunSpectralTrees.Geometry
