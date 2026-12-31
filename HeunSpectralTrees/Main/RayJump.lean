module

public import HeunSpectralTrees.Main.RayScaled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # One-sided jump of the Cauchy field in the tangent frame -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex
open scoped Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ} {a : ℝ}

theorem normal_translation (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      leftPoint γ a ε ∉ range γ ∧ rightPoint γ a ε ∉ range γ ∧
      (∫ x, scaledJump (secantRatio γ a) a ε x) =
        deriv γ a * (rayField γ (leftPoint γ a ε) - rayField γ (rightPoint γ a ε)) := by
  obtain ⟨C,hC,hr⟩ := secant_bound hγ hk hd hQ hm ha
  obtain ⟨hg,hn⟩ := secant_regular hγ hk hd hQ hm ha
  have hv := hγ.velocity_ne_zero hk hd hQ hm ha
  let R := secantRatio γ a
  have he : R a = 1 := by unfold R; rw [secantRatio,dslope_same,div_self hv]
  have hc : ContinuousAt R a := continuousAt_const.div hg.continuousAt (hn _ ha.le)
  filter_upwards [quadratic_bound hC hr he hc,self_mem_nhdsWithin] with ε hε hε'
  change 0 < ε at hε'
  let p := leftPoint γ a ε
  let q := rightPoint γ a ε
  have h (u : ℝ) (hu : 0 ≤ u) : p ≠ γ u ∧ q ≠ γ u := by
    let x := (u-a)/ε
    have hu' : a+ε*x = u := by unfold x; field_simp; ring
    have hx := normal_kernel (γ := γ) (x := x) hε' (hn _ (hu' ▸ hu))
      (hε x (hu' ▸ hu))
    exact hu' ▸ And.intro hx.1 hx.2.1
  have hp : p ∉ range γ := by
    rintro ⟨s,hs⟩
    rcases le_total 0 s with h₀|h₀
    · exact (h s h₀).1 hs.symm
    rw [hγ.1 s h₀] at hs
    exact (h 0 le_rfl).1 (hs.symm.trans (hγ.1 0 le_rfl).symm)
  have hq' : q ∉ range γ := by
    rintro ⟨s,hs⟩
    rcases le_total 0 s with h₀|h₀
    · exact (h s h₀).2 hs.symm
    rw [hγ.1 s h₀] at hs
    exact (h 0 le_rfl).2 (hs.symm.trans (hγ.1 0 le_rfl).symm)
  refine ⟨hp,hq',?_⟩
  let g := (Ioi (0:ℝ)).indicator (fun u => 1/(p-γ u) - 1/(q-γ u))
  have hs (x : ℝ) : scaledJump R a ε x = (ε:ℂ)*deriv γ a*g (a+ε*x) := by
    unfold scaledJump g
    by_cases hx : 0 < a+ε*x
    · rw [ite_eq_left hx,indicator_of_mem (mem_Ioi.mpr hx)]
      exact (normal_kernel (γ := γ) hε' (hn _ hx.le) (hε x hx.le)).2.2.symm
    rw [ite_eq_right hx,indicator_of_notMem (mt mem_Ioi.mp hx),mul_zero]
  have hi := rayField_integrable hγ hk hd hQ hm hq (fun u hu => (h u hu.le).1)
  have hj := rayField_integrable hγ hk hd hQ hm hq (fun u hu => (h u hu.le).2)
  have hm' := Measure.integral_comp_mul_left (fun r => g (a+r)) ε
  rw [integral_add_left_eq_self,abs_of_pos (inv_pos.mpr hε'),real_smul,ofReal_inv] at hm'
  change (∫ x, scaledJump R a ε x) = deriv γ a * (rayField γ p - rayField γ q)
  simp_rw [hs]
  rw [integral_const_mul,hm']
  unfold g rayField
  rw [integral_indicator measurableSet_Ioi,integral_sub hi hj]
  have hne := ofReal_ne_zero.mpr hε'.ne'
  field_simp

theorem normal_jump (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) (ha : 0 < a) :
    Tendsto (fun ε => deriv γ a *
      (rayField γ (leftPoint γ a ε) - rayField γ (rightPoint γ a ε)))
      (𝓝[>] 0) (𝓝 ((-2*I)*(π:ℂ))) := by
  obtain ⟨C,hC,hr⟩ := secant_bound hγ hk hd hQ hm ha
  obtain ⟨hg,hn⟩ := secant_regular hγ hk hd hQ hm ha
  have hv := hγ.velocity_ne_zero hk hd hQ hm ha
  have he : secantRatio γ a a = 1 := by rw [secantRatio,dslope_same,div_self hv]
  have hc : ContinuousAt (secantRatio γ a) a := continuousAt_const.div hg.continuousAt (hn _ ha.le)
  exact (scaledJump_integral ha he hc (measurable_const.div hg.measurable) hC hr).congr'
    ((normal_translation hγ hk hd hQ hm hq ha).mono fun _ h => h.2.2)

end HeunSpectralTrees.Energy
