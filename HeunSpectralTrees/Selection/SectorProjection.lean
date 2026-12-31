module

public import HeunSpectralTrees.Selection.SectorExterior
public import HeunSpectralTrees.Geometry.Projection
import Mathlib.Tactic.Linarith

/-!
# From a distant point off the terminal direction, the ray stays in a half-plane
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set
open scoped Real ComplexConjugate
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z w : ℂ} {γ : ℝ → ℂ}

theorem direction_norm_one (hz : z ≠ 0) : ‖unitDirection z‖ = 1 := by
  rw [unitDirection,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]

theorem distant_half_plane (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    {f : ℝ → ℂ} (hf : Tendsto (fun r ↦ f r / (Real.exp r:ℂ)) atTop (𝓝 z))
    (hz : z ≠ 0) (hne : unitDirection z ≠ terminalDirection γ) :
    ∀ᶠ r in atTop, ∃ a : ℂ, ∀ s ∈ Ici (0:ℝ), 0 < (a*(γ s-f r)).re := by
  let a := conj (terminalDirection γ - unitDirection z)
  obtain ⟨ha,hb⟩ := unit_separation (hγ.terminal_directions hk hd hQ hm).1
    (direction_norm_one hz) hne.symm
  obtain ⟨c,hc⟩ := lower_bound_of_atTop
    (Complex.continuous_re.comp (continuous_const.mul hγ.2.1))
    (hγ.projection_limit hk hd hQ hm ha)
  have hp : 0 < (-a * z).re := by
    apply positive_projection
    rw [neg_mul,Complex.neg_re]
    exact neg_pos.mpr hb
  have ht : Tendsto (fun r ↦ (-a * f r).re) atTop atTop := by
    have h := (Complex.continuous_re.continuousAt.tendsto.comp
      (hf.const_mul (-a))).pos_mul_atTop hp Real.tendsto_exp_atTop
    refine h.congr' (Eventually.of_forall fun r ↦ ?_)
    change (-a * (f r / (Real.exp r:ℂ))).re * Real.exp r = _
    rw [show ∀ (x : ℂ) (y : ℝ), x.re * y = (x * (y:ℂ)).re from fun x y ↦ by simp [Complex.mul_re], mul_assoc,div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne')]
  filter_upwards [ht.eventually (eventually_gt_atTop (-c))] with r hr
  refine ⟨a,fun s hs ↦ ?_⟩
  change -c < (-a*f r).re at hr
  rw [neg_mul,Complex.neg_re,neg_lt_neg_iff] at hr
  rw [mul_sub,Complex.sub_re]
  exact sub_pos.mpr (hr.trans_le (hc s hs))

theorem turnValue_phase (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∉ range γ) :
    phase (turnValue γ w) = terminalDirection γ / unitDirection (t-w) := by
  obtain ⟨A,hA,hf,hlim⟩ := turnValue_spec hγ hk hd hQ hm hw
  have h₀ : unitDirection (t-w) = phase (A 0) := by
    simpa only [hγ.1 _ le_rfl,phase] using hf 0 self_mem_Ici
  have h₁ : phase (A 0 + turnValue γ w) = terminalDirection γ :=
    tendsto_nhds_unique_of_eventuallyEq (continuous_phase.continuousAt.tendsto.comp hlim)
      ((hγ.terminal_directions hk hd hQ hm).2.1 w)
      ((eventually_ge_atTop 0).mono fun s hs ↦ (hf s hs).symm)
  rw [phase_add] at h₁
  rw [h₀,← h₁,mul_div_cancel_left₀ _ (phase_ne _)]

theorem turnValue_arg (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∉ range γ)
    {a : ℂ} (ha : ∀ s ∈ Ici (0:ℝ), 0 < (a*(γ s-w)).re)
    (hne : terminalDirection γ / unitDirection (t-w) ≠ -1) :
    turnValue γ w = (terminalDirection γ / unitDirection (t-w)).arg := by
  obtain ⟨A,hA,hf,hlim⟩ := turnValue_spec hγ hk hd hQ hm hw
  have he := turnValue_phase hγ hk hd hQ hm hw
  have ht : |turnValue γ w| ≤ π := by
    have h : ∀ᶠ s in atTop, |A s - A 0| ≤ π := by
      filter_upwards [eventually_ge_atTop 0] with s hs
      exact (halfPlane_turn isPreconnected_Ici (hγ.2.1.sub continuous_const).continuousOn
        hA hf ha hs self_mem_Ici).le
    simpa using le_of_tendsto (hlim.sub_const (A 0)).abs h
  rw [← he,phase,Complex.arg_exp_mul_I,eq_comm,toIocMod_eq_self]
  have h := abs_le.mp ht
  refine ⟨h.1.lt_of_ne ?_,by linarith⟩
  intro hh
  rw [← he,← hh,phase_neg_pi] at hne
  exact hne rfl

end HeunSpectralTrees.Selection
