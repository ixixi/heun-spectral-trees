module

public import HeunSpectralTrees.Main.Angle
public import HeunSpectralTrees.Main.OutgoingPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Uniqueness of the outward shortest ray -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Bornology Geometry Set
variable {k : ℕ} (A : Operator k) {γ : ℝ → ℂ} {t : ℂ}

theorem power_ratio (ht : t ≠ 0) {s : ℝ} (hz : γ s ≠ 0) (hn : γ s ≠ t)
    (he : A.outgoingPhase t γ s = 1) :
    ((γ s-t)/γ s) ^ (coneExponent k : ℂ) =
      departureRatio t γ s / A.branchValue (γ s)⁻¹ := by
  have hu : (γ s-t)/γ s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hn) hz
  have h₁ : t / γ s / t = (γ s)⁻¹ := by field_simp
  have h₂ : 1-t/γ s = (γ s-t)/γ s := by rw [sub_div,div_self hz]
  rw [outgoingPhase,outgoing,h₁,h₂] at he
  have hv := right_ne_zero_of_mul (he.trans_ne one_ne_zero)
  have hb := right_ne_zero_of_mul (div_ne_zero_iff.mp (left_ne_zero_of_mul
    (he.trans_ne one_ne_zero))).1
  rw [eq_div_iff hb,coneExponent,Complex.ofReal_add,Complex.ofReal_one,one_div,
    Complex.ofReal_inv,Complex.ofReal_natCast,Complex.cpow_add _ _ hu,Complex.cpow_one,
    departureRatio]
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hz] at he
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff hz hv]
  linear_combination (γ s-t) * he

theorem outward_direction (hk : 1 < k) (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hγ : IsShortestRay k (A.Q k) t γ) (ht : t ≠ 0) (hq : (A.Q k).eval t ≠ 0)
    (hr : ∀ s, ‖t‖ ≤ ‖γ s‖)
    (he : ∀ s : ℝ, 0 < s → A.outgoingPhase t γ s = 1)
    (ha : AnalyticAt ℂ A.branchValue t⁻¹) (hp : 0 < (A.branchValue t⁻¹).re) :
    Tendsto (fun s => unitDirection (γ s-t)) (𝓝[>] 0)
      (𝓝 ((1/unitDirection (A.branchValue t⁻¹))^((coneExponent k : ℂ)⁻¹) * unitDirection t)) := by
  have hn : A.branchValue t⁻¹ ≠ 0 := fun e => by rw [e,Complex.zero_re] at hp; exact hp.false
  have hc := coneExponent_pos k
  have hh := unitDirection_limit (hγ.ratio_limit A.pos A.degree_top A.monic hm hq)
    (Complex.ofReal_ne_zero.mpr hc.ne')
  rw [show unitDirection (coneExponent k:ℂ) = 1 by
    rw [unitDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,
      div_self (Complex.ofReal_ne_zero.mpr hc.ne')]] at hh
  have hb := unitDirection_limit (ha.continuousAt.tendsto.comp (hγ.tendsto_start.inv₀ ht)) hn
  have hd := hh.div hb (direction_ne_zero hn)
  have hs : 1/unitDirection (A.branchValue t⁻¹) ∈ Complex.slitPlane := by
    apply Or.inl
    rw [one_div,Complex.inv_re]
    exact div_pos (direction_re_pos hp) (Complex.normSq_pos.mpr (direction_ne_zero hn))
  have hc' := hd.cpow (tendsto_const_nhds (x:=(coneExponent k : ℂ)⁻¹)) hs
  refine (hc'.mul (unitDirection_limit hγ.tendsto_start ht)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hz := norm_pos_iff.mp ((norm_pos_iff.mpr ht).trans_le (hr s))
  have hnt := (hγ.regular A.pos A.degree_top hm hs').1
  have hu : (γ s-t)/γ s ≠ 0 := div_ne_zero (sub_ne_zero.mpr hnt) hz
  have ht' : 0 ≤ ((γ s-t)/γ s).re := by
    rw [sub_div,div_self hz,Complex.sub_re,Complex.one_re]
    refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hz),one_mul]
    exact hr s
  simp only [Function.comp_apply,Pi.div_apply]
  rw [unitDirection_div _ hs', ← direction_div, ← A.power_ratio ht hz hnt (he s hs'),
    direction_undo hk hu ht',direction_div,div_mul_cancel₀ _ (direction_ne_zero hz)]

theorem no_outer_tie_at (hk : 1 < k) (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hr : ∀ γ : ℝ → ℂ, IsShortestRay k (A.Q k) t γ → ∀ s, ‖t‖ ≤ ‖γ s‖)
    (he : ∀ γ : ℝ → ℂ, IsShortestRay k (A.Q k) t γ →
      ∀ s : ℝ, 0 < s → A.outgoingPhase t γ s = 1)
    (ht : t ≠ 0) (hb : ∀ w : ℂ, ‖w‖ ≤ 1 →
      AnalyticAt ℂ A.branchValue (w/t) ∧ ‖A.branchValue (w/t) - 1‖ < 1/2)
    (hn : (A.Q k).eval t ≠ 0) :
    (A.Q k).eval t ≠ 0 ∧ ¬ IsTie k (A.Q k) t := by
  have hf := hb 1 (by simp)
  rw [one_div] at hf
  have hp : 0 < (A.branchValue t⁻¹).re := by
    have hl := (neg_le_abs (A.branchValue t⁻¹-1).re).trans (Complex.abs_re_le_norm _)
    rw [Complex.sub_re,Complex.one_re] at hl
    linarith [hf.2]
  exact ⟨hn,not_isTie_of_direction A.pos A.degree_top A.monic hm hn
    (fun γ hγ => A.outward_direction hk hm hγ ht hn (hr γ hγ) (he γ hγ) hf.1 hp)⟩

theorem no_outer_tie (hk : 1 < k) (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    ∀ᶠ t in cobounded ℂ, (A.Q k).eval t ≠ 0 ∧ ¬ IsTie k (A.Q k) t := by
  filter_upwards [A.exterior_radius hm,A.phase_one hm,eventually_ne_cobounded 0,
    A.branchValue_uniform 1,eventually_cobounded_le_norm (endRadius (A.Q k) 0)]
    with t hr he ht hb hq
  exact A.no_outer_tie_at hk hm hr he ht hb (eval_ne_zero_outside A.monic.ne_zero hq)

end HeunSpectralTrees.Operator
