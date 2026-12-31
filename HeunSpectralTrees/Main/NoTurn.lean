module

public import HeunSpectralTrees.Main.Turning
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Exclusion of radial minima away from the roots -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Metric Bornology Set Polynomial Geometry
variable {k : ℕ} (A : Operator k) {γ : ℝ → ℂ} {s : ℝ} {t : ℂ}

theorem no_turn (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hγ : IsShortestRay k (A.Q k) t γ) (hs : 0 < s) (hz : ‖γ s‖ < ‖t‖)
    (hQ : (k:ℝ) + 1/2 < (γ s * (A.Q k).derivative.eval (γ s) / (A.Q k).eval (γ s)).re)
    (hmin : IsLocalMin (fun x => ‖γ x‖^2) s) : False := by
  have he := hmin.hasDerivAt_eq_zero (A.norm_derivative hm hγ hs)
  have hp (x : ℝ) (hx : 0 < x) : 0 < 2 * ‖deriv γ x‖^2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (hγ.velocity_ne_zero A.pos A.degree_top A.monic hm hx)))
  have hv : radialVelocity γ s = 0 := (mul_eq_zero.mp he).resolve_left (hp s hs).ne'
  have hv' := (A.radialVelocity_derivative hm hγ hs).differentiableAt.hasDerivAt
  have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp hv').2
  have hn := hl.eventually (gt_mem_nhds (A.radialVelocity_negative hm hγ hs hz hQ))
  have he' : ∀ᶠ x in 𝓝[>] s, ‖γ s‖^2 ≤ ‖γ x‖^2 :=
    (show ∀ᶠ x in 𝓝 s, ‖γ s‖^2 ≤ ‖γ x‖^2 from hmin).filter_mono nhdsWithin_le_nhds
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hn.and he')
  have hb₁ := (hb' (right_mem_Ioc.mpr hb)).2
  obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_slope (fun x => ‖γ x‖^2) hb
    (hγ.2.1.norm.pow 2).continuousOn
    (fun x hx => (A.norm_derivative hm hγ (hs.trans hx.1)).differentiableAt.differentiableWithinAt)
  have hc₀ := hs.trans hc.1
  have h := (hb' (Ioo_subset_Ioc_self hc)).1
  change slope (radialVelocity γ) s c < 0 at h
  rw [slope_def_field,hv,sub_zero,div_lt_iff₀ (sub_pos.mpr hc.1),zero_mul] at h
  rw [(A.norm_derivative hm hγ hc₀).deriv] at hc'
  exact (mul_neg_of_pos_of_neg (hp c hc₀) h).not_ge
    (by rw [hc']; exact div_nonneg (sub_nonneg.mpr hb₁) (sub_nonneg.mpr hb.le))

theorem turn_bound_of_ratio {R : ℝ}
    (hh : ∀ z : ℂ, R < ‖z‖ →
      (k:ℝ) + 1/2 < (z * (A.Q k).derivative.eval z / (A.Q k).eval z).re)
    (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hγ : IsShortestRay k (A.Q k) t γ) (hr : ∀ s, R < ‖γ s‖) (s : ℝ) : ‖t‖ ≤ ‖γ s‖ := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop s).and
    ((hγ.escape A.pos A.degree_top A.monic hm).eventually (eventually_gt_atTop ‖t‖))).exists
  have hs : 0 < s := lt_of_not_ge fun e => h.ne (by rw [hγ.1 _ e])
  obtain ⟨a,ha,ha'⟩ := (isCompact_Icc (a:=0) (b:=b)).exists_isMinOn
    ⟨s,hs.le,hb.le⟩ hγ.2.1.norm.continuousOn
  have hah : ‖γ a‖ < ‖t‖ := (ha' (show s ∈ Icc 0 b from ⟨hs.le,hb.le⟩)).trans_lt h
  have ha₀ : 0 < a := lt_of_not_ge fun e => hah.ne (by rw [hγ.1 _ e])
  have hab := ha.2.lt_of_ne (fun e => by subst a; exact hah.not_ge hb'.le)
  refine A.no_turn hm hγ ha₀ hah ?_ ?_
  · exact hh _ (hr a)
  filter_upwards [Icc_mem_nhds ha₀ hab] with x hx
  exact pow_le_pow_left₀ (norm_nonneg _) (ha' hx) 2

theorem turn_bound :
    ∃ R : ℝ, 0 < R ∧ ∀ (t : ℂ) (γ : ℝ → ℂ), (∀ z, (A.Q k).rootMultiplicity z < k) →
      IsShortestRay k (A.Q k) t γ → (∀ s, R < ‖γ s‖) → ∀ s, ‖t‖ ≤ ‖γ s‖ := by
  have hbnd := A.ratio_near_degree
  rw [Filter.Eventually, ← isCobounded_def, ← isBounded_compl_iff,
    isBounded_iff_forall_norm_le] at hbnd
  obtain ⟨R,hR⟩ := hbnd
  refine ⟨max R 1, lt_max_of_lt_right zero_lt_one,?_⟩
  intro t γ hm hγ hr s
  refine A.turn_bound_of_ratio (R:=max R 1) ?_ hm hγ hr s
  intro z hz
  by_contra hbad
  exact ((le_max_left _ _).trans_lt hz).not_ge (hR z hbad)

end HeunSpectralTrees.Operator
