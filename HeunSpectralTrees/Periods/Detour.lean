module

public import HeunSpectralTrees.Periods.Chord
public import HeunSpectralTrees.Periods.TransportedPF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A detour in the radial chart for every large parameter

The endpoints lie on distinct sheets at infinity and the projected arc
avoids the parameter, so it can be kept fixed during local transport.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t v : ℂ} {x : ℝ}

def detourW (k : ℕ) (v t u : ℂ) := (1 - chord v u ^ k)/t

def detourZ (k : ℕ) (v t : ℂ) (x : ℝ) := (detourW k v t x)⁻¹

def detourY (k : ℕ) (Q : ℂ[X]) (v t : ℂ) (x : ℝ) :=
  chord v x * detourW k v t x / rootFactor k Q (detourW k v t x)

theorem detourW_analytic (k : ℕ) (v t u : ℂ) (ht : t ≠ 0) :
    AnalyticAt ℂ (detourW k v t) u :=
  (analyticAt_const.sub ((chord_analytic _ _).pow k)).div analyticAt_const ht

theorem detourW_ne (hk : 2 ≤ k) (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) (ht : t ≠ 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) : detourW k v t x ≠ 0 := by
  refine div_ne_zero (sub_ne_zero.mpr ?_) ht
  intro he
  have hn : ‖chord v x ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (chord_norm_lt hv hb hx) (by omega)
  simp [← he] at hn

theorem detour_gap (hk : 2 ≤ k) (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) (ht : t ≠ 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    detourZ k v t x - t = chord v x ^ k / detourW k v t x := by
  have hn := detourW_ne hk hv hb ht hx
  apply (eq_div_iff hn).mpr
  rw [detourZ, sub_mul, inv_mul_cancel₀ hn, detourW, mul_div_cancel₀ _ ht, sub_sub_cancel]

theorem detour_region (k : ℕ) (hQ : Q.Monic) (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) :
    ∀ᶠ t in cobounded ℂ, ∀ x ∈ Icc (0 : ℝ) 1, rootRegion k Q (detourW k v t x) := by
  filter_upwards [eventually_rootRegion k hQ 2] with s hs
  intro u hu
  apply hs
  apply (norm_sub_le _ _).trans
  rw [norm_one, norm_pow]
  linarith [pow_le_one₀ (norm_nonneg _) (chord_norm_le hv hb hu) (n := k)]

theorem detour_cover (hk : 2 ≤ k) (hd : Q.natDegree = k+1)
    (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) (ht : t ≠ 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hR : rootRegion k Q (detourW k v t x)) :
    Q.eval (detourZ k v t x) * detourY k Q v t x ^ k = detourZ k v t x - t := by
  have hn := detourW_ne hk hv hb ht hx
  have hm := hR.nonzero (by omega : 0 < k)
  let _ : Invertible (detourW k v t x)⁻¹ := invertibleOfNonzero (inv_ne_zero hn)
  have hr := eval₂_reverse_mul_pow (RingHom.id ℂ) (detourW k v t x)⁻¹ Q
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, hd, ← rootFactor_pow (by omega : 0 < k)] at hr
  rw [detour_gap hk hv hb ht hx, detourZ, detourY, ← hr, div_pow, mul_pow, pow_succ, inv_pow]
  field_simp

theorem detourZ_diff (hk : 2 ≤ k) (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) (ht : t ≠ 0)
    (hx : x ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (detourZ k v t) x :=
  (((detourW_analytic k v t x ht).differentiableAt.inv (detourW_ne hk hv hb ht hx)).hasDerivAt.comp_ofReal).differentiableAt


theorem detourY_continuous (hk : 2 ≤ k) (ht : t ≠ 0)
    (hR : ∀ x ∈ Icc (0 : ℝ) 1, rootRegion k Q (detourW k v t x)) :
    ContinuousOn (detourY k Q v t) (Ioo 0 1) := by
  intro x hx
  have hw := (detourW_analytic k v t x ht).continuousAt
  have hr := hR x (mem_Icc_of_Ioo hx)
  have hc := ((chord_analytic v x).continuousAt.mul hw).div
    ((rootFactor_analytic k hr.1).continuousAt.comp hw) (hr.nonzero (by omega))
  apply ContinuousAt.continuousWithinAt
  exact hc.tendsto.comp (Complex.continuous_ofReal.tendsto x)

theorem detour_limits (hk : 2 ≤ k) (hv : ‖v‖ = 1) (hb : v ^ 2 ≠ 1) (ht : t ≠ 0)
    (hQ : Q.Monic) (l : Filter ℝ) (hl : Ioo (0 : ℝ) 1 ∈ l)
    {a : ℝ} (ha : Tendsto id l (𝓝 a)) (hp : chord v a ^ k = 1) :
    Tendsto (detourZ k v t) l (cobounded ℂ) ∧
    Tendsto (fun u => detourZ k v t u * detourY k Q v t u) l (𝓝 (chord v a)) := by
  have hu : Tendsto Complex.ofReal l (𝓝 (a : ℂ)) := (Complex.continuous_ofReal.tendsto a).comp ha
  have hw : Tendsto (fun u : ℝ => detourW k v t u) l (𝓝 0) := by
    have hh := (detourW_analytic k v t a ht).continuousAt.tendsto.comp hu
    rw [show detourW k v t a = 0 by rw [detourW, hp, sub_self, zero_div]] at hh
    exact hh
  have hg := (rootFactor_analytic k (show Q.reverse.eval 0 ∈ Complex.slitPlane by
    rw [eval_zero_reverse hQ]; exact Complex.one_mem_slitPlane)).continuousAt.tendsto.comp hw
  rw [show rootFactor k Q 0 = 1 by simp [rootFactor, eval_zero_reverse hQ]] at hg
  constructor
  · apply tendsto_inv₀_nhdsNE_zero.comp (f := fun u : ℝ => detourW k v t u)
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hw, ?_⟩
    filter_upwards [hl] with u h
    exact detourW_ne hk hv hb ht h
  · have hh := ((chord_analytic v a).continuousAt.tendsto.comp hu).div hg one_ne_zero
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [hl] with u h
    simp only [detourZ, detourY, Pi.div_apply, Function.comp_apply, ← mul_div_assoc, mul_comm (chord v u),
      inv_mul_cancel_left₀ (detourW_ne hk hv hb ht h)]

end HeunSpectralTrees.Periods
