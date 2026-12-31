module

public import HeunSpectralTrees.Periods.Germ
public import HeunSpectralTrees.Periods.Growth
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniqueness of the exterior germ

No Laurent expansion, pole bound or mass normalization is required as input.
Both functions are assumed holomorphic outside some disk, and to solve the
same differential equation there.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Bornology Finset
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {f g : ℂ → ℂ} {z : ℂ}

theorem scaled_jet_derivative (hg : AnalyticAt ℂ g z) (hz : z ≠ 0) (r : ℕ) :
    HasDerivAt (fun t => scaledJet g t r)
      (((r : ℂ) * scaledJet g z r + scaledJet g z (r + 1)) / z) z := by
  have hd : DifferentiableAt ℂ (iteratedDeriv r g) z := by
    rw [iteratedDeriv_eq_iterate]
    exact (hg.iterated_deriv r).differentiableAt
  have hh := (hasDerivAt_pow r z).fun_mul hd.hasDerivAt
  unfold scaledJet
  rw [iteratedDeriv_succ]
  convert hh using 1
  cases r with
  | zero => simp; field_simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp

theorem lower_jet_differential_bound (hg : AnalyticAt ℂ g z) (hz : z ≠ 0)
    {L : ℝ} (hl : 1 ≤ L)
    (ht : ‖scaledJet g z k‖ ≤ L * ‖lowerJet k g z‖) :
    DifferentiableAt ℂ (lowerJet k g) z ∧
      ‖z‖ * ‖deriv (lowerJet k g) z‖ ≤ (k + L) * ‖lowerJet k g z‖ := by
  let D := fun r : Fin k => (((r.val : ℂ) * scaledJet g z r.val +
      scaledJet g z (r.val + 1)) / z)
  have hd : HasDerivAt (lowerJet k g) D z :=
    hasDerivAt_pi.mpr fun r => scaled_jet_derivative hg hz r.val
  refine ⟨hd.differentiableAt, ?_⟩
  have hp : 0 ≤ L := zero_le_one.trans hl
  rw [hd.deriv, ← norm_smul, pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  have hfirst : ‖(r.val : ℂ) * scaledJet g z r.val‖ ≤ (k : ℝ) * ‖lowerJet k g z‖ := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast r.isLt.le)
      (norm_le_pi_norm (lowerJet k g z) r) (norm_nonneg _) (Nat.cast_nonneg k)
  have hnext : ‖scaledJet g z (r.val + 1)‖ ≤ L * ‖lowerJet k g z‖ := by
    rcases (Nat.succ_le_iff.mpr r.isLt).eq_or_lt with hr | hr
    · rw [show r.val + 1 = k from hr]; exact ht
    · exact (norm_le_pi_norm (lowerJet k g z) ⟨r.val + 1, hr⟩).trans
        (le_mul_of_one_le_left (norm_nonneg _) hl)
  dsimp [D]
  rw [mul_div_cancel₀ _ hz, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hfirst hnext)

/-- A single-valued homogeneous solution has at worst a pole in the
coordinate x = 1/t. -/
theorem pf_meromorphic (hk : 2 ≤ k) (hQ : Q.natDegree = k + 1) (hm : Q.Monic)
    (hg : ∀ᶠ z in cobounded ℂ, AnalyticAt ℂ g z)
    (he : ∀ᶠ z in cobounded ℂ, pfOperator k Q g z = 0) :
    MeromorphicAt (fun x : ℂ => g x⁻¹) 0 := by
  obtain ⟨L, hl, hb⟩ := lower_weights_bounded hk hQ hm
  have h : ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ (lowerJet k g) z ∧
      ‖z‖ * ‖deriv (lowerJet k g) z‖ ≤ (k + L) * ‖lowerJet k g z‖ := by
    filter_upwards [hg, he, hb, eventually_ne_cobounded 0] with z ha hp hw hz
    exact lower_jet_differential_bound ha hz hl (highest_jet_bound hQ hz hp hw.1 hw.2)
  obtain ⟨n, C, hc⟩ := power_bound_of_scaled_derivative h
  refine meromorphic_inversion_of_power_bound (n := n) (C := C) ?_
  filter_upwards [hg, hc] with z ha hbound
  have h0 := norm_le_pi_norm (lowerJet k g z) ⟨0, by omega⟩
  exact ⟨ha.differentiableAt, (show ‖g z‖ ≤ ‖lowerJet k g z‖ by
    simpa [lowerJet, scaledJet] using h0).trans hbound⟩

theorem pf_homogeneous_zero (hk : 2 ≤ k) (hQ : Q.natDegree = k + 1) (hm : Q.Monic)
    (hg : ∀ᶠ z in cobounded ℂ, AnalyticAt ℂ g z)
    (he : ∀ᶠ z in cobounded ℂ, pfOperator k Q g z = 0) :
    ∀ᶠ z in cobounded ℂ, g z = 0 := by
  have h := meromorphic_homogeneous hk hQ hm (pf_meromorphic hk hQ hm hg he)
    (tendsto_inv₀_nhdsNE_zero.eventually he)
  simpa only [inv_inv] using tendsto_inv₀_cobounded'.eventually h

theorem pf_sub (k : ℕ) (Q : ℂ[X]) (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    pfOperator k Q (f - g) z = pfOperator k Q f z - pfOperator k Q g z := by
  unfold pfOperator
  rw [← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, mul_sub]

/-- At most one single-valued holomorphic solution germ for the given
right-hand side. -/
theorem pf_unique (hk : 2 ≤ k) (hQ : Q.natDegree = k + 1) (hm : Q.Monic)
    (hf : ∀ᶠ z in cobounded ℂ, AnalyticAt ℂ f z)
    (hg : ∀ᶠ z in cobounded ℂ, AnalyticAt ℂ g z)
    (he : ∀ᶠ z in cobounded ℂ, pfOperator k Q f z = pfOperator k Q g z) :
    f =ᶠ[cobounded ℂ] g := by
  have hs : ∀ᶠ z in cobounded ℂ, AnalyticAt ℂ (f - g) z :=
    (hf.and hg).mono fun _ h => h.1.sub h.2
  have hz : ∀ᶠ z in cobounded ℂ, pfOperator k Q (f - g) z = 0 := by
    filter_upwards [hf, hg, he] with z ha hb hc
    rw [pf_sub k Q ha hb, hc, sub_self]
  exact (pf_homogeneous_zero hk hQ hm hs hz).mono fun _ h => sub_eq_zero.mp h

end HeunSpectralTrees.Periods

