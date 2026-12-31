module

public import HeunSpectralTrees.Periods.Projection
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A common analytic branch for the band equation

The variables are v = τ^k/t and u = (1-τ^k)/t. In these coordinates the
projection is tangent to the identity and no division by 1-τ^k is needed.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Bornology Metric
open scoped Topology

def bandProjection (P : ℂ[X]) (x : ℂ × ℂ) : ℂ × ℂ :=
  (x.1, x.2 + x.1 * (P.eval x.2 - P.eval 0))

theorem bandProjection_analytic (P : ℂ[X]) :
    AnalyticAt ℂ (bandProjection P) 0 := by
  have h : AnalyticAt ℂ (fun x : ℂ × ℂ => P.eval x.2) 0 := analyticAt_snd.aeval_polynomial P
  exact analyticAt_fst.prod (analyticAt_snd.add (analyticAt_fst.mul (h.sub analyticAt_const)))

theorem bandProjection_fderiv (P : ℂ[X]) :
    fderiv ℂ (bandProjection P) 0 = (ContinuousLinearEquiv.refl ℂ (ℂ × ℂ)).toContinuousLinearMap := by
  have hf := hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))
  have hs := hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × ℂ))
  have h : AnalyticAt ℂ (fun x : ℂ × ℂ => P.eval x.2) 0 := analyticAt_snd.aeval_polynomial P
  have hd := hf.prodMk (hs.add (hf.mul (h.differentiableAt.hasFDerivAt.sub_const (P.eval 0))))
  unfold bandProjection
  refine hd.fderiv.trans ?_
  ext <;> simp

theorem bandProjection_inverse (P : ℂ[X]) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℂ × ℂ), f x + x.1 * (P.eval (f x) - P.eval 0) = x.2) ∧
      (∀ᶠ x in 𝓝 (0 : ℂ × ℂ), f (bandProjection P x) = x.2) := by
  let i := ContinuousLinearEquiv.refl ℂ (ℂ × ℂ)
  have hf := bandProjection_analytic P
  have hd : HasStrictFDerivAt (bandProjection P) i.toContinuousLinearMap 0 := by
    simpa only [bandProjection_fderiv] using hf.hasStrictFDerivAt
  let g := hd.localInverse (bandProjection P) i 0
  have h0 : bandProjection P 0 = 0 := by simp [bandProjection]
  have hg : AnalyticAt ℂ g (bandProjection P 0) :=
    (hd.toOpenPartialHomeomorph _).analyticAt_symm' (i := i)
      hd.mem_toOpenPartialHomeomorph_source hf (bandProjection_fderiv P)
  have hi : g (bandProjection P 0) = 0 := hd.localInverse_apply_image
  have hr : ∀ᶠ x in 𝓝 (bandProjection P 0), bandProjection P (g x) = x :=
    hd.eventually_right_inverse
  rw [h0] at hg hi hr
  refine ⟨fun x => (g x).2, analyticAt_snd.comp hg, by simp [hi], ?_, ?_⟩
  · filter_upwards [hr] with x hx
    have h₁ := congrArg Prod.fst hx
    change (g x).1 = x.1 at h₁
    have h₂ := congrArg Prod.snd hx
    simpa only [bandProjection, h₁] using h₂
  · filter_upwards [hd.eventually_left_inverse] with x hx
    exact congrArg Prod.snd hx


theorem small_root_local {P : ℂ[X]} (hP : P.eval 0 = 1) :
    ∃ (f : ℂ × ℂ → ℂ) (r : ℝ), 0 < r ∧ f 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), AnalyticAt ℂ f x ∧ ‖f x‖ < r ∧
        f x + x.1 * (P.eval (f x) - 1) = x.2 ∧
        1 + x.1 * P.derivative.eval (f x) ≠ 0 ∧ P.eval (f x) ≠ 0 ∧
        ∀ w : ℂ, ‖w‖ ≤ r → w + x.1 * (P.eval w - 1) = x.2 → w = f x := by
  obtain ⟨f, hf, h0, he, hi⟩ := bandProjection_inverse P
  obtain ⟨R, hR, hr⟩ := Metric.eventually_nhds_iff.mp hi
  refine ⟨f, R/2, half_pos hR, h0, ?_⟩
  have hm : ContinuousAt (fun x : ℂ × ℂ => 1 + x.1 * P.derivative.eval (f x)) 0 :=
    continuousAt_const.add (continuousAt_fst.mul ((P.derivative.hasDerivAt _).continuousAt.comp
      hf.continuousAt))
  have hn : ContinuousAt (fun x : ℂ × ℂ => P.eval (f x)) 0 :=
    (P.hasDerivAt _).continuousAt.comp hf.continuousAt
  filter_upwards [hf.eventually_analyticAt, he, hm.eventually_ne (by simp : _ ≠ (0 : ℂ)),
    hn.eventually_ne (by simp [h0,hP] : _ ≠ (0 : ℂ)),
    hf.continuousAt.norm.eventually (gt_mem_nhds (show ‖f 0‖ < R/2 by simpa [h0] using half_pos hR)),
    continuousAt_fst.norm.eventually (gt_mem_nhds
      (show ‖(0 : ℂ × ℂ).1‖ < R by simpa using hR))] with x ha ha' hb hc hd hx
  refine ⟨ha, hd, by simpa only [hP] using ha', hb, hc, ?_⟩
  intro w hw hw'
  have hj := @hr (x.1, w) (by
    rw [dist_zero_right, Prod.norm_def]
    exact max_lt hx (hw.trans_lt (half_lt_self hR)))
  have hk : bandProjection P (x.1, w) = x := by
    simp only [bandProjection, hP, hw', Prod.mk.eta]
  rw [hk] at hj
  exact hj.symm


def bandArgs (k : ℕ) (t τ : ℂ) : ℂ × ℂ := (τ ^ k * t⁻¹, (1 - τ ^ k) * t⁻¹)

theorem uniform_bandArgs (k : ℕ) {p : ℂ × ℂ → Prop} (hp : ∀ᶠ x in 𝓝 (0 : ℂ × ℂ), p x) :
    ∀ᶠ t in cobounded ℂ, ∀ τ : ℂ, ‖τ ^ k‖ ≤ 2 → p (bandArgs k t τ) := by
  obtain ⟨R, hR, hr⟩ := Metric.eventually_nhds_iff.mp hp
  have hs := (tendsto_inv₀_cobounded (α := ℂ)).norm
  rw [norm_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds (show 0 < R/3 by linarith))] with t ht
  intro τ hτ
  have h₁ : ‖1 - τ ^ k‖ ≤ 3 := by
    have h := norm_sub_le (1 : ℂ) (τ ^ k)
    rw [norm_one] at h
    linarith
  apply hr
  rw [dist_zero_right, Prod.norm_def]
  simp only [bandArgs, norm_mul]
  refine max_lt ?_ ?_
  · exact (mul_le_mul_of_nonneg_right hτ (norm_nonneg _)).trans_lt (by linarith)
  · exact (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans_lt (by linarith)

theorem bandArgs_equation {P : ℂ[X]} {k : ℕ} {t τ w : ℂ} (ht : t ≠ 0) :
    w + (bandArgs k t τ).1 * (P.eval w - 1) = (bandArgs k t τ).2 ↔
    t * w = 1 - τ ^ k * P.eval w := by
  unfold bandArgs
  dsimp only
  field_simp
  constructor <;> intro h <;> linear_combination h

end HeunSpectralTrees.Periods
