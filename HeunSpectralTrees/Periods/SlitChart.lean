module

public import HeunSpectralTrees.Periods.Product
public import HeunSpectralTrees.Periods.MoveIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outgoing radial integral in a region cut along segments -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set Complex
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {M : Multiset ℂ}

def slitChart (M : Multiset ℂ) (t : ℂ) : Prop :=
  t ≠ 0 ∧ ∀ ξ ∈ M, 1-ξ/t ∈ slitPlane

def slitFactor (k : ℕ) (M : Multiset ℂ) (a : ℂ × ℂ) :=
  radialProduct k M ((1-a.2^k)/a.1)

def slitDensity (k : ℕ) (M : Multiset ℂ) (a : ℂ × ℂ) :=
  (a.1 * slitFactor k M a)⁻¹

def slitPeriod (k : ℕ) (M : Multiset ℂ) (t : ℂ) :=
  ∫ x : ℝ, slitDensity k M (t,x) ∂pathMeasure

theorem slitChart_eventually (h : slitChart M t) : ∀ᶠ u in 𝓝 t, slitChart M u := by
  have hf : ∀ᶠ u in 𝓝 t, ∀ ξ ∈ (M.toFinset : Set ℂ), 1-ξ/u ∈ slitPlane := by
    apply (M.toFinset.finite_toSet.eventually_all).mpr
    intro ξ hξ
    have h₀ := h.2 ξ (Multiset.mem_toFinset.mp hξ)
    have hc : ContinuousAt (fun u => 1-ξ/u) t :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id h.1)
    exact hc.tendsto.eventually (isOpen_slitPlane.eventually_mem h₀)
  filter_upwards [hf,continuousAt_id.eventually_ne h.1] with u hu hu₀
  exact ⟨hu₀,fun ξ hξ => hu _ (Multiset.mem_toFinset.mpr hξ)⟩

theorem slit_step (k : ℕ) {ξ : ℂ} (h : 1-ξ/t ∈ slitPlane) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    1-((1-(x:ℂ)^k)/t)*ξ ∈ slitPlane := by
  let r := x^k
  have hr : r ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hr' : 0 ≤ r := pow_nonneg hx.1 _
  have he : 1-((1-(x:ℂ)^k)/t)*ξ = (r:ℂ)+(1-r)*(1-ξ/t) := by
    simp only [r,ofReal_pow,div_eq_mul_inv]
    ring
  rw [he]
  rcases hr.eq_or_lt with eq|hl
  · simp [eq]
  have hp := sub_pos.mpr hl
  rcases mem_slitPlane_iff.mp h with h₁|h₁
  · left
    rw [add_re,mul_re,sub_re,sub_im,one_re,one_im,ofReal_re,ofReal_im,sub_zero,zero_mul,sub_zero]
    exact add_pos_of_nonneg_of_pos hr' (mul_pos hp h₁)
  · right
    have he₁ : ((1:ℂ)-r).im = 0 := by simp
    have he₂ : ((1:ℂ)-r).re = 1-r := by simp
    rw [add_im,mul_im,he₁,he₂,ofReal_im,zero_add,zero_mul,add_zero]
    exact mul_ne_zero hp.ne' h₁

theorem slit_factor_regular (k : ℕ) (h : slitChart M t) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℂ (slitFactor k M) (t,x) ∧ slitFactor k M (t,x) ≠ 0 := by
  induction M using Multiset.induction_on with
  | empty =>
    have he : slitFactor k 0 = fun _ => 1 := by funext z; simp [slitFactor,radialProduct]
    rw [he]
    exact ⟨analyticAt_const,one_ne_zero⟩
  | cons ξ s ih =>
    obtain ⟨ha,hn⟩ := ih ⟨h.1,fun a hh => h.2 _ (Multiset.mem_cons_of_mem hh)⟩
    have h₀ := slit_step k (h.2 ξ (Multiset.mem_cons_self _ _)) hx
    let g := fun a : ℂ × ℂ => 1-((1-a.2^k)/a.1)*ξ
    have hg : AnalyticAt ℂ g (t,(x:ℂ)) := analyticAt_const.sub
      (((analyticAt_const.sub (analyticAt_snd.pow k)).div analyticAt_fst h.1).mul analyticAt_const)
    have hp : AnalyticAt ℂ (fun a => g a ^ (k:ℂ)⁻¹) (t,(x:ℂ)) := hg.cpow analyticAt_const h₀
    have he : slitFactor k (ξ::ₘs) = fun a => g a ^ (k:ℂ)⁻¹ * slitFactor k s a := by
      funext a
      simp only [slitFactor,radialProduct,g,Multiset.map_cons,Multiset.prod_cons]
    rw [he]
    exact ⟨hp.mul ha,mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero h₀))) hn⟩

end HeunSpectralTrees.Periods
