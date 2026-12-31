module

public import HeunSpectralTrees.Geometry.EndPatch
public import HeunSpectralTrees.Geometry.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Explicit outward comparison paths in the end coordinate -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Filter Polynomial Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t w x : ℂ} {P G : ℂ → ℂ} {r ρ : ℝ}

def endExtension (G : ℂ → ℂ) (w x : ℂ) : ℂ := (G (w * Complex.exp (-x)))⁻¹

theorem end_shrink (hw : w ∈ ball (0:ℂ) ρ) (hx : 0 ≤ x.re) :
    w * Complex.exp (-x) ∈ ball (0:ℂ) ρ := by
  rw [mem_ball,dist_zero_right] at hw ⊢
  rw [norm_mul,Complex.norm_exp,Complex.neg_re]
  exact (mul_le_of_le_one_right (norm_nonneg w)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))).trans_lt hw

theorem EndPatch.inverse_ne_zero (h : EndPatch k Q t P G r ρ)
    (hw : w ∈ ball (0:ℂ) ρ) (hn : w ≠ 0) : G w ≠ 0 := by
  intro he
  have h₁ := (h.2.2.2 _ hw).2.1
  rw [he,endMap,zero_mul] at h₁
  exact hn h₁.symm

theorem EndPatch.extend_chart (h : EndPatch k Q t P G r ρ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hw : w ∈ ball (0:ℂ) ρ) (hn : w ≠ 0) (hx : 0 ≤ x.re) :
    AnalyticAt ℂ (endExtension G w) x ∧
      density k Q t (endExtension G w x) * ‖deriv (endExtension G w) x‖ = 1 := by
  let W := fun z : ℂ => w * Complex.exp (-z)
  have hW : AnalyticAt ℂ W x := analyticAt_const.mul analyticAt_id.neg.cexp'
  have hW' : HasDerivAt W (-W x) x := by
    simpa only [W,mul_neg_one,mul_neg,mul_one,Pi.neg_apply] using ((hasDerivAt_id' x).neg.cexp.const_mul w)
  have h₀ : W x ∈ ball (0:ℂ) ρ := end_shrink hw hx
  have h₁ : G (W x) ≠ 0 := h.inverse_ne_zero h₀ (mul_ne_zero hn (Complex.exp_ne_zero _))
  obtain ⟨hg,he,hp⟩ := h.2.2.2 _ h₀
  have ha : AnalyticAt ℂ (G ∘ W) x := hg.comp hW
  refine ⟨ha.inv h₁,?_⟩
  let d := deriv (G ∘ W) x
  have hZ : HasDerivAt (G ∘ W) d x := ha.differentiableAt.hasDerivAt
  have hT : HasDerivAt (endMap P ∘ (G ∘ W)) (-W x) x := by
    refine hW'.congr_of_eventuallyEq ?_
    filter_upwards [hW.continuousAt.eventually (isOpen_ball.mem_nhds h₀)] with z hz
    exact (h.2.2.2 _ hz).2.1
  have hd' : Complex.exp (P (G (W x))) * endFactor k Q t (G (W x)) * d = -W x :=
    ((endMap_deriv hQ hp).comp x hZ).unique hT
  have hv : endFactor k Q t (G (W x)) * d = -G (W x) := by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (P (G (W x))))
    rw [← mul_assoc,hd',mul_neg,mul_comm]
    exact congrArg Neg.neg he.symm
  have hD : deriv (endExtension G w) x = -d / (G (W x))^2 := (hZ.inv h₁).deriv
  have hE : endDifferential k Q t (endExtension G w x) * deriv (endExtension G w) x = 1 := by
    rw [hD,endDifferential]
    change endFactor k Q t ((G (W x))⁻¹)⁻¹ / (G (W x))⁻¹ * (-d / (G (W x))^2) = 1
    rw [inv_inv]
    field_simp
    linear_combination -hv
  have hNe : endExtension G w x ≠ 0 := inv_ne_zero h₁
  rw [← density_of_kth_power hk (endDifferential_pow hk hd t hNe),← norm_mul,hE,norm_one]

theorem EndPatch.extend_cost (h : EndPatch k Q t P G r ρ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hw : w ∈ ball (0:ℂ) ρ) (hn : w ≠ 0) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    distanceTo k Q t (endExtension G w u) {endExtension G w v} ≤ v-u := by
  have h₀ : ‖(v:ℂ)-(u:ℂ)‖ = v-u := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr huv)]
  rw [← h₀]
  apply flat_inverse_segment (G := endExtension G w)
  rintro _ ⟨a,b,ha,hb,_,rfl⟩
  apply h.extend_chart hk hd hQ hw hn
  simp only [Complex.real_smul,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb (hu.trans huv))

end HeunSpectralTrees.Geometry
