module

public import HeunSpectralTrees.Main.RayNonzero
public import HeunSpectralTrees.Main.RayWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The multiplier at the moving tip and at the leading roots -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Bornology
open scoped ComplexConjugate

variable {k : ℕ} {Q : ℂ[X]} {t z x : ℂ} {ξ : Fin (k+1) → ℂ} {F : ℂ → ℂ}

theorem weight_pow (hk : 0 < k) (Q : ℂ[X]) (t z : ℂ) :
    ‖metricWeight k Q t z‖^k = ‖Q.eval z/(z-t)‖^2 := by
  have hp : (density k Q t z)^k = ‖(z-t)/Q.eval z‖ := by
    rw [density,one_div,Real.rpow_inv_natCast_pow (norm_nonneg _) hk.ne']
  rw [metricWeight,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (density_nonneg ..),←pow_mul,mul_comm,pow_mul,inv_pow,hp,
    ← norm_inv,inv_div]

theorem multiplier_scaled (hk : 1 < k) (ht : z ≠ t) (Q : ℂ[X]) (D : ℂ → ℂ) :
    (‖z-t‖ * ‖multiplier k Q t D z‖)^k = ‖z-t‖^(k-2) * ‖Q.eval z‖^2 * ‖D z‖^k := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ht)
  rw [multiplier,norm_mul,RCLike.norm_conj,mul_pow,mul_pow,weight_pow (by omega : 0 < k),
    norm_div,div_pow,← mul_assoc,← mul_div_assoc, mul_div_right_comm,
    div_eq_mul_inv,← pow_sub₀ _ hn (by omega : 2 ≤ k)]

theorem multiplier_root (hk : 0 < k) (hx : x ≠ t) (hq : Q.eval x = 0)
    (ξ : Fin (k+1) → ℂ) (F : ℂ → ℂ) :
    Tendsto (fun z => ‖z-x‖ * ‖multiplier k Q t (rationalPart ξ t F) z‖)
      (𝓝[≠] x) (𝓝 0) := by
  have hr := pole_residue ξ F hx
  have hQ : ContinuousAt (fun z => Q.eval z/(z-t)) x :=
    Q.continuous.continuousAt.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hx)
  have h : Tendsto (fun z => ‖metricWeight k Q t z‖^k) (𝓝[≠] x) (𝓝 0) := by
    simp_rw [weight_pow hk]
    simpa [hq] using (hQ.continuousWithinAt (s := ({x}ᶜ))).tendsto.norm.pow 2
  have h₁ : Tendsto (fun z => ‖metricWeight k Q t z‖) (𝓝[≠] x) (𝓝 0) := by
    have hk' : 0 < (k:ℝ)⁻¹ := by positivity
    have hh := h.rpow_const (Or.inr hk'.le)
    rw [Real.zero_rpow hk'.ne'] at hh
    exact hh.congr fun z => Real.pow_rpow_inv_natCast (norm_nonneg _) hk.ne'
  have he := h₁.mul hr.norm
  rw [zero_mul] at he
  refine he.congr fun z => ?_
  rw [multiplier,norm_mul,norm_mul,RCLike.norm_conj]
  ring

theorem rational_continuous_tip (hξ : Q.roots = ↑(List.ofFn ξ)) (hq : Q.eval t ≠ 0)
    (ht : F t = 0) : ContinuousAt (rationalPart ξ t F) t := by
  unfold rationalPart
  simp only [ht,zero_div,sub_zero]
  have h (i : Fin (k+1)) : ContinuousAt (fun z => F (ξ i)/(z-ξ i)) t :=
    continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (labelled_ne hξ hq i))
  exact (tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto).div_const _

theorem multiplier_tip (hk : 1 < k) (hξ : Q.roots = ↑(List.ofFn ξ)) (hq : Q.eval t ≠ 0)
    (ht : F t = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝[≠] t,
      ‖z-t‖ * ‖multiplier k Q t (rationalPart ξ t F) z‖ ≤ B := by
  let D := rationalPart ξ t F
  let g (z : ℂ) := ‖z-t‖^(k-2) * ‖Q.eval z‖^2 * ‖D z‖^k
  have hD := rational_continuous_tip hξ hq ht
  have hg : ContinuousAt g t := (((continuousAt_id.sub continuousAt_const).norm.pow _).mul
    (Q.continuous.continuousAt.norm.pow _)).mul (hD.norm.pow _)
  have hp : 0 ≤ g t := by unfold g; positivity
  refine ⟨g t+1,by positivity,?_⟩
  filter_upwards [(hg.eventually (ge_mem_nhds (lt_add_one (g t)))).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hn
  have ha := multiplier_scaled hk (show z ≠ t from hn) Q D
  by_cases h : ‖z-t‖ * ‖multiplier k Q t D z‖ ≤ 1
  · exact h.trans (le_add_of_nonneg_left hp)
  exact (le_self_pow₀ (le_of_not_ge h) (by omega : k ≠ 0)).trans (ha.le.trans hz)

end HeunSpectralTrees.Energy
