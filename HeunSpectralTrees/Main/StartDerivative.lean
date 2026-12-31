module

public import HeunSpectralTrees.Main.StartSlope
public import HeunSpectralTrees.Geometry.SimpleTip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Equality in the metric slope bound singles out the velocity -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open MeasureTheory Set Filter Metric Polynomial Geometry
open scoped Interval Topology NNReal

variable {k : ℕ} {P : ℂ[X]} {t a : ℂ} {γ δ : ℝ → ℂ}

theorem start_along_ray (hk : 0 < k) (ht : ∀ᶠ z in 𝓝 t, RegularStart k P z)
    (hγ : IsShortestRay k (moving P t) t γ) :
    ∀ᶠ s in 𝓝[>] 0, startHeight k P (γ s) = startHeight k P t + s := by
  have h₀ := ht.self_of_nhds
  have he : Tendsto γ (𝓝[>] 0) (𝓝 t) := by
    simpa only [hγ.1 0 le_rfl] using (hγ.2.1.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [he.eventually ht,self_mem_nhdsWithin] with s hs h
  have hr := h₀.calibration hs hk hγ (s := s) (le_of_lt h)
  rw [distanceTo_self,add_zero] at hr
  have hl := hs.bound h₀ hk
  have hd := hγ.2.2.1 0 s le_rfl (le_of_lt h)
  rw [hγ.1 0 le_rfl,sub_zero] at hd
  rw [hd] at hl
  exact le_antisymm hl hr

theorem start_velocity (hk : 0 < k) (ht : ∀ᶠ z in 𝓝 t, RegularStart k P z)
    (hd : DifferentiableAt ℝ (startHeight k P) t)
    (hγ : IsShortestRay k (moving P t) t γ) :
    ∃ a : ℂ, a ≠ 0 ∧ a^k = P.eval t ∧ Tendsto (tipPosition k k t γ) (𝓝[>] 0) (𝓝 a) ∧
      fderiv ℝ (startHeight k P) t a = 1 := by
  have h := ht.self_of_nhds
  have hm : moving P t = (X-C t)^1 * P := by rw [pow_one]; rfl
  obtain ⟨a,ha,hp,hx⟩ := hγ.tip_coefficient hk h.degree h.monic h.mult hm h.nonzero
    (show 1+k=k+1 by omega) hk
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [div_self hk',one_pow,one_mul] at hp
  refine ⟨a,ha,hp,hx,?_⟩
  have hv := (hγ.simple_velocity hk h.degree h.monic h.mult hm h.nonzero hx).1
  have h₀ := hγ.1 0 le_rfl
  have hδ : HasDerivWithinAt γ a (Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    apply hv.congr'
    filter_upwards with s
    simp [slope, h₀, Complex.real_smul, div_eq_mul_inv,mul_comm]
  have h₁ := hd.hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hδ h₀.symm
  have h₂ : HasDerivWithinAt (startHeight k P ∘ γ) 1 (Ioi 0) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_add (startHeight k P t)).hasDerivWithinAt.congr_of_eventuallyEq
      (start_along_ray hk ht hγ) (by simp [h₀])
  exact (h₁.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
    (h₂.derivWithin (uniqueDiffWithinAt_Ioi _))

theorem unique_regular_ray (hk : 0 < k) (ht : ∀ᶠ z in 𝓝 t, RegularStart k P z)
    (hd : DifferentiableAt ℝ (startHeight k P) t) :
    ¬ IsTie k (moving P t) t := by
  rintro ⟨γ,δ,hγ,hδ,hne⟩
  obtain ⟨a,ha,he,hx,ha'⟩ := start_velocity hk ht hd hγ
  obtain ⟨b,hb,hf,hy,hb'⟩ := start_velocity hk ht hd hδ
  have d : flatDensity k P t = ‖a‖⁻¹ := by
    rw [flatDensity,← he, norm_inv,norm_pow,← inv_pow,one_div,
      Real.pow_rpow_inv_natCast (by positivity) hk.ne']
  have d' : flatDensity k P t = ‖b‖⁻¹ := by
    rw [flatDensity,← hf, norm_inv,norm_pow,← inv_pow,one_div,
      Real.pow_rpow_inv_natCast (by positivity) hk.ne']
  have e : ‖a‖ = ‖b‖ := inv_injective (d.symm.trans d')
  have hD := start_slope_bound hk ht
  rw [d] at hD
  have hp := ((fderiv ℝ (startHeight k P) t).le_opNorm (a+b)).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  rw [map_add,ha',hb', Real.norm_eq_abs,abs_of_pos (by norm_num),
    le_inv_mul_iff₀ (norm_pos_iff.mpr ha)] at hp
  have hs := pow_le_pow_left₀ (by positivity) hp 2
  have hP := parallelogram_law_with_norm ℝ a b
  rw [← e] at hP
  have hab : a = b := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a-b)]))
  subst b
  have h := ht.self_of_nhds
  have hm : moving P t = (X-C t)^1 * P := by rw [pow_one]; rfl
  apply hne
  apply hγ.eq_of_tip_coefficient hδ hk h.degree h.monic h.mult hm h.nonzero
    (show 1+k=k+1 by omega) hk _ hx hy
  simp [div_self (show (k:ℂ) ≠ 0 by exact_mod_cast hk.ne'),he]

end HeunSpectralTrees.Planar
