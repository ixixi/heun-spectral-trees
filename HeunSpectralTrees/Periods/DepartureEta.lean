module

public import HeunSpectralTrees.Periods.StartEta

/-! # The differential period along the initial part of a minimizing ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {t : ℂ} {Q : ℂ[X]} {γ : ℝ → ℂ} {r R : ℝ}

theorem departure_eta (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hR : 0 < R)
    (hi : IntegrableOn (fun s => 1/(γ s-t)) (Ioi 0)) :
    ∀ᶠ (s : ℝ) in 𝓝[>] 0, ∀ (G F : ℂ → ℂ),
      (∀ z ∈ closedBall t R, AnalyticAt ℂ F z ∧ Q.eval z * F z ^ k = 1) →
      tipY k (γ s) G F t 1 = (deriv γ s)⁻¹ → tipC k (γ s) G F t =
        (k:ℂ)⁻¹ * ∫ x in (0:ℝ)..s, 1/(γ x-t) := by
  let r := min (1:ℝ) R
  have hr : 0 < r := lt_min zero_lt_one hR
  have hg : Tendsto γ (𝓝 (0:ℝ)) (𝓝 t) := hγ.1 0 le_rfl ▸ hγ.2.1.continuousAt.tendsto
  have hb : ∀ᶠ x in 𝓝 (0:ℝ), γ x ∈ ball t R ∧ ‖γ x-t‖ < r^k := by
    filter_upwards [hg.eventually (ball_mem_nhds t hR),
      hg.eventually (ball_mem_nhds t (pow_pos hr k))] with x hx hx'
    rw [dist_eq_norm] at hx'
    exact ⟨hx,hx'⟩
  obtain ⟨d,hδ,hb'⟩ := Metric.eventually_nhds_iff.mp hb
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  have hu (x : ℝ) (hx : x ∈ Ioc (0:ℝ) s) := @hb' x
    (by rw [Real.dist_eq,sub_zero,abs_of_pos hx.1]; exact hx.2.trans_lt hs.2)
  intro G F hf hy
  obtain ⟨P,h₀,hP⟩ := start_eta_primitive hk (min_le_left 1 R) (min_le_right 1 R)
    (fun z hz => (hf z hz).1)
  have hder (x : ℝ) (hx : x ∈ Ioc (0:ℝ) s) :=
    ray_eta_derivative hγ hk hd hQ hm hx.1 hf (hu x hx).1 hr (hu x hx).2 hP
  have ht : Tendsto (rayRoot γ F) (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT hs.1,
      (hg.eventually (ball_mem_nhds t (pow_pos hε k))).filter_mono nhdsWithin_le_nhds]
      with x hx hx'
    have he := rayRoot_data hγ hk hd hQ hm hx.1 hf (hu x ⟨hx.1,hx.2.le⟩).1
    rw [dist_zero_right,← pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hk.ne',
      ← norm_pow,he.1]
    rwa [dist_eq_norm] at hx'
  have h₁ : Tendsto (P ∘ rayRoot γ F) (𝓝[>] 0) (𝓝 0) := by
    simpa only [h₀] using (hP _ (mem_ball_self hr)).continuousAt.tendsto.comp ht
  have hs' : s ∈ Ioc (0:ℝ) s := ⟨hs.1,le_rfl⟩
  have h₂ := (hder s hs').continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio s))
  have hint : IntervalIntegrable (fun x => (k:ℂ)⁻¹ * (1/(γ x-t))) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr
      ((hi.mono_set Ioc_subset_Ioi_self).const_mul _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.1
    (fun x hx => hder x ⟨hx.1,hx.2.le⟩) hint h₁ h₂
  simp only [intervalIntegral.integral_const_mul,Function.comp_apply,sub_zero] at h
  have hs₀ := rayRoot_data hγ hk hd hQ hm hs.1 hf (hu _ hs').1
  have he : G t = rayRoot γ F s := by
    have hn := (hf (γ s) (ball_subset_closedBall (hu s hs').1)).2
    have hn' : F (γ s) ≠ 0 := by
      intro e
      rw [e,zero_pow hk.ne',mul_zero] at hn
      exact zero_ne_one hn
    apply mul_right_cancel₀ hn'
    rw [hs₀.2.1]
    simpa [tipY,tipZ] using hy
  have hsmall : ‖G t‖ < r := by
    rw [he,← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hk.ne',← norm_pow,hs₀.1]
    exact (hu _ hs').2
  rw [tipC_eq hk (sub_ne_zero.mpr (hγ.regular hk hd hm hs.1).1),
    start_eta_integral (by rw [he,hs₀.1]) hsmall h₀ hP,he]
  exact h.symm

end HeunSpectralTrees.Periods
