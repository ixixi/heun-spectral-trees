module

public import HeunSpectralTrees.Geometry.ProjectChord
public import HeunSpectralTrees.Geometry.SecantLift

/-! # Equality of the total tangent and radial turns -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology Real ComplexConjugate

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ} {a b : ℝ}

theorem phase_zero_limit {L : Filter ℝ} {f : ℝ → ℝ}
    (h : Tendsto (fun s => phase (f s)) L (𝓝 1))
    (h' : ∀ᶠ s in L, |f s| < π) : Tendsto f L (𝓝 0) := by
  have ho : (1:ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  have ht := (Complex.continuousAt_arg ho).tendsto.comp h
  rw [Complex.arg_one] at ht
  refine ht.congr' ?_
  filter_upwards [h'] with x hx
  exact Circle.arg_exp (abs_lt.mp hx).1 (abs_lt.mp hx).2.le

theorem RadialAngles.tangent (h : RadialAngles γ t a b)
    (hγ : IsShortestRay k Q t γ) (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hv : Tendsto (fun s => unitDirection (deriv γ s)) (𝓝[>] 0) (𝓝 (phase a))) :
    ∃ T : ℝ → ℝ, ContinuousOn T (Ioi 0) ∧
      (∀ s > 0, unitDirection (deriv γ s) = phase (T s)) ∧
      Tendsto T (𝓝[>] 0) (𝓝 a) ∧ Tendsto T atTop (𝓝 b) := by
  obtain ⟨B,hB,hb⟩ := hγ.secant_lift hk hd hQ hm
  let F := fun s => B (s,s) - B (s,0)
  have hf : ContinuousOn F (Ioi 0) :=
    (hB.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ hs => hs)).sub
      (hB.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => hs))
  have he : ∀ s > 0, phase (F s) =
      unitDirection (deriv γ s) / unitDirection (γ s-t) := by
    intro s hs
    unfold F
    rw [phase_sub,← hb s hs s,← hb s hs 0,dslope_same,dslope_of_ne _ hs.ne',slope_def_module,
      sub_zero,hγ.1 0 le_rfl,Complex.real_smul,Complex.ofReal_inv,← div_eq_inv_mul,
      unitDirection_div _ hs]
  have hw : ∀ s > 0, ∀ z : ℂ,
      (∀ r ∈ Icc 0 s, 0 < (z * dslope γ r s).re) → |F s| < π := by
    intro s hs z hz
    have h₀ : ContinuousOn (fun r => dslope γ r s) (Icc 0 s) := by
      refine ((continuousOn_dslope univ_mem).mpr
        ⟨hγ.2.1.continuousOn,hγ.differentiableAt hk hd hm hs⟩).mono (subset_univ _) |>.congr ?_
      intro r _
      rcases eq_or_ne r s with hr|hr
      · rw [hr]
      · change dslope γ r s = dslope γ s r
        rw [dslope_of_ne γ hr.symm,dslope_of_ne γ hr,slope_comm]
    exact halfPlane_turn isPreconnected_Icc h₀
      (hB.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => hs))
      (fun r _ => hb s hs r) hz (right_mem_Icc.mpr hs.le) (left_mem_Icc.mpr hs.le)
  have hi : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    refine phase_zero_limit ?_ ?_
    · have ht := hv.div h.initial (phase_ne _)
      rw [div_self (phase_ne _)] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (he s hs).symm
    · filter_upwards [self_mem_nhdsWithin,hγ.initial_chords hk hd hm (phase_one _) hv] with s hs hs'
      exact hw s hs _ hs'
  have hn : Tendsto F atTop (𝓝 0) := by
    obtain ⟨ho,h₁,h₂⟩ := hγ.terminal_directions hk hd hQ hm
    have hx := norm_ne_zero_iff.mp (ho.trans_ne one_ne_zero)
    refine phase_zero_limit ?_ ?_
    · have ht := h₂.div (h₁ t) hx
      rw [div_self hx] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      exact (he s hs).symm
    · filter_upwards [eventually_gt_atTop 0,hγ.terminal_chords hk hd hQ hm] with s hs hs'
      exact hw s hs _ hs'
  obtain ⟨A,ha,hA,h₁,h₂⟩ := h
  refine ⟨fun s => F s+A s,hf.add ha,?_,by simpa using hi.add h₁,by simpa using hn.add h₂⟩
  intro s hs
  rw [phase_add,he s hs,hA s hs,div_mul_cancel₀ _ (phase_ne _)]

end HeunSpectralTrees.Geometry
