module

public import HeunSpectralTrees.Finite.HighLocal
public import HeunSpectralTrees.Finite.HighMotion

@[expose] public section

/-! # Compact-band estimates and transport away from finitely many seams -/

namespace HeunSpectralTrees.Finite.High

open Real Set Filter Topology MeasureTheory

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}

theorem continuous_angle_derivative {G : ℝ → ℝ → ℂ} {t y : ℝ}
    (h : ContDiffAt ℝ 1 (Function.uncurry G) (t,y)) :
    ContinuousAt (fun s => deriv (G s) y) t := by
  have hp : ContinuousAt (fun s => (s,y)) t := by fun_prop
  have hd := (h.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := ((0,1):ℝ × ℝ)))
  apply (show ContinuousAt (fun s => fderiv ℝ (Function.uncurry G) (s,y) (0,1)) t from
    hd.tendsto.comp hp.tendsto).congr
  filter_upwards [hp.eventually (h.eventually (by simp))] with s hs
  exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq y
    ((hasDerivAt_const _ s).prodMk (hasDerivAt_id' _)) rfl).deriv.symm

structure PiecewiseField (v : Trace x j l) (G : ℝ → ℝ → ℂ) : Prop where
  lip : LocallyLipschitz (Function.uncurry G)
  periodic : ∀ t, Function.Periodic (G t) (2*π)
  interior : ∀ t, ∃ C : Finset ℝ, ∀ y ∈ Ioo 0 (2*π), y ∉ C →
    ContDiffAt ℝ 1 (Function.uncurry G) (t,y) ∧
    HasDerivAt (fun s => G s y) (evolve v G (fun s => deriv (G s)) t y) t

namespace PiecewiseField

variable {G : ℝ → ℝ → ℂ} (h : PiecewiseField v G)

include h

theorem ae (t : ℝ) : ∀ᵐ w ∂Velocity.turn,
    ContDiffAt ℝ 1 (Function.uncurry G) (t,2*π*w) ∧
    HasDerivAt (fun s => G s (2*π*w))
      (evolve v G (fun s => deriv (G s)) t (2*π*w)) t := by
  obtain ⟨C,hC⟩ := h.interior t
  have hn : ((fun y => y/(2*π)) '' (C : Set ℝ) ∪ {(1:ℝ)}).Countable :=
    (C.finite_toSet.countable.image _).union (countable_singleton 1)
  filter_upwards [Velocity.mem_turn,hn.ae_notMem Velocity.turn] with w hw hn
  have hu : w < 1 := lt_of_le_of_ne hw.2 fun e => hn (Or.inr e)
  refine hC _ ⟨mul_pos (by positivity) hw.1,mul_lt_of_lt_one_right (by positivity) hu⟩ ?_
  intro he
  exact hn (Or.inl ⟨2*π*w,he,mul_div_cancel_left₀ _ (by positivity)⟩)

theorem regular (B : ℂ →L[ℝ] ℝ) (hB : ∀ z, |B z| ≤ ‖z‖) :
    Velocity.Regular (fun s y => B (G s y)) (fun s y => B (deriv (G s) y))
      (fun s y => B (evolve v G (fun r => deriv (G r)) s y)) := by
  refine ⟨fun s y => congrArg B (h.periodic s y),?_,?_,?_⟩
  · intro t
    obtain ⟨K,hK⟩ := band_lipschitz h.lip h.periodic t
    refine ⟨K,LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    rw [Real.dist_eq,← map_sub]
    exact (hB _).trans (dist_eq_norm (G t y) (G t z) ▸
      hK.self_of_nhds.1.dist_le_mul y z)
  · intro t
    filter_upwards [h.ae t] with w hw
    have hd := ((hw.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (2*π*w)
      ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)) rfl)
    have he : DifferentiableAt ℝ (G t) (2*π*w) := hd.differentiableAt
    exact ⟨B.hasFDerivAt.comp_hasDerivAt _ he.hasDerivAt,
      B.hasFDerivAt.comp_hasDerivAt _ hw.2,B.continuous.continuousAt.comp
      (continuous_angle_derivative hw.1)⟩
  · intro t
    obtain ⟨K,hK⟩ := band_lipschitz h.lip h.periodic t
    refine ⟨K,K.coe_nonneg,?_⟩
    filter_upwards [hK] with s hs w hw
    rw [← map_sub]
    exact ⟨(hB _).trans (norm_deriv_le_of_lipschitz hs.1),
      (hB _).trans (hs.2 _ ⟨mul_nonneg (by positivity) hw.1.le,
        mul_le_of_le_one_right (by positivity) hw.2⟩)⟩

def field (M : ℝ) (hb : ∀ t y, ‖G t y‖ ≤ M) (h : PiecewiseField v G) :
    Transported v where
  G := G
  d s := deriv (G s)
  M := M
  continuous := h.lip.continuous
  bounded := hb
  re := h.regular Complex.reCLM Complex.abs_re_le_norm
  im := h.regular Complex.imCLM Complex.abs_im_le_norm
  pieces t := by
    obtain ⟨C,hC⟩ := h.interior t
    refine ⟨C,fun y hy he => ?_⟩
    have hd := (((hC y hy he).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq y
      ((hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)) rfl)
    exact (show DifferentiableAt ℝ (G t) y from hd.differentiableAt).hasDerivAt

end PiecewiseField

end
end HeunSpectralTrees.Finite.High
