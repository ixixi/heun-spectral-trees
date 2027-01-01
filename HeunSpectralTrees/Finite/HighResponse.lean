module

public import HeunSpectralTrees.Finite.HighWave

@[expose] public section

/-! # The simultaneous estimate by an exact differential identity -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {u : Levels x.mass.profile} {j l : Fin (k+1)}

namespace Angular

variable (a : Angular u j) (b : Angular u l) (g : MeanMode u) (p q : ℝ)

theorem balance_derivative (t : ℝ) :
    HasDerivAt (fun t => weighted p q (a.balance g t) (b.balance g t))
      (weighted p q (a.response g t) (b.response g t)-weighted p q (a.charge t) (b.charge t)) t := by
  convert ((a.dbalance g t).const_mul (p:ℂ)).fun_sub ((b.dbalance g t).const_mul (q:ℂ)) using 1
  · rfl
  unfold weighted
  ring

theorem error_by_response {F : ℝ → ℝ} (hi : Integrable F)
    (hle : ∀ t, ‖weighted p q (a.response g t) (b.response g t)‖ ≤ F t) :
    ‖weighted p q (a.observed-a.predicted) (b.observed-b.predicted)‖ ≤ ∫ t, F t := by
  let R := fun t => weighted p q (a.response g t) (b.response g t)
  let K := fun t => weighted p q (a.balance g t) (b.balance g t)
  let f := fun t => weighted p q (a.charge t) (b.charge t)
  have hd : ∀ t, HasDerivAt K (R t-f t) t := a.balance_derivative b g p q
  have hia : Integrable a.charge := a.integrable
  have hib : Integrable b.charge := b.integrable
  have hif : Integrable f := (hia.const_mul (p:ℂ)).sub (hib.const_mul (q:ℂ))
  have he : R = deriv K + f := by
    funext t
    rw [Pi.add_apply,(hd t).deriv,sub_add_cancel]
  have hir : Integrable R := by
    refine hi.mono' ?_ (ae_of_all _ hle)
    rw [he]
    exact (measurable_deriv K).aestronglyMeasurable.add hif.aestronglyMeasurable
  have hb : Tendsto K atBot (𝓝 (weighted p q a.predicted b.predicted)) :=
    ((a.balance_bot g).const_mul (p:ℂ)).sub ((b.balance_bot g).const_mul (q:ℂ))
  have ht : Tendsto K atTop (𝓝 0) := by
    unfold K weighted
    simpa using ((a.balance_top g).const_mul (p:ℂ)).sub ((b.balance_top g).const_mul (q:ℂ))
  have hr := integral_of_hasDerivAt_of_tendsto hd (hir.sub hif) hb ht
  rw [integral_sub hir hif] at hr
  have hf : (∫ t, f t) = weighted p q a.observed b.observed := by
    unfold f weighted observed
    rw [integral_sub (hia.const_mul _) (hib.const_mul _),integral_const_mul,integral_const_mul]
  rw [hf] at hr
  have hres : weighted p q (a.observed-a.predicted) (b.observed-b.predicted) = ∫ t, R t := by
    rw [sub_eq_iff_eq_add.mp hr]
    unfold weighted
    ring
  rw [hres]
  exact norm_integral_le_of_norm_le hi (ae_of_all _ hle)

end Angular
end
end HeunSpectralTrees.Finite.High
