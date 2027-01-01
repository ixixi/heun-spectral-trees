module

public import HeunSpectralTrees.Finite.HighCoarse

@[expose] public section

/-! # Local integrability of the simultaneous upper bound -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory

variable {k : ℕ} {s : ℝ → Profile k} {r : Fin 6} {A E W : ℝ → ℝ}

theorem Dynamics.measurable_b (h : Dynamics s) : Measurable (fun t => (s t).b) := by
  have he : (fun t => (s t).b) = (fun t => (s t).p*(1-(s t).u)) := by
    funext t
    unfold Profile.u
    have := (s t).hp
    field_simp
    ring
  rw [he]
  exact h.measurable_p.mul (measurable_const.sub h.measurable_u)

theorem Dynamics.measurable_Lstar (h : Dynamics s) (hr : (constants r).HasOrder k) :
    Measurable (fun t => ((s t).datum r hr).Lstar) := by
  let f := fun t => (s t).datum r hr
  have hU : Measurable (fun t => (f t).U) := by
    change Measurable (fun t => if (s t).p ≤ 1050/1000 ∧ (constants r).U = 837
      then (823:ℝ)/1000 else ((constants r).U:ℝ)/1000)
    exact Measurable.ite ((measurableSet_le h.measurable_p measurable_const).inter
      (MeasurableSet.const _)) measurable_const measurable_const
  have hρ : Measurable (fun t => (s t).ρ) :=
    (h.measurable_p.mul h.measurable_H).div h.measurable_R
  have hL : Measurable (fun t => (f t).L) := by
    unfold Datum.L f
    simp_rw [Profile.datum_b]
    exact (measurable_const.mul h.measurable_b).mul hU
  have ht : Measurable (fun t => (f t).t) := by
    unfold Datum.t f
    simp_rw [Profile.datum_ρ]
    exact hρ.add (h.measurable_p.mul (show Measurable (fun _ : ℝ => invN k) from measurable_const))
  have hM : Measurable (fun t => (f t).M) := by
    unfold Datum.M f
    simp_rw [Profile.datum_u]
    exact (measurable_const.mul (measurable_const.sub h.measurable_u)).mul ht
  change Measurable (fun t => (f t).Lstar)
  unfold Datum.Lstar
  fun_prop

theorem basic_measurable (h : Dynamics s) (hr : (constants r).HasOrder k)
    (ha : Measurable A) (he : Measurable E) (hw : AEStronglyMeasurable W volume) :
    AEStronglyMeasurable (basic s r hr A E W) volume := by
  have hF := h.measurable_F
  have hL := h.measurable_Lstar hr
  have hb := h.measurable_b
  have hp := h.measurable_p
  have hV : Measurable (fun t => ((s t).datum r hr).V) := by
    change Measurable (fun t => min (1450/1000 : ℝ) (max 1 (2*Real.pi/((k:ℝ)*(s t).p))))
    fun_prop
  have h₁ : Measurable (fun t => (s t).F*((s t).datum r hr).Lstar*size A E t) := by
    unfold size
    fun_prop
  have h₂ : Measurable (fun t => C*(s t).F*(s t).b*((s t).datum r hr).V) := by fun_prop
  exact h₁.aestronglyMeasurable.add ((hw.add h₂.aestronglyMeasurable).mul
    he.sqrt.aestronglyMeasurable)

theorem basic_local (h : Dynamics s) (hr : (constants r).HasOrder k)
    (ha : Measurable A) (he : Measurable E) (hw : AEStronglyMeasurable W volume)
    (hi : Integrable E) (hA : ∀ t, A t ≤ 1) (hE : ∀ t, 0 ≤ E t)
    (hW : ∀ t, 0 ≤ W t) (hW' : ∀ t, W t ≤ ((s t).datum r hr).W) :
    LocallyIntegrable (basic s r hr A E W) volume := by
  refine ((locallyIntegrable_const (50:ℝ)).add (hi.const_mul 50).locallyIntegrable).mono
    (basic_measurable h hr ha he hw) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (basic_nonneg s hr A E (hW t)),Real.norm_eq_abs]
  exact (basic_cap hr t (hA t) (hE t) (hW' t)).trans (le_abs_self _)

end HeunSpectralTrees.Finite.High
