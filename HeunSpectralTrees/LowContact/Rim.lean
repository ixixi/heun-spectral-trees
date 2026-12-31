module
public import HeunSpectralTrees.LowContact.Edge
import Mathlib.Tactic.Linarith

/-! # Boundary integrals on a convex domain -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology


abbrev time := Icc (0:ℝ) 1

def edge (f : ℂ → ℂ) (p q : ℂ) := ∫ t, (q-p)*f (side p q t) ∂pieceMeasure

def rim (f : ℂ → ℂ) (T : ℂ) (R : ℝ) :=
  edge f 0 R + edge f R (T+R) - edge f T (T+R) - edge f 0 T

variable {f F : ℂ → ℂ} {U : Set ℂ} {w p q : ℂ}

theorem edge_form_cont (hs : Convex ℝ U) (hw : w ∈ interior U)
    (hp : p ∈ U) (hq : q ∈ U) (hc : ContinuousOn f U) :
    ContinuousOn (fun z : ℝ × ℝ => edgeForm f w p q z.1 z.2) (time ×ˢ time) := by
  have hm : MapsTo (fun z : ℝ × ℝ => inside w z.1 (side p q z.2)) (time ×ˢ time) U := by
    rintro ⟨r,t⟩ ⟨hr,ht⟩
    have h := side_mem hs hp hq ht
    change r ∈ time at hr
    rcases hr.1.eq_or_lt with he|he
    · subst r
      simpa [inside] using h
    exact interior_subset (inside_mem hs hw h he hr.2)
  exact ContinuousOn.mul (by unfold inside;fun_prop)
    (hc.comp (by unfold inside side;fun_prop) hm)

theorem edge_regular (hs : Convex ℝ U) (hw : w ∈ interior U)
    (hp : p ∈ U) (hq : q ∈ U) (hf : DifferentiableOn ℂ f (interior U))
    (hc : ContinuousOn f U) (hF : ∀ z ∈ interior U, HasDerivAt F (f z) z) :
    Edge F w p q (edge f p q) := by
  have hh := edge_form_cont hs hw hp hq hc
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hh
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) (1/2) :=
    (nhdsGT_basis_Ioc _).mem_of_mem (by norm_num)
  have ha : ∀ᶠ r in 𝓝[>] (0:ℝ), AEStronglyMeasurable (edgeForm f w p q r) pieceMeasure :=
    hr.mono fun r h =>
      ((continuous_edge hs hw hp hq hf h).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hb : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᵐ t ∂pieceMeasure, ‖edgeForm f w p q r t‖ ≤ C :=
    hr.mono fun r h => on_piece.mono fun t ht =>
      hC (r,t) ⟨⟨h.1.le,by linarith [h.2]⟩,Ioo_subset_Icc_self ht⟩
  have hi : Integrable (fun _ => C) pieceMeasure :=
    (show IntegrableOn (fun _ => C) (Ioo (0:ℝ) 1) volume from integrableOn_const (by simp))
  have hl : ∀ᵐ t ∂pieceMeasure, Tendsto (fun r => edgeForm f w p q r t) (𝓝[>] 0)
      (𝓝 ((q-p)*f (side p q t))) := by
    filter_upwards [on_piece] with t ht
    have h := hh (0,t) ⟨⟨le_rfl,zero_le_one⟩,Ioo_subset_Icc_self ht⟩
    have ht' : Tendsto (fun r => (r,t)) (𝓝[>] 0) (𝓝[time ×ˢ time] (0,t)) := by
      rw [nhdsWithin_prod_eq]
      have ht'' : Tendsto (fun r => r) (𝓝[>] (0:ℝ)) (𝓝[time] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
          hr.mono fun _ h => ⟨h.1.le,by linarith [h.2]⟩⟩
      exact ht''.prodMk (tendsto_const_nhdsWithin (Ioo_subset_Icc_self ht))
    have he := h.tendsto.comp ht'
    simp only [edgeForm,inside,sub_zero,Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,add_zero] at he
    exact he
  exact (tendsto_integral_filter_of_dominated_convergence _ ha hb hi hl).congr'
    (hr.mono fun _ h => integral_edge hs hw hp hq hf h hF)

end HeunSpectralTrees.LowContact.Hull
