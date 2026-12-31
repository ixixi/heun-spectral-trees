module

public import HeunSpectralTrees.Main.SimpleChart
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Unique departure at all simple roots on an open dense set of full measure -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open MeasureTheory Set Filter Metric Polynomial Geometry
open scoped Topology

variable {k : ℕ}

theorem coordinate_ae (i : Fin (k+1)) (S : Set (Fin (k+1) → ℂ)) (hs : MeasurableSet S)
    (h : ∀ Y : Fin k → ℂ, ∀ᵐ t : ℂ, ∀ ξ : Fin (k+1) → ℂ, ξ i = t → ξ ∘ i.succAbove = Y →
      ξ ∈ S) :
    ∀ᵐ ξ, ξ ∈ S := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℂ) i
  have hm := hs.preimage e.symm.measurable
  have ha : ∀ᵐ p : ℂ × (Fin k → ℂ), e.symm p ∈ S := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply (Measure.ae_ae_comm (p := fun t Y => e.symm (t,Y) ∈ S) hm).mpr
    refine .of_forall fun Y => ?_
    filter_upwards [h Y] with t ht
    have he := e.apply_symm_apply (t,Y)
    exact ht _ (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hh := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℂ) i).quasiMeasurePreserving.ae ha
  change ∀ᵐ ξ : Fin (k+1) → ℂ, e.symm (e ξ) ∈ S at hh
  simpa only [MeasurableEquiv.symm_apply_apply] using hh

theorem simple_labels_ae (k : ℕ) : ∀ᵐ ξ : Fin (k+1) → ℂ, Function.Injective ξ := by
  have hh (i j : Fin (k+1)) : ∀ᵐ ξ : Fin (k+1) → ℂ, ξ i = ξ j → i = j := by
    by_cases hn : j = i
    · exact .of_forall fun _ _ => hn.symm
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hn
    have h : ∀ᵐ ξ : Fin (k+1) → ℂ, ξ i ≠ ξ (i.succAbove a) := by
      apply coordinate_ae i _ (measurableSet_eq_fun (measurable_pi_apply i)
        (measurable_pi_apply (i.succAbove a))).compl
      intro Y
      filter_upwards [show ∀ᵐ t : ℂ, t ≠ Y a by simp [ae_iff]] with t ht ξ he hξ
      exact fun h => ht (he.symm.trans (h.trans (congrFun hξ a)))
    exact h.mono fun _ hx hy => (hx hy).elim
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)] with ξ hξ
  exact fun i j => hξ i j

theorem unique_at_label_ae (hk : 1 < k) (i : Fin (k+1)) :
    ∀ᵐ ξ : Fin (k+1) → ℂ, Function.Injective ξ ∧ ¬ IsTie k (rootPolynomial ξ) (ξ i) := by
  let U := {ξ : Fin (k+1) → ℂ | Function.Injective ξ}
  let S := {ξ ∈ U | ¬ IsTie k (rootPolynomial ξ) (ξ i)}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro ξ hξ
    filter_upwards [eventually_refines_labels ξ] with η hη
    exact fun _ _ he => hξ (hη _ _ he)
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro ξ ⟨hξ,h⟩
    exact inter_mem (hu.mem_nhds hξ) (simple_chart_injective hk hξ i h)
  have ha : ∀ᵐ ξ, ξ ∈ Uᶜ ∪ S := by
    apply coordinate_ae i _ (hu.measurableSet.compl.union hs.measurableSet)
    intro Y
    filter_upwards [unique_start_ae (show 0 < k by omega) (fixedPart Y)] with t ht ξ he hξ
    by_cases h : Function.Injective ξ
    · refine Or.inr ⟨h,?_⟩
      rw [← moving_labels ξ i]
      rw [← he,← hξ] at ht
      exact ht (regular_near_label hk h i)
    exact Or.inl h
  filter_upwards [simple_labels_ae k,ha] with ξ hξ h
  exact h.resolve_left fun hn => hn hξ

theorem generic_leaves (hk : 1 < k) :
    IsOpen (leafConfigurations k) ∧ Dense (leafConfigurations k) ∧
    ∀ᵐ ξ : Fin (k+1) → ℂ, ξ ∈ leafConfigurations k := by
  have h : ∀ᵐ ξ, ξ ∈ leafConfigurations k := by
    filter_upwards [simple_labels_ae k,ae_all_iff.mpr (unique_at_label_ae hk)] with ξ hξ h
    exact ⟨hξ, fun i => (h i).2⟩
  exact ⟨leaf_configurations_open hk,volume.dense_of_ae h,h⟩

end HeunSpectralTrees.Planar
