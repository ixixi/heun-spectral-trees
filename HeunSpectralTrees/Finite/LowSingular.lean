module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Locally integrable powers at distinct real singularities -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Filter Set Topology

noncomputable section

theorem singular_factor {p x y : ℝ} (hp : -1 < p)
    {g : ℝ → ℝ} (hc : ∀ᶠ t in 𝓝 x, ContinuousAt g t) :
    IntegrableAtFilter (fun t => |t-y| ^ p * g t) (𝓝 x) volume := by
  obtain ⟨a,b,hx,hk,hg⟩ := exists_Icc_mem_subset_of_mem_nhds hc
  have hab := hx.1.trans hx.2
  have hl : LocallyIntegrable (fun t : ℝ => |t| ^ p) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := -p) (by simp) ?_ ?_ ?_
    · simp only [Module.finrank_self, Nat.cast_one]
      linarith
    · filter_upwards with t
      simp only [Real.norm_eq_abs, neg_neg, one_mul,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]
      exact le_rfl
    · exact (by fun_prop : Measurable (fun t : ℝ => |t| ^ p)).aestronglyMeasurable
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (show a-y ≤ b-y by linarith)).mpr
    (hl.integrableOn_isCompact (isCompact_Icc (a := a-y) (b := b-y)))
  have hh : IntervalIntegrable (fun t : ℝ => |t-y| ^ p) volume a b := by
    simpa only [sub_add_cancel] using hi.comp_sub_right y
  refine ⟨Icc a b,hk,?_⟩
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hh).mul_continuousOn
    (fun t ht => (hg ht).continuousWithinAt) isCompact_Icc

variable {ι : Type*}

theorem continuous_away {s : Finset ι} {X : ι → ℝ} {p x : ℝ}
    (hn : ∀ j, X j ≠ 0) (hx : ∀ j ∈ s, X j ≠ x) :
    ∀ᶠ t in 𝓝 x, ContinuousAt (fun u => ∏ j ∈ s, |1-u/X j| ^ p) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]
             exact Eventually.of_forall (fun _ => continuousAt_const)
  | @insert i s hi ih =>
    have h := hx i (Finset.mem_insert_self _ _)
    simp only [Finset.prod_insert hi]
    filter_upwards [ih (fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      eventually_ne_nhds h.symm] with t hs ht
    have h₁ : 1 - t/X i ≠ 0 :=
      sub_ne_zero.mpr (fun e => ht ((div_eq_iff (hn i)).mp e.symm |>.trans (one_mul _)))
    have hh : ContinuousAt (fun u : ℝ => |1-u/X i|) t := by fun_prop
    exact ((Real.continuousAt_rpow_const _ p (Or.inl (abs_ne_zero.mpr h₁))).comp (f := fun u : ℝ => |1-u/X i|) hh).mul hs

theorem singular_product {s : Finset ι} {X : ι → ℝ} {p q : ℝ}
    (hp : -1 < p) (hq : -1 < q) (hi : Function.Injective X) (hn : ∀ j, X j ≠ 0) :
    LocallyIntegrable (fun u => |u| ^ p * ∏ j ∈ s, |1-u/X j| ^ q) volume := by
  classical
  intro x
  by_cases h : ∀ j ∈ s, X j ≠ x
  · simpa only [sub_zero] using
      singular_factor (x := x) (y := 0) hp (continuous_away (p := q) hn h)
  push Not at h
  obtain ⟨i,hi',rfl⟩ := h
  have hd : ∀ j ∈ s.erase i, X j ≠ X i := fun j hj e =>
    (Finset.mem_erase.mp hj).1 (hi e)
  have hc : ∀ᶠ t in 𝓝 (X i), ContinuousAt
      (fun u => |u| ^ p * (∏ j ∈ s.erase i, |1-u/X j| ^ q) / |X i| ^ q) t := by
    filter_upwards [continuous_away (p := q) hn hd, eventually_ne_nhds (hn i)] with t ht ht'
    have ha : ContinuousAt (fun u : ℝ => |u| ^ p) t :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (abs_ne_zero.mpr ht'))).comp
        continuousAt_id.abs
    exact (ha.mul ht).div_const _
  have hiq := singular_factor (x := X i) (y := X i) hq hc
  convert hiq using 1
  funext t
  rw [← Finset.mul_prod_erase _ _ hi', show 1-t/X i = -(t-X i)/X i by field_simp [hn i]; ring,
    abs_div,abs_neg,Real.div_rpow (abs_nonneg _) (abs_nonneg _)]
  ring

end
end HeunSpectralTrees.Finite.Low
