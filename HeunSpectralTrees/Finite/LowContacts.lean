module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! # Finiteness of contacts of nonvanishing analytic paths

The quotient is analytic even at the endpoints. Its imaginary part
vanishes only finitely often unless the quotient is always real.
In the latter case the quotient has constant sign. This deals in
particular with initially antipodal configurations.
-/

namespace HeunSpectralTrees.Finite.Low

open Set Filter

def SameDirection (v w : ℂ) : Prop := (v/w).im = 0 ∧ 0 < (v/w).re

theorem direction_iff {v w : ℂ} (hw : w ≠ 0) :
    SameDirection v w ↔ ∃ r : ℝ, 0 < r ∧ v = (r:ℂ)*w := by
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨_,h',(div_eq_iff hw).mp (Complex.ext rfl h)⟩
  rintro ⟨r,hr,rfl⟩
  simp [SameDirection,mul_div_cancel_right₀ _ hw,hr]

theorem finite_contacts_pair {v w : ℝ → ℂ}
    (hv : AnalyticOnNhd ℝ v (Icc 0 1)) (hw : AnalyticOnNhd ℝ w (Icc 0 1))
    (hv' : ∀ t ∈ Icc 0 1, v t ≠ 0) (hw' : ∀ t ∈ Icc 0 1, w t ≠ 0)
    (hi : ¬ SameDirection (v 0) (w 0)) :
    {t ∈ Icc (0:ℝ) 1 | SameDirection (v t) (w t)}.Finite := by
  have h := hv.div hw hw'
  have him : AnalyticOnNhd ℝ (fun t => (v t / w t).im) (Icc 0 1) :=
    fun t ht => (Complex.imCLM.analyticAt _).comp (h t ht)
  rcases him.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Icc with hall|hfin
  · have h₀ : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
    have hx : (v 0/w 0).re ≤ 0 := le_of_not_gt fun he => hi ⟨hall h₀,he⟩
    have hc : ContinuousOn (fun t => (v t/w t).re) (Icc (0:ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn h.continuousOn
    apply Set.finite_empty.subset
    rintro t ⟨ht,_,hpos⟩
    obtain ⟨s,hs,he⟩ := isPreconnected_Icc.intermediate_value h₀ ht hc ⟨hx,hpos.le⟩
    exact (div_ne_zero (hv' s hs) (hw' s hs) (Complex.ext he (hall hs))).elim
  · apply (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hfin).subset
    rintro t ⟨ht,he,_⟩
    exact ⟨ht,fun hn => hn he⟩

theorem finite_contacts {ι : Type*} [Fintype ι] (X : ι → ℝ → ℂ)
    (hx : ∀ j, AnalyticOnNhd ℝ (X j) (Icc 0 1))
    (hn : ∀ j, ∀ t ∈ Icc 0 1, X j t ≠ 0)
    (hi : ∀ j l, j ≠ l → ¬ SameDirection (X j 0) (X l 0)) :
    {t ∈ Icc (0:ℝ) 1 | ∃ j l, j ≠ l ∧ SameDirection (X j t) (X l t)}.Finite := by
  let C := fun p : ι × ι => {t ∈ Icc (0:ℝ) 1 | SameDirection (X p.1 t) (X p.2 t)}
  have h : (⋃ p ∈ {p : ι × ι | p.1 ≠ p.2}, C p).Finite :=
    (Set.toFinite _).biUnion fun p hp => finite_contacts_pair
      (hx _) (hx _) (hn _) (hn _) (hi _ _ hp)
  apply h.subset
  rintro t ⟨ht,j,l,hjl,he⟩
  exact mem_iUnion₂.mpr ⟨(j,l),hjl,ht,he⟩

end HeunSpectralTrees.Finite.Low
