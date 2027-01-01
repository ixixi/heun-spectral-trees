module

public import HeunSpectralTrees.Finite.PhysicalDecay

@[expose] public section

/-! # Convergence of reciprocal-coordinate integrals on chart edges -/

namespace HeunSpectralTrees.Finite.OpenHalf

open High.Strip Set Filter Topology MeasureTheory Real

noncomputable section

variable {k : ℕ} {T Z : ℂ} {A : ℂ → ℂ} {V Ω : Set ℂ} {b : ℝ}

theorem segment (hk : 0 < k) (h : OpenHalf k T V A Ω) (ha : A 0 = 0) (hb : 0 < b)
    (hz : Z ≠ 0) (hm : ∀ t ∈ Icc (0:ℝ) b, (t:ℂ)*Z ∈ closure V) :
    IntegrableOn (fun t : ℝ => 1/A ((t:ℂ)*Z)) (Ioc (0:ℝ) b) := by
  have h₀ : (0:ℂ) ∈ closure V := by simpa using hm 0 (left_mem_Icc.mpr hb.le)
  have hn (t) (ht : t ∈ Ioc (0:ℝ) b) : (t:ℂ)*Z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne') hz
  have hc : Continuous (fun t : ℝ => (t:ℂ)*Z) := by fun_prop
  have he : ContinuousOn (fun t : ℝ => 1/A ((t:ℂ)*Z)) (Ioc (0:ℝ) b) := by
    refine continuousOn_const.div (h.closed.comp hc.continuousOn
      (fun t ht => hm t (Ioc_subset_Icc_self ht))) ?_
    exact fun t ht e => hn t ht (h.inj (hm t (Ioc_subset_Icc_self ht)) h₀ (e.trans ha.symm))
  have hl : Tendsto (fun t : ℝ => (t:ℂ)*Z) (𝓝[>] 0) (𝓝[closure V \ {0}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using! (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [Ioc_mem_nhdsGT hb] with t ht
    exact ⟨hm t (Ioc_subset_Icc_self ht),hn t ht⟩
  obtain ⟨M,_,hM⟩ := h.ends.apex_bound hk (fun _ hx => hx.2)
  obtain ⟨a,hap,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl.eventually hM)
  have hh' : IntegrableOn (fun t : ℝ => 1/A ((t:ℂ)*Z)) (Ioo 0 (min a b)) := by
    have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff (lt_min hap hb)).mpr
      (neg_lt_neg (Models.exponent hk).2)
    have hs : Ioo (0:ℝ) (min a b) ⊆ Ioc 0 b :=
      fun _ ht => ⟨ht.1,ht.2.le.trans (min_le_right _ _)⟩
    refine (hi.const_mul (M*‖Z‖ ^ (-(1/High.P k)))).mono'
      ((he.mono hs).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hi' := hh (show t ∈ Ioo 0 a from ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩)
    change ‖1/A ((t:ℂ)*Z)‖ ≤ M * ‖(t:ℂ)*Z‖ ^ (-(1/High.P k)) at hi'
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le,
      Real.mul_rpow ht.1.le (norm_nonneg _),mul_comm (t ^ _),← mul_assoc] at hi'
    exact hi'
  have ht' : Icc (min a b) b ⊆ Ioc 0 b :=
    fun _ ht => ⟨(lt_min hap hb).trans_le ht.1,ht.2⟩
  apply (hh'.union (he.mono ht').integrableOn_Icc).mono_set
  intro t ht
  exact (lt_or_ge t (min a b)).imp (fun e => ⟨ht.1,e⟩) (fun e => ⟨e,ht.2⟩)

end
end HeunSpectralTrees.Finite.OpenHalf
