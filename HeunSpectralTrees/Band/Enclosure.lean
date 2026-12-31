module

public import HeunSpectralTrees.Band.Limits
public import HeunSpectralTrees.Setup.Measure

/-! # Bounded spectra without a normality assumption -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial Filter Topology

variable {k : ℕ} {N : ℕ → ℕ} {A : ℕ → Operator k} {B : Operator k}

theorem CoefficientsTendsto.entry_bound (hA : CoefficientsTendsto A B)
    (hN : Tendsto N atTop atTop) (d : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in atTop, ∀ j ≤ N a, ‖(A a).entry (N a) j d‖ ≤ C := by
  by_contra hbad
  have hfail (a : ℕ) : ∃ b ≥ a, ∃ j ≤ N b, (a : ℝ) < ‖(A b).entry (N b) j d‖ := by
    have h : ¬ ∀ᶠ b in atTop, ∀ j ≤ N b, ‖(A b).entry (N b) j d‖ ≤ (a : ℝ) :=
      fun hb => hbad ⟨_, Nat.cast_nonneg _, hb⟩
    have h' := frequently_atTop.mp (not_eventually.mp h) a
    push Not at h'
    exact h'
  choose φ hφ j hj hlarge using hfail
  have hmem (r : ℕ) : (j r : ℝ) / N (φ r) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rcases (N (φ r)).eq_zero_or_pos with hn|hn
    · simp [hn]
    · rw [div_le_iff₀ (by positivity), one_mul, Nat.cast_le]
      exact hj r
  obtain ⟨τ,_,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hmem
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hsub := hφ'.comp hψ.tendsto_atTop
  have hseq : CoefficientsTendsto (A ∘ φ ∘ ψ) B :=
    fun r hr i hi => (hA r hr i hi).comp hsub
  have he := (hseq.entry (hN.comp hsub) (j := j ∘ ψ) ht d).norm
  have hlim : Tendsto (fun r => (ψ r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  obtain ⟨r,hlo,hhi⟩ := ((hlim.eventually
    (eventually_ge_atTop (‖B.symbolEntry τ d‖ + 1))).and
    (he.eventually (gt_mem_nhds (lt_add_one _)))).exists
  exact (hlarge (ψ r)).not_ge (le_trans hhi.le hlo)

theorem eigenvalue_bound {n : ℕ} (hn : B.lambda n ≠ 0) {t : ℂ} (ht : t ∈ B.spectralRoots n)
    (R : ℤ → ℝ) (hR : ∀ d ∈ shifts k, ∀ j ≤ n, ‖B.entry n j d‖ ≤ R d) :
    ‖t‖ ≤ ∑ d ∈ shifts k, R d := by
  obtain ⟨p,hp,hd,he⟩ := (B.charpoly_root_iff hn t).mp
    (Polynomial.isRoot_of_mem_roots ht)
  have hnz : (Finset.Iic n).Nonempty := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ (fun i => ‖p.coeff i‖) hnz
  have hpos : 0 < ‖p.coeff i‖ := by
    refine lt_of_lt_of_le ?_ (hi _ (Finset.mem_Iic.mpr hd))
    rw [coeff_natDegree]
    exact norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have hrow := B.coeffZ_action n p i
  rw [(B.action_eq_iff hn p t).mpr he, coeffZ_smul, coeffZ_natCast] at hrow
  apply le_of_mul_le_mul_right _ hpos
  rw [← norm_mul, hrow, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd' => ?_)
  rw [norm_mul]
  have hR0 : 0 ≤ R d := (norm_nonneg _).trans (hR d hd' 0 (Nat.zero_le _))
  by_cases hi' : (i : ℤ) - d < 0
  · rw [coeffZ, ite_eq_right (not_le.mpr hi'), norm_zero, mul_zero]
    exact mul_nonneg hR0 hpos.le
  rw [coeffZ, ite_eq_left (not_lt.mp hi')]
  rcases le_or_gt ((i : ℤ) - d).toNat n with h|h
  · exact mul_le_mul (hR _ hd' _ h) (hi _ (Finset.mem_Iic.mpr h)) (norm_nonneg _) hR0
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h), norm_zero, mul_zero]
  exact mul_nonneg hR0 hpos.le

theorem CoefficientsTendsto.spectra_bounded (hA : CoefficientsTendsto A B)
    (hN : Tendsto N atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in atTop, ∀ t ∈ (A a).spectralRoots (N a), ‖t‖ ≤ C := by
  choose R hR hb using hA.entry_bound hN
  refine ⟨(∑ d ∈ shifts k, R d) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun d _ => hR d) one_pos, ?_⟩
  have hall : ∀ᶠ a in atTop, ∀ d ∈ shifts k, ∀ j ≤ N a,
      ‖(A a).entry (N a) j d‖ ≤ R d :=
    (eventually_all_finset _).mpr (fun d _ => hb d)
  filter_upwards [hall, hA.separated hN] with a ha hn
  intro t ht
  exact (eigenvalue_bound hn.1 ht R ha).trans (le_add_of_nonneg_right zero_le_one)

end HeunSpectralTrees.Operator
