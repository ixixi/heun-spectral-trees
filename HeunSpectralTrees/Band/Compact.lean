module

public import HeunSpectralTrees.Band.Moments
public import HeunSpectralTrees.Band.Enclosure

/-! # Compact coefficient families -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial MeasureTheory Filter Topology

variable {k : ℕ} {X : Type*} [TopologicalSpace X] [Nonempty X] {D : X → Operator k}

def CoefficientsContinuous (D : X → Operator k) : Prop :=
  ∀ r ∈ Finset.Icc 1 k, ∀ l ≤ r+1, Continuous (fun x => ((D x).Q r).coeff l)

omit [Nonempty X] in
theorem CoefficientsContinuous.along (hD : CoefficientsContinuous D)
    {y : ℕ → X} {x : X} (hy : Tendsto y atTop (𝓝 x)) :
    CoefficientsTendsto (D ∘ y) (D x) :=
  fun r hr l hl => ((hD r hr l hl).tendsto x).comp hy

theorem CoefficientsContinuous.continuous_symbolEntry (hD : CoefficientsContinuous D)
    (d : ℤ) :
    Continuous (fun x : X × ℝ => (D x.1).symbolEntry x.2 d) := by
  have hc : Continuous (fun x : X => coeffZ ((D x).Q k) (d+k)) := by
    by_cases h : 0 ≤ d + k ∧ (d + k).toNat ≤ k+1
    · let x : X := Classical.arbitrary X
      simp only [coeffZ, ite_eq_left h.1]
      exact hD k (Finset.mem_Icc.mpr ⟨(D x).pos,le_rfl⟩) _ h.2
    have hz (x : X) : coeffZ ((D x).Q k) (d+k) = 0 := by
      unfold coeffZ
      split
      · exact coeff_eq_zero_of_natDegree_lt ((D x).degree_top.trans_lt (by omega))
      · rfl
    simp only [hz]
    exact continuous_const
  unfold symbolEntry
  exact continuous_const.sub ((hc.comp continuous_fst).mul
    ((Complex.continuous_ofReal.comp continuous_snd).pow _))

theorem CoefficientsContinuous.continuous_symbol_pow_coeff (hD : CoefficientsContinuous D)
    (m : ℕ) (d : ℤ) :
    Continuous (fun x : X × ℝ => ((D x.1).symbol x.2 ^ m).coeff (-d)) := by
  induction m generalizing d with
  | zero => simp only [pow_zero]; exact continuous_const
  | succ m ih =>
    simp only [symbol_pow_coeff_succ]
    exact continuous_finsetSum _ fun e _ => (hD.continuous_symbolEntry e).mul (ih _)

variable [FirstCountableTopology X] [CompactSpace X] [T2Space X]

theorem CoefficientsContinuous.continuous_moment (hD : CoefficientsContinuous D)
    (m : ℕ) : Continuous (fun x => (D x).moment m) := by
  have hc := hD.continuous_symbol_pow_coeff m 0
  rw [neg_zero] at hc
  simp only [moment, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous
    (f := fun (x : X) (t : ℝ) => ((D x).symbol t ^ m).coeff 0) hc isCompact_Icc

theorem CoefficientsContinuous.uniform_moments (hD : CoefficientsContinuous D)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : X,
      ‖(∫ z, z^m ∂((D x).spectralMeasure n : Measure ℂ)) - (D x).moment m‖ < ε := by
  by_contra hbad
  obtain ⟨φ,hφ,hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  push Not at hfail
  choose y hy using hfail
  obtain ⟨x,ψ,hψ,hlim⟩ := CompactSpace.tendsto_subseq y
  have ht := CoefficientsTendsto.moments (D x) (hD.along hlim)
    (hφ.comp hψ).tendsto_atTop m
  have he := (ht.sub (((hD.continuous_moment m).tendsto x).comp hlim)).norm
  rw [sub_self, norm_zero] at he
  obtain ⟨i,hi⟩ := (he.eventually (gt_mem_nhds hε)).exists
  exact (hy (ψ i)).not_gt hi

omit [Nonempty X] [T2Space X] in
theorem CoefficientsContinuous.uniform_spectral_bound (hD : CoefficientsContinuous D) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, ∀ x : X, ∀ t ∈ (D x).spectralRoots n, ‖t‖ ≤ R := by
  by_contra hbad
  have hfail (a : ℕ) :
      ∃ n ≥ a, ∃ x : X, ∃ t ∈ (D x).spectralRoots n, (a : ℝ) + 1 < ‖t‖ := by
    have h : ¬ ∀ᶠ n in atTop, ∀ x : X, ∀ t ∈ (D x).spectralRoots n, ‖t‖ ≤ (a : ℝ) + 1 :=
      fun h => hbad ⟨_, by positivity, h⟩
    have h' := frequently_atTop.mp (not_eventually.mp h) a
    push Not at h'
    exact h'
  choose φ hφ y t ht hlarge using hfail
  obtain ⟨x,ψ,hψ,hlim⟩ := CompactSpace.tendsto_subseq y
  have ha : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨R,_,hb⟩ := (hD.along hlim).spectra_bounded (ha.comp hψ.tendsto_atTop)
  have hψ' : Tendsto (fun i => (ψ i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  obtain ⟨i,hi,hr⟩ := (hb.and (hψ'.eventually (eventually_ge_atTop R))).exists
  exact (hlarge (ψ i)).not_ge ((hi _ (ht (ψ i))).trans (hr.trans (le_add_of_nonneg_right zero_le_one)))

end HeunSpectralTrees.Operator
