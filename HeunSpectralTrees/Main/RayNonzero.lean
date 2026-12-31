module

public import HeunSpectralTrees.Main.RayCancel
public import HeunSpectralTrees.Selection.RankRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Nonvanishing of the rational term from the actual ray periods -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Selection Set Filter Topology

variable {k : ℕ} {Q : ℂ[X]} {t x : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {c : ι → ℂ}

theorem pole_residue (ξ : Fin (k+1) → ℂ) (F : ℂ → ℂ) (hx : x ≠ t) :
    Tendsto (fun z => (z-x) * rationalPart ξ t F z) (𝓝[≠] x)
      (𝓝 (((Finset.univ.filter fun i => ξ i = x).card:ℂ) * F x / (k:ℂ))) := by
  have h₀ : Tendsto (fun z => z-x) (𝓝[≠] x) (𝓝 0) := by
    simpa using (show Tendsto (fun z : ℂ => z) (𝓝[≠] x) (𝓝 x) from nhdsWithin_le_nhds).sub_const x
  have h₁ (w : ℂ) (hw : x ≠ w) : Tendsto (fun z => (z-x) * (F w/(z-w))) (𝓝[≠] x) (𝓝 0) := by
    have hd : ContinuousAt (fun z => F w / (z-w)) x := continuousAt_const.div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hw)
    simpa using h₀.mul hd.continuousWithinAt.tendsto
  have h₂ (i : Fin (k+1)) :
      Tendsto (fun z => (z-x) * (F (ξ i)/(z-ξ i))) (𝓝[≠] x) (𝓝 (if ξ i = x then F x else 0)) := by
    split_ifs with h
    · rw [h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hn : z-x ≠ 0 := sub_ne_zero.mpr hz
      field_simp
    exact h₁ _ (Ne.symm h)
  have h := ((tendsto_finsetSum Finset.univ fun i _ => h₂ i).sub (h₁ t hx)).div_const (k:ℂ)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,sub_zero] at h
  refine h.congr fun z => ?_
  simp only [rationalPart,← mul_div_assoc,mul_sub,Finset.mul_sum]

theorem some_root_nonzero (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hq : Q.eval t ≠ 0) (hξ : Q.roots = ↑(List.ofFn ξ))
    (hinj : Function.Injective Γ) (hc : ∃ i, c i ≠ 0) :
    ∃ j, weightedField Γ c (ξ j) ≠ 0 := by
  have e := rootPolynomial_of_monic hQ hξ
  subst Q
  obtain ⟨i,hi⟩ := hc
  by_contra! h
  apply hi
  refine Fintype.linearIndependent_iff.mp (rayMoment_rows hγ hinj hk hm hq) c ?_ i
  ext j
  have a := h j
  simp only [weightedField,rayField_eq,mul_neg,Finset.sum_neg_distrib,neg_eq_zero] at a
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using a

theorem nonzero_regular (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hq : Q.eval t ≠ 0) (hξ : Q.roots = ↑(List.ofFn ξ))
    (hinj : Function.Injective Γ) (hc : ∃ i, c i ≠ 0) :
    ∃ z, z ≠ t ∧ Q.eval z ≠ 0 ∧ rationalPart ξ t (weightedField Γ c) z ≠ 0 := by
  obtain ⟨j,hj⟩ := some_root_nonzero hγ hk hQ hm hq hξ hinj hc
  have ht := (labelled_ne hξ hq j).symm
  have he := pole_residue ξ (weightedField Γ c) ht
  have hn : 0 < (Finset.univ.filter fun i => ξ i = ξ j).card :=
    Finset.card_pos.mpr ⟨j,by simp⟩
  have hne := he.eventually_ne (div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hj)
    (Nat.cast_ne_zero.mpr hk.ne'))
  have hw : ∀ᶠ z in 𝓝[≠] (ξ j), ∀ i, z ≠ ξ i := by
    rw [eventually_all]
    intro i
    by_cases h : ξ j = ξ i
    · rw [← h]
      exact self_mem_nhdsWithin
    exact ((continuousAt_id.eventually_ne h).filter_mono nhdsWithin_le_nhds)
  obtain ⟨z,hz,hz',h₁⟩ := (hne.and (hw.and
    ((continuousAt_id.eventually_ne ht).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨z,h₁,?_,right_ne_zero_of_mul hz⟩
  rw [← rootPolynomial_of_monic hQ hξ,eval_rootPolynomial]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz' i)

end HeunSpectralTrees.Energy
