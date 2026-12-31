module

public import HeunSpectralTrees.Selection.RankFubini
public import HeunSpectralTrees.Selection.RankArea
public import HeunSpectralTrees.Geometry.Meeting
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Isolating the coefficient of any one of the rays by a real test
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {γ : ℝ → ℂ} {p : ℂ → ℝ}

theorem rayMoment_test (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∉ range γ)
    (hp : ContDiff ℝ 1 p) (hc : HasCompactSupport p) :
    Integrable (fun z ↦ rayMoment γ z * barTest p z) volume ∧
      (∫ z, rayMoment γ z * barTest p z) =
        ((2*Real.pi*(∫ s in Ioi (0:ℝ), p (γ s)) : ℝ) : ℂ) := by
  have h := ray_test_integrable hγ hk hd hQ hm hw (barTest_continuous hp)
    (HasCompactSupport.of_support_subset_isCompact hc.isCompact (barTest_support p))
  have hi := h.integral_prod_left
  have he := integral_integral_swap (f := fun z s ↦ 1/(z-γ s)*barTest p z) h
  have hr (z : ℂ) (s : ℝ) : 1 / (z - γ s) = -(1 / (γ s - z)) := by
    rw [← neg_sub (γ s) z,div_neg]
  simp only [integral_mul_const] at hi
  simp only [integral_mul_const (μ := volume.restrict (Ioi (0:ℝ)))] at he
  simp only [hr,integral_neg,neg_mul] at hi
  simp only [pole_barTest hc hp,integral_neg,integral_complex_ofReal,
    integral_const_mul] at he
  simp only [hr,integral_neg,neg_mul,neg_inj] at he
  exact ⟨hi.neg.congr (.of_forall fun _ ↦ neg_neg _),he⟩

variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ}

theorem ray_isolating_test (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hinj : Function.Injective Γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (i : ι) :
    ∃ p : ℂ → ℝ, ContDiff ℝ 1 p ∧ HasCompactSupport p ∧
      (∀ j, j ≠ i → ∀ s, p (Γ j s) = 0) ∧
      0 < ∫ s in Ioi (0:ℝ), p (Γ i s) := by
  classical
  let x := Γ i 1
  have h : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → y ∉ range (Γ j) := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact .of_forall fun _ h ↦ False.elim (h hj)
    have hn : x ∉ range (Γ j) := by
      rintro ⟨s,hs⟩
      rcases le_or_gt s 0 with h|h
      · rw [(hγ j).1 s h] at hs
        exact ((hγ i).regular hk hd hm zero_lt_one).1 hs.symm
      · exact hj (hinj ((hγ j).eq_of_meeting (hγ i) hk hd hm h zero_lt_one hs))
    filter_upwards [(closed_ray (hγ j) hk hd hQ hm).isOpen_compl.mem_nhds hn] with y hy
    exact fun _ ↦ hy
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hc : HasCompactSupport (fun z ↦ b z) := b.hasCompactSupport
  refine ⟨b,b.contDiff,hc,?_,?_⟩
  · intro j hj s
    by_contra he
    have hh : Γ j s ∈ Function.support b := he
    rw [b.support_eq] at hh
    exact hr' hh j hj ⟨s,rfl⟩
  have hf : Continuous (fun s ↦ b (Γ i s)) := b.continuous.comp (hγ i).2.1
  have he : ∀ᶠ s in atTop, b (Γ i s) = 0 := by
    filter_upwards [((hγ i).escape hk hd hQ hm).eventually
      (eventually_gt_atTop (r + ‖x‖))] with s hs
    apply b.zero_of_le_dist
    rw [dist_eq_norm]
    dsimp only [b]
    linarith [norm_sub_norm_le (Γ i s) x,norm_sub_norm_le x (Γ i s),
      norm_sub_rev x (Γ i s)]
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  have hi : IntegrableOn (fun s ↦ b (Γ i s)) (Ioi 0) := by
    apply IntegrableOn.mono_set _ (show Ioi (0:ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
    rw [← integrable_indicator_iff measurableSet_Ici]
    refine (integrableOn_iff_integrable_of_support_subset (s := Icc 0 T) ?_).mp ?_
    · intro s hs
      rw [support_indicator] at hs
      obtain ⟨hs',hs''⟩ := hs
      exact ⟨hs',le_of_not_ge (fun h ↦ hs'' (hT s h))⟩
    · exact (hf.continuousOn.integrableOn_compact isCompact_Icc).indicator measurableSet_Ici
  apply (integral_pos_iff_support_of_nonneg (fun s ↦ b.nonneg) hi).mpr
  have hopen : IsOpen (Function.support fun s ↦ b (Γ i s)) := isOpen_ne_fun hf continuous_const
  rw [Measure.restrict_apply hopen.measurableSet]
  exact (hopen.inter isOpen_Ioi).measure_pos volume
    ⟨1,by change x ∈ Function.support b; rw [b.support_eq]; exact mem_ball_self hr,zero_lt_one⟩

end HeunSpectralTrees.Selection
