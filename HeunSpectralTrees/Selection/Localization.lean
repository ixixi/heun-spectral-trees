module

public import HeunSpectralTrees.Selection.LimitRoots
public import HeunSpectralTrees.Selection.DiskSeparation
public import HeunSpectralTrees.Selection.ZeroMeasures
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Sequences

/-!
# Convex-hull localization for the eigenpolynomial plane
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {A : ℕ → Operator k} {B : Operator k}
  {S : ℕ → ℂ[X]} {b t : ℕ → ℂ} {a : ℂ} {r : ℝ}

theorem roots_eventually_in_disk
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) = b i • ((X - C (t i)) * S i))
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (hP : (B.Q k).rootSet ℂ ⊆ ball a r) :
    ∀ᶠ i in atTop, (S i).rootSet ℂ ⊆ ball a r := by
  obtain ⟨R,hR⟩ := roots_eventually_bounded hd he ha
  by_contra h
  have hex (n : ℕ) : ∃ i, n ≤ i ∧ ∃ v ∈ (S i).rootSet ℂ,
      (S i).rootSet ℂ ⊆ closedBall a ‖v-a‖ ∧ r ≤ ‖v-a‖ := by
    have hn : ¬ ∀ i ≥ n, (S i).rootSet ℂ ⊆ ball a r :=
      fun h' ↦ h (eventually_atTop.mpr ⟨n,h'⟩)
    obtain ⟨i, hi'⟩ := not_forall.mp hn
    obtain ⟨hi,hs⟩ := not_imp.mp hi'
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hs
    obtain ⟨v, hv, hmax⟩ := ((S i).rootSet_finite ℂ).isCompact.exists_isMaxOn
      ⟨x,hx⟩ ((continuous_id.sub (continuous_const (y := a))).norm.continuousOn)
    refine ⟨i, hi, v, hv, ?_, ?_⟩
    · intro y hy
      rw [mem_closedBall, dist_eq_norm]
      exact isMaxOn_iff.mp hmax y hy
    · rw [mem_ball, dist_eq_norm, not_lt] at hx'
      exact hx'.trans (isMaxOn_iff.mp hmax x hx)
  choose φ hφ v hv hv' hv'' using hex
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hbounded : ∀ᶠ n in atTop, v n ∈ closedBall 0 R := by
    filter_upwards [hφ'.eventually hR] with n hn
    exact hn (hv n)
  obtain ⟨w,_,ψ,hψ,hw⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq' hbounded.frequently
  have hφψ := hφ'.comp hψ.tendsto_atTop
  have hr (i : ℕ) : (S (φ (ψ i))).eval (v (ψ i)) = 0 := by
    have h₀ := hv (ψ i)
    rw [mem_rootSet, coe_aeval_eq_eval] at h₀
    exact h₀.2
  have hroot := extremal_limit_root (A := A ∘ φ ∘ ψ) (S := S ∘ φ ∘ ψ)
    (b := b ∘ φ ∘ ψ) (t := t ∘ φ ∘ ψ) (B := B) (a := a)
    (hd.comp hφψ) (hφψ.eventually he) (fun j hj l hl ↦ (ha j hj l hl).comp hφψ)
    hr (fun i ↦ hv' (ψ i)) hw
  have hbw : w ∈ ball a r := hP (by
    rw [mem_rootSet, coe_aeval_eq_eval]
    exact ⟨B.monic.ne_zero, hroot⟩)
  rw [mem_ball, dist_eq_norm] at hbw
  exact hbw.not_ge (ge_of_tendsto' (hw.sub (tendsto_const_nhds (x := a))).norm
    (fun i ↦ hv'' (ψ i)))

theorem zeroMeasure_compl_eq_zero {p : ℂ[X]} {K : Set ℂ} (hd : 0 < p.natDegree)
    (h : p.rootSet ℂ ⊆ K) : (zeroMeasure p : Measure ℂ) Kᶜ = 0 := by
  have hp : p ≠ 0 := by intro hp; simp [hp] at hd
  have hroot : ∀ x ∈ p.roots, x ∈ K := by
    intro x hx
    apply h
    rw [mem_rootSet, coe_aeval_eq_eval]
    exact ⟨hp, (mem_roots hp).mp hx⟩
  have haux (m : Multiset ℂ) (hm : ∀ x ∈ m, x ∈ K) : pointMasses m Kᶜ = 0 := by
    induction m using Multiset.induction_on with
    | empty => simp [pointMasses]
    | cons x m ih =>
      have hx := hm x (Multiset.mem_cons_self x m)
      have hh := ih (fun y hy ↦ hm y (Multiset.mem_cons_of_mem hy))
      simp [pointMasses_cons, hh, Measure.dirac_apply, Set.indicator, hx]
  rw [zeroMeasure_eq hd, Measure.smul_apply, haux _ hroot, smul_zero]

theorem support_of_eventually_closed {σ : ProbabilityMeasure ℂ}
    {μs : ℕ → ProbabilityMeasure ℂ} {K : Set ℂ} (hK : IsClosed K)
    (hw : Tendsto μs atTop (𝓝 σ))
    (h : ∀ᶠ i in atTop, (μs i : Measure ℂ) Kᶜ = 0) :
    (σ : Measure ℂ).support ⊆ K := by
  apply Measure.support_subset_of_isClosed hK
  change (σ : Measure ℂ) Kᶜ = 0
  have hm := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hK.isOpen_compl
  have heq : (fun i ↦ (μs i : Measure ℂ) Kᶜ) =ᶠ[atTop] fun _ ↦ 0 := h
  rw [liminf_congr heq, liminf_const] at hm
  exact nonpos_iff_eq_zero.mp hm

theorem support_zeroMeasure_limit {σ : ProbabilityMeasure ℂ} {j : ℕ}
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) = b i • ((X - C (t i)) * S i))
    (ha : ∀ l ∈ Finset.Icc 1 k, ∀ m ≤ l+1,
      Tendsto (fun i ↦ ((A i).Q l).coeff m) atTop (𝓝 ((B.Q l).coeff m)))
    (hw : Tendsto (fun i ↦ zeroMeasure (jet (S i) j)) atTop (𝓝 σ)) :
    (σ : Measure ℂ).support ⊆ convexHull ℝ ((B.Q k).rootSet ℂ) := by
  have hpos : 0 < (B.Q k).degree := by
    rw [← natDegree_pos_iff_degree_pos, B.degree_top]
    omega
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_root (B.Q k) hpos.ne'
  have hne : ((B.Q k).rootSet ℂ).Nonempty := ⟨q, by
    rw [mem_rootSet, coe_aeval_eq_eval]
    exact ⟨B.monic.ne_zero,hq⟩⟩
  have hfin := (B.Q k).rootSet_finite ℂ
  intro x hx
  refine mem_convexHull_of_mem_disks hfin hne ?_
  intro a R hR
  obtain ⟨v, hv, hmax⟩ := hfin.isCompact.exists_isMaxOn hne
    ((continuous_id.sub (continuous_const (y := a))).norm.continuousOn)
  have hv' := hR hv
  rw [mem_ball, dist_eq_norm] at hv'
  obtain ⟨r,hr,hr'⟩ := exists_between hv'
  have hP : (B.Q k).rootSet ℂ ⊆ ball a r := by
    intro y hy
    rw [mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt (isMaxOn_iff.mp hmax y hy) hr
  apply closedBall_subset_ball hr'
  refine support_of_eventually_closed isClosed_closedBall hw ?_ hx
  filter_upwards [roots_eventually_in_disk hd he ha hP,
    hd.eventually (eventually_gt_atTop j)] with i hi hi'
  refine zeroMeasure_compl_eq_zero (by rw [natDegree_jet]; omega) ?_
  exact (jet_roots_subset _ hi'.le).trans (convexHull_min (hi.trans ball_subset_closedBall)
    (convex_closedBall _ _))

end HeunSpectralTrees.Selection
