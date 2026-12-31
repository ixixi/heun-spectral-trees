module

public import HeunSpectralTrees.Geometry.Stability
import Mathlib.Tactic.Linarith

/-! # A shortest ray through all regular high levels -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ}

theorem continuous_arclength (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (h₀ : ∀ s ≤ 0, γ s = t)
    (hγ : ∀ r s : ℝ, 0 ≤ r → r ≤ s → distanceTo k Q t (γ r) {γ s} = s-r) :
    Continuous γ := by
  have hmax (r : ℝ) : γ (max 0 r) = γ r := by
    rcases le_total 0 r with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h,h₀ 0 le_rfl,h₀ r h]
  have he (r s : ℝ) :
      distanceTo k Q t (γ r) {γ s} = |max 0 s - max 0 r| := by
    rw [← hmax r,← hmax s]
    rcases le_total (max 0 r) (max 0 s) with h|h
    · rw [hγ _ _ (le_max_left _ _) h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [distanceTo_symm,hγ _ _ (le_max_left _ _) h,abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h)]
  apply continuous_iff_continuousAt.mpr
  intro r
  apply (distanceTo_tendsto_iff hk hd hm t (γ r)).mp
  simp_rw [he]
  have hc : Continuous (fun s : ℝ => |max 0 s - max 0 r|) := by fun_prop
  simpa only [sub_self,abs_zero] using (hc.continuousAt (x := r)).tendsto

/-- Nested compact families of finite segments have a common member.
The time domain is the entire real line, with the negative half frozen
at the moving mark. -/
theorem exists_shortestRay (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t : ℂ) :
    ∃ γ, IsShortestRay k Q t γ ∧
      ∀ L, RegularLevel k Q t L → γ (levelCost k Q t L) ∈ highLevel k Q t L := by
  let I := {H : ℝ // RegularLevel k Q t H}
  obtain ⟨H₀,hH₀⟩ := (eventually_regularLevel hk hd hQ t).exists
  let i₀ : I := ⟨H₀,hH₀⟩
  have : Nonempty I := ⟨i₀⟩
  let S := fun i : I => {p : ℝ → ℂ |
    (∀ s, distanceTo k Q t t {p s} ≤ max 0 s) ∧
    (∀ s ≤ 0, p s = t) ∧
    (∀ r s : ℝ, 0 ≤ r → r ≤ s → s ≤ levelCost k Q t i.val →
      distanceTo k Q t (p r) {p s} = s-r) ∧
    ∀ L ≤ i.val, RegularLevel k Q t L → p (levelCost k Q t L) ∈ highLevel k Q t L}
  have hdist {f g : (ℝ → ℂ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun p => distanceTo k Q t (f p) {g p}) :=
    (continuous_distanceTo hk hd hm t).comp (hf.prodMk hg)
  have hclosed (i : I) : IsClosed (S i) := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun s => ?_) (IsClosed.inter
      (isClosed_iInter fun s => isClosed_iInter fun _ => ?_) (IsClosed.inter
      (isClosed_iInter fun r => isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => ?_)
      (isClosed_iInter fun L => isClosed_iInter fun _ => isClosed_iInter fun hL => ?_)))
    · exact isClosed_le (hdist continuous_const (continuous_apply s)) continuous_const
    · exact isClosed_eq (continuous_apply s) continuous_const
    · exact isClosed_eq (hdist (continuous_apply r) (continuous_apply s)) continuous_const
    · exact hL.2.2.isClosed.preimage (continuous_apply (levelCost k Q t L))
  have hcompact (i : I) : IsCompact (S i) := by
    apply (isCompact_univ_pi (fun s : ℝ =>
      compact_metric_ball hk hd hQ hm t t (max 0 s))).of_isClosed_subset (hclosed i)
    exact fun _ hp s _ => hp.1 s
  have hne (i : I) : (S i).Nonempty := i.property.segment hk hd hQ hm
  have hmono (i j : I) (hij : i.val ≤ j.val) : S j ⊆ S i := by
    have hle : levelCost k Q t i.val ≤ levelCost k Q t j.val := by
      rw [i.property.cost j.property hij hk hd hQ hm]
      exact le_add_of_nonneg_right (sub_nonneg.mpr hij)
    exact fun _ hp => ⟨hp.1,hp.2.1,fun r s hr hrs hs => hp.2.2.1 r s hr hrs (hs.trans hle),
      fun L hL => hp.2.2.2 L (hL.trans hij)⟩
  have hdir : Directed (· ⊇ ·) S := by
    intro i j
    rcases le_total i.val j.val with h|h
    · exact ⟨j,hmono i j h,Subset.rfl⟩
    · exact ⟨i,Subset.rfl,hmono j i h⟩
  obtain ⟨γ,hγ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hdir hne hcompact hclosed
  have hall := mem_iInter.mp hγ
  have h₀ := (hall i₀).2.1
  have hseg (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) :
      distanceTo k Q t (γ r) {γ s} = s-r := by
    obtain ⟨H,hH,hD⟩ := ((eventually_regularLevel hk hd hQ t).and
      ((levelCost_tendsto hk hd hQ hm t).eventually (eventually_ge_atTop s))).exists
    exact (hall ⟨H,hH⟩).2.2.1 r s hr hrs hD
  have hhit (L) (hL : RegularLevel k Q t L) :
      γ (levelCost k Q t L) ∈ highLevel k Q t L :=
    (hall ⟨L,hL⟩).2.2.2 L le_rfl hL
  exact ⟨γ,⟨h₀,continuous_arclength hk hd hm h₀ hseg,hseg,
    (eventually_regularLevel hk hd hQ t).mono hhit⟩,hhit⟩

/-- On every shortest ray, all sufficiently late arclength times occur
on the end, and height grows exactly at unit speed there. -/
theorem IsShortestRay.eventually_height (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    ∀ᶠ s in atTop, γ s ∈ highLevel k Q t (s + metricHeight k Q t) := by
  have ht : Tendsto (fun s : ℝ => s + metricHeight k Q t) atTop atTop :=
    tendsto_atTop.2 fun B => (eventually_ge_atTop (B - metricHeight k Q t)).mono
      fun _ h => sub_le_iff_le_add.mp h
  filter_upwards [ht.eventually hγ.2.2.2,ht.eventually (eventually_regularLevel hk hd hQ t)]
    with s h hreg
  change γ (levelCost k Q t (s + metricHeight k Q t)) ∈ _ at h
  rwa [show levelCost k Q t (s + metricHeight k Q t) = s by
    linarith [hreg.height hk hd hQ hm]] at h

theorem IsShortestRay.escape (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    Tendsto (fun s => ‖γ s‖) atTop atTop := by
  obtain ⟨C,hC,hbound⟩ := endHeight_bound_all hk hd hQ t
  apply tendsto_atTop.2
  intro B
  filter_upwards [hγ.eventually_height hk hd hQ hm,
    eventually_ge_atTop (Real.log (max 1 B) + C - metricHeight k Q t)] with s hs hs'
  have h₁ := (one_le_endRadius Q t).trans hs.1
  have hh := (abs_le.mp ((hbound (γ s) hs.1).trans (div_le_self hC.le h₁))).2
  rw [hs.2] at hh
  apply (le_max_right 1 B).trans
  apply (Real.log_le_log_iff (zero_lt_one.trans_le (le_max_left _ _))
    (zero_lt_one.trans_le h₁)).mp
  linarith

end HeunSpectralTrees.Geometry
