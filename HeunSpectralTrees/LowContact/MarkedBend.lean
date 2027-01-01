module

public import HeunSpectralTrees.LowContact.MarkedArc
public import HeunSpectralTrees.LowContact.BentFollows

@[expose] public section

/-! # Bending arcs through a finite set of marked points -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

namespace Broken
variable {ι : Type*} {L : Filter ι} {k d : ℕ} {X : ι → Fin (k+1) → ℂ}
  {x x' : Fin (k+1) → ℂ} {j : Fin (k+1)} {a : Arc} {c : Fin (d+1) → ℂ}
  {S : Set ℝ} {C : ι → Fin (d+1) → ℂ}

theorem bend_admissible (hk : 0 < k) (ha : Track k (ratio x) (x j) S a)
    (h : ∀ i, move c (x i) = x' i) (hs : ∀ s ∈ unit, Safe x c (a.z s)) :
    Track k (ratio x') (x' j) S (bend x a c) := by
  have hT := continuousOn_const (c := c) |>.prodMk ha.cont
  refine ⟨(move_continuous d).comp_continuousOn hT,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [bend,ha.start,move]
  · simp only [bend,ha.finish,h]
  · simp [bend,ha.left]
  · simp [bend,ha.right]
  · intro s hh hn
    have hi := Ioo_subset_Icc_self hh
    have hc := (hT.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hh)
    exact (ha.lift s hh (left_ne_zero_of_mul hn)).mul
      ((multiplier_analytic (hs _ hi)).continuousAt.comp (f := fun s => (c,a.z s)) hc)
  · intro s hh hn
    exact (move_deriv c _).comp s (ha.deriv s hh hn)
  · intro s hh
    simp only [bend,mul_pow,ha.sheet _ hh]
    exact ratio_bend hk h _
  · exact fun s hh hn => mul_ne_zero (ha.nz _ hh hn) (multiplier_ne hk (hs _ (Ioo_subset_Icc_self hh)))
  · have hcl : ContinuousOn (fun s => densityChange x c (a.z s)) unit := fun s hh =>
      (change_analytic (hs s hh)).continuousAt.comp_continuousWithinAt (f := fun s => (c,a.z s)) (hT _ hh)
    have he : IntervalIntegrable (fun s => a.v s*a.y s) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ha.int
    have he' := he.mul_continuousOn (show ContinuousOn (fun s => densityChange x c (a.z s))
        (Set.uIcc (0:ℝ) 1) by rw [uIcc_of_le zero_le_one];exact hcl)
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp he').congr_fun _ measurableSet_Ioo
    intro s _
    simp only [bend,densityChange]
    ring

theorem bend_follows (hk : 0 < k) (ha : Track k (ratio x) (x j) S a) (hS : S.Finite)
    (hc : Tendsto C L (𝓝 0)) (hX : ∀ᶠ i in L, ∀ j, move (C i) (x j) = X i j) :
    Follows k L (fun i => ratio (X i)) (fun i => X i j) (fun i => bend x a (C i)) a S := by
  have hT (s : ℝ) (hs : s ∈ unit) :
      Tendsto (fun i : ι × ℝ => (C i.1,a.z i.2)) (L ×ˢ 𝓝[unit] s) (𝓝 (0,a.z s)) :=
    (hc.comp tendsto_fst).prodMk_nhds ((ha.cont _ hs).tendsto.comp tendsto_snd)
  refine ⟨?_,?_,?_⟩
  · have he := eventually_safe x d (isCompact_Icc.image_of_continuousOn ha.cont)
    filter_upwards [hX,hc.eventually he] with i hi hi'
    exact ⟨S,hS,bend_admissible hk ha hi (fun s hs => hi' _ ⟨s,hs,rfl⟩)⟩
  · intro s hs
    have h : Tendsto (fun i : ι × ℝ => move (C i.1) (a.z i.2))
        (L ×ˢ 𝓝[unit] s) (𝓝 (move (0 : Fin (d+1) → ℂ) (a.z s))) :=
      ((move_continuous d).tendsto _).comp (hT s hs)
    rw [zero_move] at h
    exact h
  · intro s hs he
    have hz : Safe x (0 : Fin (d+1) → ℂ) (a.z s) := by
      simp [Safe,factorAtZero,factorAtTip]
    have hy : Tendsto (fun i : ι × ℝ => a.y i.2) (L ×ˢ 𝓝[unit] s) (𝓝 (a.y s)) :=
      (ha.lift s hs (ha.nz _ hs he)).continuousWithinAt.tendsto.comp tendsto_snd
    have he := hy.mul ((multiplier_analytic hz).continuousAt.tendsto.comp
      (hT s (Ioo_subset_Icc_self hs)))
    simp only [zero_multiplier,mul_one] at he
    exact he

end Broken
end HeunSpectralTrees.LowContact.Motion
