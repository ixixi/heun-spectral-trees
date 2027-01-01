module

public import HeunSpectralTrees.LowContact.BendArc

@[expose] public section

/-! # Joint convergence along the transported arms -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial


variable {ι : Type*} {L : Filter ι} {k d : ℕ} {X : ι → Fin (k+1) → ℂ}
  {x : Fin (k+1) → ℂ} {a : Arc} {j : Fin (k+1)} {C : ι → Fin (d+1) → ℂ}

theorem bend_follows (hk : 0 < k) (ha : Admissible k (ratio x) (x j) a)
    (hc : Tendsto C L (𝓝 0)) (hX : ∀ᶠ i in L, ∀ j, move (C i) (x j) = X i j) :
    Follows k L (fun i => ratio (X i)) (fun i => X i j) (fun i => bend x a (C i)) a := by
  have hT (s : ℝ) (hs : s ∈ unit) :
      Tendsto (fun i : ι × ℝ => (C i.1,a.z i.2)) (L ×ˢ 𝓝[unit] s) (𝓝 (0,a.z s)) :=
    (hc.comp tendsto_fst).prodMk_nhds ((ha.cont _ hs).tendsto.comp tendsto_snd)
  refine ⟨?_,?_,?_⟩
  · have he := eventually_safe x d (isCompact_Icc.image_of_continuousOn ha.cont)
    filter_upwards [hX,hc.eventually he] with i hi hi'
    exact bend_admissible hk ha hi (fun s hs => hi' _ ⟨s,hs,rfl⟩)
  · intro s hs
    have h : Tendsto (fun i : ι × ℝ => move (C i.1) (a.z i.2))
        (L ×ˢ 𝓝[unit] s) (𝓝 (move (0 : Fin (d+1) → ℂ) (a.z s))) :=
      ((move_continuous d).tendsto _).comp (hT s hs)
    rw [zero_move] at h
    exact h
  · intro s hs
    have hz : Safe x (0 : Fin (d+1) → ℂ) (a.z s) := by
      simp [Safe,factorAtZero,factorAtTip]
    have hy : Tendsto (fun i : ι × ℝ => a.y i.2) (L ×ˢ 𝓝[unit] s) (𝓝 (a.y s)) :=
      (ha.lift.continuousAt (isOpen_Ioo.mem_nhds hs)).continuousWithinAt.tendsto.comp tendsto_snd
    have he := hy.mul ((multiplier_analytic hz).continuousAt.tendsto.comp
      (hT s (Ioo_subset_Icc_self hs)))
    simp only [zero_multiplier,mul_one] at he
    exact he

end HeunSpectralTrees.LowContact.Motion
