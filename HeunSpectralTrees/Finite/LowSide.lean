module

public import HeunSpectralTrees.Finite.LowLogPath
public import HeunSpectralTrees.Finite.LowFlip
public import HeunSpectralTrees.LowRadial.TipHull

@[expose] public section

/-! # The two possible orders on a contact-free interval -/

namespace HeunSpectralTrees.Finite.Low

open Set LowRadial Complex
open scoped Real

noncomputable section

variable {k : ℕ} {X Q : ℝ → Fin (k+1) → ℂ} {u v : ℝ}

theorem sign_on_interior {f : ℝ → ℝ} (hc : Continuous f)
    (hn : ∀ t ∈ Ioo u v, f t ≠ 0) {s : ℝ} (hs : s ∈ Ico u v) (hp : 0 < f s)
    (t : ℝ) (ht : t ∈ Ioo u v) : 0 < f t := by
  by_contra! hh
  rcases hs.1.eq_or_lt with h|h
  · obtain ⟨r,hr,he⟩ := isPreconnected_Ico.intermediate_value
      (Ioo_subset_Ico_self ht) hs hc.continuousOn ⟨hh,hp.le⟩
    apply hn r ⟨hr.1.lt_of_ne ?_,hr.2⟩ he
    intro hr'
    exact hp.ne' (by rw [← h,hr',he])
  obtain ⟨r,hr,he⟩ := isPreconnected_Ioo.intermediate_value ht
    (show s ∈ Ioo u v from ⟨h,hs.2⟩) hc.continuousOn ⟨hh,hp.le⟩
  exact hn r hr he

def Apart (X : ℝ → Fin (k+1) → ℂ) (u v : ℝ) :=
  ∀ t ∈ Ioo u v, ∀ i j, i ≠ j → ¬ SameDirection (X t i) (X t j)

structure InOrderOn (Q : ℝ → Fin (k+1) → ℂ) (u v : ℝ) : Prop where
  nonneg : ∀ t ∈ Icc u v, ∀ i, 0 ≤ gap (Q t) i
  pos : ∀ t ∈ Ioo u v, ∀ i, 0 < gap (Q t) i

theorem InOrderOn.mk_of_pos (hc : Continuous Q) (huv : u < v)
    (hp : ∀ t ∈ Ioo u v, ∀ i, 0 < gap (Q t) i) : InOrderOn Q u v := by
  refine ⟨fun t ht i => ?_,hp⟩
  have hs : closure (Ioo u v) ⊆ {t | 0 ≤ gap (Q t) i} :=
    closure_minimal (fun t h => (hp t h i).le)
      (isClosed_le continuous_const (gap_continuous hc i))
  rw [closure_Ioo huv.ne] at hs
  exact hs ht

theorem InOrderOn.good (ho : InOrderOn Q u v)
    (σ : Equiv.Perm (Fin (k+1)))
    (he : ∀ t ∈ Icc u v, ∀ i, exp (Q t i) = X t (σ i))
    (hi : ∀ t ∈ Icc u v, Function.Injective (X t))
    (hh : ∀ t ∈ Icc u v, (0:ℂ) ∈ interior (convexHull ℝ (range (X t))))
    (t : ℝ) (ht : t ∈ Icc u v) : Good (Q t) := by
  have hm := tip_gap (hh t ht) σ (he t ht) (ho.nonneg t ht)
  exact ⟨fun i => ⟨ho.nonneg t ht i,(hm i).le⟩,fun i j h =>
    σ.injective (hi t ht (((he t ht i).symm.trans h).trans (he t ht j)))⟩

theorem Apart.ne_zero (hd : Apart X u v) (hk : 0 < k) (σ : Equiv.Perm (Fin (k+1)))
    (he : ∀ t ∈ Icc u v, ∀ i, exp (Q t i) = X t (σ i))
    (i : Fin (k+1)) (t : ℝ) (ht : t ∈ Ioo u v) : gap (Q t) i ≠ 0 := by
  intro h
  have hm := contact_of_gap h
  rw [he t (Ioo_subset_Icc_self ht),he t (Ioo_subset_Icc_self ht)] at hm
  exact hd t ht _ _ (σ.injective.ne (next_ne hk i)) hm

theorem Apart.initial (hd : Apart X u v) (hk : 0 < k) (hc : Continuous Q)
    (huv : u < v) (σ : Equiv.Perm (Fin (k+1)))
    (he : ∀ t ∈ Icc u v, ∀ i, exp (Q t i) = X t (σ i))
    (hp : ∀ i, 0 < gap (Q u) i) : InOrderOn Q u v := by
  apply InOrderOn.mk_of_pos hc huv
  exact fun t ht i => sign_on_interior (gap_continuous hc i) (hd.ne_zero hk σ he i)
    (left_mem_Ico.mpr huv) (hp i) t ht

end
end HeunSpectralTrees.Finite.Low
