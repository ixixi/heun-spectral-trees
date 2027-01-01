module

public import HeunSpectralTrees.Finite.LowMeasured

@[expose] public section

/-! # A single branch covers each closed interval between contacts -/

namespace HeunSpectralTrees.Finite.Low

open Set LowRadial LowContact.Motion LowContact.Motion.Broken
open scoped Real

noncomputable section

variable {k : ℕ} {A : ℝ → Fin (k+1) → Arm} {X Q : ℝ → Fin (k+1) → ℂ} {C : ℂ}

theorem PathData.follow (h : PathData X Q A C) (single : SingleContact k)
    {u v : ℝ} (hv : Icc u v ⊆ unit) (huv : u < v) (hd : Apart X u v)
    (ha : Primary (A u) (Q u) C) :
    ∃ (R : ℝ → Fin (k+1) → ℂ) (σ : Equiv.Perm (Fin (k+1))) (op : Operation k),
      Continuous R ∧ ∀ t ∈ Icc u v, Good (R t) ∧
        (∀ j, X t (σ j) = tips (R t) j) ∧ Matches op (A t) (R t) C := by
  have he (t : ℝ) (ht : t ∈ Icc u v) (i : Fin (k+1)) :
      Complex.exp (Q t i) = X t ((Equiv.refl _) i) := h.logs t (hv ht) i
  have hm (ho : InOrderOn Q u v) (t : ℝ) (ht : t ∈ Icc u v) :
      Good (Q t) ∧ (∀ j, X t ((Equiv.refl _) j) = tips (Q t) j) ∧
      Matches none (A t) (Q t) C := by
    have hg (s) (hs : s ∈ Icc u v) := (h.sorted (hv hs) (ho.nonneg s hs)).1
    exact ⟨hg t ht,fun j => (he t ht j).symm,
      (matches_on h.index h.hs hv isPreconnected_Icc h.hc h.hq.continuousOn hg
       (Equiv.refl _) (fun s hs j => (he s hs j).symm)
       (left_mem_Icc.mpr huv.le) ht).mp ha.2⟩
  by_cases hp : ∀ i, 0 < gap (Q u) i
  · exact ⟨Q,_,none,h.hq,hm (hd.initial h.pos h.hq huv _ he hp)⟩
  push Not at hp
  obtain ⟨i,hi⟩ := hp
  have hz := le_antisymm hi (ha.1.bounds i).1
  have hu := hv (left_mem_Icc.mpr huv.le)
  have hlt := (h.sorted hu (fun i => (ha.1.bounds i).1)).2
  obtain ⟨_,hp⟩ := single _ ha.1 hlt (h.prescribed hu ha.2) i hz
  obtain ⟨b,hr⟩ := nearer_case h.pos ha.1 hz
  rcases hd.choice h.pos h.hq huv _ he hz hp with ho|ho
  · exact ⟨Q,_,none,h.hq,hm ho⟩
  refine ⟨fun t => swapLog (Q t) i,Equiv.swap i (i+1),some (b,i),
    swapLog_continuous h.hq i,fun t ht => ?_⟩
  obtain ⟨hg,_,hh⟩ := h.exchanged hv huv ho ha hz hr t ht
  exact ⟨hg,fun j => ((swapLog_exp _ _ _).trans (he t ht _)).symm,hh⟩

end
end HeunSpectralTrees.Finite.Low
