module

public import HeunSpectralTrees.Finite.LowTransit

@[expose] public section

/-! # Induction on contacts with the physical labels kept fixed -/

namespace HeunSpectralTrees.Finite.Low.PathData

open Set LowRadial LowContact.Motion LowContact.Motion.Broken
open scoped Real

noncomputable section

variable {k : ℕ} {A : ℝ → Fin (k+1) → Arm} {X Q : ℝ → Fin (k+1) → ℂ} {C : ℂ}
  {u v : ℝ} (h : PathData X Q A C)

include h

theorem next (single : SingleContact k) (ret : Returns k)
    (hv : Icc u v ⊆ unit) (huv : u < v) (hd : Apart X u v)
    (ha : Primary (A u) (Q u) C) :
    Branch (A v) (Q v) C ∧ (ContactAt (X v) → Primary (A v) (Q v) C) := by
  have hm (ho : InOrderOn Q u v) :
      Branch (A v) (Q v) C ∧ (ContactAt (X v) → Primary (A v) (Q v) C) :=
    ⟨Or.inl (h.propagate hv huv ho ha),fun _ => h.propagate hv huv ho ha⟩
  have he (t : ℝ) (ht : t ∈ Icc u v) (i : Fin (k+1)) :
      Complex.exp (Q t i) = X t ((Equiv.refl _) i) := h.logs t (hv ht) i
  by_cases hp : ∀ i, 0 < gap (Q u) i
  · exact hm (hd.initial h.pos h.hq huv (Equiv.refl _) he hp)
  push Not at hp
  obtain ⟨i,hi⟩ := hp
  have hz := le_antisymm hi (ha.1.bounds i).1
  have hu := hv (left_mem_Icc.mpr huv.le)
  have hlt := (h.sorted hu (fun i => (ha.1.bounds i).1)).2
  obtain ⟨h4,hp⟩ := single _ ha.1 hlt (h.prescribed hu ha.2) i hz
  obtain ⟨b,hr⟩ := nearer_case h.pos ha.1 hz
  exact (hd.choice h.pos h.hq huv (Equiv.refl _) he hz hp).elim hm
    (fun ho => h.step_exchange ret h4 hv huv ho ha hz hp hr)

theorem track (single : SingleContact k) (ret : Returns k) :
    ∀ t ∈ unit, Branch (A t) (Q t) C ∧ (ContactAt (X t) → Primary (A t) (Q t) C) := by
  let P (t : ℝ) := Branch (A t) (Q t) C ∧ (ContactAt (X t) → Primary (A t) (Q t) C)
  have hp : P 0 := ⟨Or.inl h.start_primary,fun _ => h.start_primary⟩
  apply finite_continuation h.contacts P hp
  intro u v hu huv hv hu' hd hpu
  have hI : Icc u v ⊆ unit := Icc_subset_Icc hu hv
  apply h.next single ret hI huv
  · exact fun t ht i j hij he => hd t ht ⟨hI (Ioo_subset_Icc_self ht),i,j,hij,he⟩
  rcases hu' with rfl|hu'
  · exact h.start_primary
  exact hpu.2 hu'.2

end
end HeunSpectralTrees.Finite.Low.PathData
