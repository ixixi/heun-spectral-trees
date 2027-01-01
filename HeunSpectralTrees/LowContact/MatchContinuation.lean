module

public import HeunSpectralTrees.LowContact.Matched

@[expose] public section

/-! # Carrying the exchange state and recovering all reciprocal periods -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low

variable {k : ℕ} {A : ℝ → Fin (k+1) → Arm} {X Q : ℝ → Fin (k+1) → ℂ}
  {S : Set ℝ} {t : ℝ} {op : Operation k} {C : ℂ}

theorem matches_iff (op : Operation k) (a : Fin (k+1) → Arm) (q : Fin (k+1) → ℂ) (C : ℂ) :
    Matches op a q C ↔ ∀ j, Relation a q (selection j) (matchForm op C j) := by
  rw [Matches,forall_comm]
  apply forall_congr'
  intro j
  unfold Relation
  apply forall_congr'
  intro n
  have he (i : Fin (k+1)) : phaseWeight i * momentAt a q n (selection j i.succ) =
      scalar q * radialVector q n i := by
    simp only [selection,Fin.cons_succ,momentAt,Sum.elim_inr,radialVector]
    ring
  exact (match_test op C (scalar q) j (fun l => momentAt a q n (selection j l))
    (radialVector q n) he).symm

theorem matches_on (hk : 1 < k) (hs : StarTransport X A) (hS : S ⊆ unit)
    (hcon : IsPreconnected S) (hx : ContinuousOn X unit)
    (hq : ContinuousOn Q S) (hg : ∀ u ∈ S, Good (Q u))
    (e : Equiv.Perm (Fin (k+1))) (he : ∀ u ∈ S, ∀ j, X u (e j) = tips (Q u) j)
    {v : ℝ} (ht : t ∈ S) (hv : v ∈ S) :
    Matches op (A t) (Q t) C ↔ Matches op (A v) (Q v) C := by
  rw [matches_iff,matches_iff]
  exact forall_congr' fun j =>
    relation_on hk hs hS hcon hx hq hg e he (selection j) (matchForm op C j) ht hv

theorem matches_eta {V Y : ℝ → Fin (k+1) → ℝ → ℂ} {q : Fin (k+1) → ℂ}
    (hk : 1 < k) (h : LiftedStar X A V Y) (ht : t ∈ unit)
    (hi : ∀ i, HasEta (A t i)) (hQ : Good q) (e : Equiv.Perm (Fin (k+1)))
    (he : ∀ i, X t (e i) = tips q i)
    (hm : Matches op (A t) q C) (j : Fin (k+1)) :
    eta (A t j) * phaseWeight j = C * scalar q * Acts k op (periods q) j := by
  have hv := relation_eta hk h ht hi hQ e he ((matches_iff _ _ _ _).mp hm j)
  have h' (i : Fin (k+1)) : phaseWeight i * etaAt (A t) q (selection j i.succ) =
      scalar q * periods q i := by
    simp only [selection,Fin.cons_succ,etaAt,Sum.elim_inr,phaseWeight]
    rw [← mul_assoc,← mul_assoc,mul_comm _ (scalar q),mul_assoc (scalar q),← phase_add,
      show (-2*(i.val:ℤ) + 2*i.val) = 0 by ring,phase_zero,mul_one]
  exact (match_test op C (scalar q) j (fun l => etaAt (A t) q (selection j l))
    (periods q) h').mp hv

end Broken
end HeunSpectralTrees.LowContact.Motion
