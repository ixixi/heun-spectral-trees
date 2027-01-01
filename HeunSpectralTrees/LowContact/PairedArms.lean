module

public import HeunSpectralTrees.LowContact.RadialMotion

@[expose] public section

/-! # Linear identities coupling transported and radial moments -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k m : ℕ} {A : Fin (k+1) → Arm} {Q : Fin (k+1) → ℂ}

abbrev Label (k : ℕ) := Fin (k+1) ⊕ Fin (k+1)

def paired (hk : 1 < k) (A : Fin (k+1) → Arm) (Q : Fin (k+1) → ℂ) : Label k → Arm := by
  classical
  exact Sum.elim A (fun i => if h : Good Q then radialArm hk h i else A i)

def momentAt (A : Fin (k+1) → Arm) (Q : Fin (k+1) → ℂ) (n : ℕ) : Label k → ℂ :=
  Sum.elim (fun i => (A i).moment n) (fun i => scalar Q * radialMoment Q i n)

def etaAt (A : Fin (k+1) → Arm) (Q : Fin (k+1) → ℂ) : Label k → ℂ :=
  Sum.elim (fun i => eta (A i)) (fun i => scalar Q * phase k (2*i.val) * periods Q i)

theorem paired_inr (hk : 1 < k) (A : Fin (k+1) → Arm) (hQ : Good Q) (i : Fin (k+1)) :
    paired hk A Q (.inr i)=radialArm hk hQ i := by simp [paired,hQ]

theorem paired_moment (hk : 1 < k) (hQ : Good Q) (A : Fin (k+1) → Arm) (n : ℕ)
    (i : Label k) : (paired hk A Q i).moment n=momentAt A Q n i := by
  cases i with
  | inl i => rfl
  | inr i => rw [paired_inr hk A hQ];exact radial_moment hk hQ i n

theorem paired_eta (hk : 1 < k) (hQ : Good Q) (A : Fin (k+1) → Arm)
    (i : Label k) : eta (paired hk A Q i)=etaAt A Q i := by
  cases i with
  | inl i => rfl
  | inr i => rw [paired_inr hk A hQ];exact radial_eta hk hQ i

def Relation (A : Fin (k+1) → Arm) (Q : Fin (k+1) → ℂ)
    (j : Fin (m+1) → Label k) (f : (Fin (m+1) → ℂ) →L[ℂ] ℂ) :=
  ∀ n, f (fun i => momentAt A Q n (j i)) = 0

theorem relation_iff (hk : 1 < k) (hQ : Good Q) (A : Fin (k+1) → Arm)
    (j : Fin (m+1) → Label k) (f : (Fin (m+1) → ℂ) →L[ℂ] ℂ) :
    Relation A Q j f ↔ Vanishes (paired hk A Q ∘ j) f := by
  simp only [Relation,Vanishes,Function.comp_apply,paired_moment hk hQ]

end Broken
end HeunSpectralTrees.LowContact.Motion
