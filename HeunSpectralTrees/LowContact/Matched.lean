module

public import HeunSpectralTrees.LowContact.BypassEta
public import HeunSpectralTrees.LowRadial.Cuts

@[expose] public section

/-! # The state of the continued weighted axes -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low

abbrev Operation (k : ℕ) := Option (Bool × Fin (k+1))

def Acts (k : ℕ) (op : Operation k) (V : Fin (k+1) → ℂ) :=
  match op with
  | none => V
  | some (b,i) => moveAt b i V

variable {k : ℕ}

def phaseWeight (i : Fin (k+1)) := phase k (-2*(i.val:ℤ))

def radialVector (Q : Fin (k+1) → ℂ) (n : ℕ) (i : Fin (k+1)) :=
  phaseWeight i * radialMoment Q i n

def Matches (op : Operation k) (A : Fin (k+1) → Arm) (Q : Fin (k+1) → ℂ) (C : ℂ) :=
  ∀ n j, (A j).moment n * phaseWeight j = C * scalar Q * Acts k op (radialVector Q n) j

theorem acts_add (op : Operation k) (v w : Fin (k+1) → ℂ) (l : Fin (k+1)) :
    Acts k op (fun i => v i + w i) l = Acts k op v l + Acts k op w l := by
  rcases op with _|⟨b,i⟩
  · rfl
  simp only [Acts,moveAt,leftEdge,rightEdge]
  split_ifs <;> ring

theorem acts_mul (op : Operation k) (x : ℂ) (v : Fin (k+1) → ℂ) (l : Fin (k+1)) :
    Acts k op (fun i => x * v i) l = x * Acts k op v l := by
  rcases op with _|⟨b,i⟩
  · rfl
  simp only [Acts,moveAt,leftEdge,rightEdge]
  split_ifs <;> ring

def selection (j : Fin (k+1)) : Fin ((k+1)+1) → Label k := Fin.cons (.inl j) Sum.inr

def matchForm (op : Operation k) (C : ℂ) (j : Fin (k+1)) :
    (Fin ((k+1)+1) → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap {
  toFun v := v 0 * phaseWeight j - C * Acts k op (fun i => phaseWeight i * v i.succ) j
  map_add' v w := by
    simp only [Pi.add_apply,mul_add]
    rw [acts_add];ring
  map_smul' c v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (phaseWeight _) c]
    rw [acts_mul];ring
}

theorem match_test (op : Operation k) (C D : ℂ) (j : Fin (k+1))
    (v : Fin ((k+1)+1) → ℂ) (u : Fin (k+1) → ℂ)
    (h : ∀ i, phaseWeight i*v i.succ = D*u i) :
    matchForm op C j v = 0 ↔ v 0 * phaseWeight j = C * D * Acts k op u j := by
  change v 0 * phaseWeight j - C * Acts k op (fun i => phaseWeight i*v i.succ) j = 0 ↔ _
  simp_rw [h]
  rw [acts_mul,sub_eq_zero,mul_assoc]

end Broken
end HeunSpectralTrees.LowContact.Motion
