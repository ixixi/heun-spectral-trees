module

public import HeunSpectralTrees.Main.CornerCycle

import Mathlib.Data.Fin.Tuple.Sort
/-! # A cyclic enumeration and the gaps consumed by its outgoing incidences -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Complex Filter Set Polynomial
open scoped Topology Real
variable {k d : ℕ} {Q : ℂ[X]} {t : ℂ}

structure OutgoingList (k : ℕ) (Q : ℂ[X]) (t : ℂ) (d : ℕ)
    (σ : Fin d ≃ LocalRay k Q t) (θ : ℕ → ℝ) : Prop where
  many : 1 < d
  ordered : ∀ i, Consecutive (σ i) (σ (nextFin i))
  angle : ∀ i : Fin d, turnLift d θ (i.val+1) - turnLift d θ i.val =
    exitAngle (σ i) (σ (nextFin i))/(2*π)

theorem outgoing_list (hk : 3 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) (hu : IsTie k Q t) :
    ∃ d, ∃ (σ : Fin d ≃ LocalRay k Q t) (θ : ℕ → ℝ), OutgoingList k Q t d σ θ := by
  let Y := LocalRay k Q t
  have hk' : 0 < k := by omega
  have : Finite Y := (shortestRay_count hk' hd hQ hm ht).2.1
  let := Fintype.ofFinite Y
  let d := Fintype.card Y
  let ρ : Fin d ≃ Y := (Fintype.equivFin Y).symm
  have h2 : 1 < d := by
    obtain ⟨γ,δ,hγ,hδ,hne⟩ := hu
    exact Fintype.one_lt_card_iff.mpr ⟨(⟨γ,hγ⟩ : Y),⟨δ,hδ⟩,fun h ↦ hne (congrArg Subtype.val h)⟩
  let a := fun i : Y ↦ arg (terminalDirection i.val)
  let σ := (Tuple.sort (a ∘ ρ)).trans ρ
  let x := fun i : Fin d ↦ terminalDirection (σ i).val
  have hx (i) : ‖x i‖ = 1 := ((σ i).property.terminal_directions hk' hd hQ hm).1
  have ha : StrictMono (fun i ↦ arg (x i)) := by
    have hh : Monotone (fun i ↦ arg (x i)) := Tuple.monotone_sort (a ∘ ρ)
    apply hh.strictMono_of_injective
    intro i j h
    apply σ.injective
    apply Subtype.ext
    apply (σ i).property.eq_of_terminal (σ j).property hk' hd hQ hm
    exact (unit_phase (hx i)).symm.trans ((congrArg phase h).trans (unit_phase (hx j)))
  refine ⟨d,σ,turnTable (fun i ↦ arg (x i)),h2,?_,?_⟩
  · intro i
    refine ⟨σ.injective.ne (nextFin_ne h2 i),?_⟩
    intro l hl hl'
    obtain ⟨j,rfl⟩ := σ.surjective l
    have hj : j ≠ i := fun h ↦ hl (congrArg _ h)
    change gapAngle (x i) (x (nextFin i)) < gapAngle (x i) (x j)
    rw [forward_argument x hx ha (nextFin_ne h2 i),forward_argument x hx ha hj.symm]
    exact next_first ha (fun l ↦ ⟨neg_pi_lt_arg _,arg_le_pi _⟩) hj
      (fun h ↦ hl' (congrArg _ h))
  · intro i
    rw [turnTable_difference h2]
    exact congrArg (· / (2*π)) (forward_argument x hx ha (nextFin_ne h2 i)).symm

theorem OutgoingList.index {σ : Fin d ≃ LocalRay k Q t} {θ : ℕ → ℝ}
    (h : OutgoingList k Q t d σ θ) {i j : LocalRay k Q t} (hij : Consecutive i j) :
    ∃ l, i = σ l ∧ j = σ (nextFin l) := by
  obtain ⟨l,rfl⟩ := σ.surjective i
  refine ⟨l,rfl,?_⟩
  by_contra hn
  have hx := h.ordered l
  exact (hij.2 _ hx.1.symm (Ne.symm hn)).not_ge (hx.2 _ hij.1.symm hn).le

end HeunSpectralTrees.Planar
