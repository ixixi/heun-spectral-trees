module

public import HeunSpectralTrees.Main.RayModel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Uniqueness of the endpoint solution up to a common terminal constant -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Set Complex
open scoped Real
variable {k : ℕ} {ι : Type*} [Fintype ι] {i j : ι} {a : ι → ℝ} {c p q : ι → ℂ}

theorem circular_homogeneous (hk : 1 < k) (ha : OrderedAngles a)
    (hn : ∃ x y : ι, x ≠ y)
    (hp : ∀ i j, NextAngle a i j →
      p j = phase (coneExponent k * forwardGap a i j) * p i) :
    ∀ i, p i = 0 := by
  obtain ⟨u,v,huv⟩ := hn
  have : Nonempty ι := ⟨u⟩
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have h₁ : ∀ i, a x ≤ a i := fun i => hx i (Finset.mem_univ _)
  have h₂ : ∀ i, a i ≤ a y := fun i => hy i (Finset.mem_univ _)
  have hxy : x ≠ y := by
    rintro rfl
    exact huv (ha.inj ((le_antisymm (h₂ u) (h₁ u)).trans (le_antisymm (h₁ v) (h₂ v))))
  have hc := ha.next_of_close h₁ h₂ hxy
  have h (m : ι) : p m = phase (coneExponent k * (a m-a x)) * p x := by
    refine ha.propagate h₁ (fun j => p j = phase (coneExponent k * (a j-a x)) * p x)
      (by simp [phase]) ?_ m
    intro i j hij hi
    rw [hp i j (ha.next_of_step hij),hi,← mul_assoc,← phase_add,← mul_add,
      forwardGap,ite_eq_left hij.lt.le,show a j-a i+(a i-a x) = a j-a x by ring]
  have hw := hp y x hc
  rw [h y,← mul_assoc,← phase_add,← mul_add,
    show a y-a x = forwardGap a x y by rw [forwardGap,ite_eq_left (h₁ y)],
    add_comm (forwardGap a y x),hc.turn] at hw
  have hz : p x = 0 := by
    by_contra hh
    exact cone_rotation_ne hk (mul_right_cancel₀ hh (hw.symm.trans (one_mul _).symm))
  intro j
  rw [h j,hz,mul_zero]

theorem model_unique (hk : 1 < k) (ha : OrderedAngles a)
    (hn : ∃ x y : ι, x ≠ y)
    (hp : ∀ i j, NextAngle a i j →
      p j - (-2*I)*(π:ℂ)*c j =
        phase (coneExponent k * forwardGap a i j) * p i ∧
      q j - (-2*I)*(π:ℂ)*c j = q i) :
    (∀ j, p j = 2*(π:ℂ)*tipModel k a c j) ∧
    ∃ C : ℂ, ∀ j, q j = C + 2*(π:ℂ)*endModel a c j := by
  constructor
  · have h : ∀ j, p j - 2*(π:ℂ)*tipModel k a c j = 0 := by
      refine circular_homogeneous hk ha hn (p := fun j => p j - 2*(π:ℂ)*tipModel k a c j) ?_
      intro i j hij
      linear_combination (hp i j hij).1 - (2*(π:ℂ)) * hij.model hk c
    exact fun j => sub_eq_zero.mp (h j)
  obtain ⟨u,_,_⟩ := hn
  have : Nonempty ι := ⟨u⟩
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let C := q x - 2*(π:ℂ)*endModel a c x
  refine ⟨C,ha.propagate (fun j => hx j (Finset.mem_univ _))
    (fun j => q j = C + 2*(π:ℂ)*endModel a c j)
    (by unfold C;ring) ?_⟩
  intro i j hij hi
  linear_combination (hp i j (ha.next_of_step hij)).2 + hi - (2*(π:ℂ)) * hij.model ha c

end HeunSpectralTrees.Energy
