module

public import HeunSpectralTrees.Main.MarkRatio
public import HeunSpectralTrees.Geometry.Orientation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Numbering the rays at a full tie starting from a prescribed ray -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Energy Set Filter Topology Complex
open scoped Real Classical
variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {a b : ℝ}

def stepAngle (k : ℕ) : ℝ := 2*π / ((k:ℝ)+1)

theorem stepAngle_pos (k : ℕ) : 0 < stepAngle k := by unfold stepAngle;positivity

theorem gap_number (hk : 0 < k) (hr : RegularMark p)
    (hγ : RayAt p γ) (hδ : RayAt p δ) (ha : Starts γ p.2 a) (hb : Starts δ p.2 b)
    (h : b-a ∈ Ioo 0 (2*π)) :
    ∃ m : Fin (k+1), m ≠ 0 ∧ b = a + m.val*stepAngle k := by
  obtain ⟨m,hm,hk',he⟩ := discrete_gap hγ hδ hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial _) hr.1 hr.2 ha hb h
  refine ⟨⟨m,by omega⟩,by simp;omega,?_⟩
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have he' : coneExponent k * (m*stepAngle k) = 2*m*(π/k) := by
    unfold coneExponent stepAngle
    field_simp
  have hh : b-a = m*stepAngle k :=
    mul_left_cancel₀ (coneExponent_pos k).ne' (he.trans he'.symm)
  exact sub_eq_iff_eq_add'.mp hh

theorem full_numbering (hk : 0 < k) (hr : RegularMark p)
    (hn : Nat.card {γ // RayAt p γ} = k+1) (hγ : RayAt p γ) (ha : Starts γ p.2 a) :
    ∃ Γ : Fin (k+1) → ℝ → ℂ,
      (∀ i, RayAt p (Γ i)) ∧ ∀ i, Starts (Γ i) p.2 (a + i.val*stepAngle k) := by
  let R := {γ // RayAt p γ}
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  have : Finite R := (shortestRay_count hk hd hQ hr.1 hr.2).2.1
  let := Fintype.ofFinite R
  have hv (i : R) : ∃ m : Fin (k+1), Starts i.val p.2 (a + m.val*stepAngle k) := by
    by_cases h : γ = i.val
    · exact ⟨0,by simpa [← h] using ha⟩
    obtain ⟨b,hb,hb'⟩ := starts_after hγ i.property hk hd hQ hr.1 hr.2 h ha
    obtain ⟨m,_,rfl⟩ := gap_number hk hr hγ i.property ha hb' hb
    exact ⟨m,hb'⟩
  choose f hf using hv
  have hinj : Function.Injective f := by
    intro i j hij
    have hi := hf i
    rw [hij] at hi
    exact Subtype.ext (i.property.eq_of_direction j.property hk hd hQ hr.1 hr.2 hi (hf j))
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj,by rw [Fintype.card_fin,← Nat.card_eq_fintype_card];exact hn⟩).2
  choose g hg using hsurj
  refine ⟨fun i => (g i).val,fun i => (g i).property,?_⟩
  intro i
  have hh := hf (g i)
  rwa [hg] at hh

end HeunSpectralTrees.Transfer
