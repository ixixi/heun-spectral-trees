module

public import HeunSpectralTrees.Selection.Barrier
public import HeunSpectralTrees.Geometry.TerminalDirection

/-!
# Marking a minimizing seam by normalizing its terminal coefficient
-/

@[expose] public noncomputable section

open Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {X : Fin (k+1) → ℂ} {γ : ℝ → ℂ} {b : ℂ}

def rayEnds (X : Fin (k+1) → ℂ) : Set ℂ :=
  {z | ∃ γ, RayAt (X,(0:ℂ)) γ ∧ terminalCoefficient γ = z}

def markedRoots (k : ℕ) : Set (Fin (k+1) → ℂ) :=
  {X | X ∈ oneRayRoots k ∧ 1 ∈ rayEnds X}

def normalizedTies (k : ℕ) : Set (Fin (k+1) → ℂ) :=
  {X | divisorProduct X ≠ 0 ∧ Nat.card {γ // RayAt (X,(0:ℂ)) γ} = k+1 ∧ 1 ∈ rayEnds X}

theorem scale_shortest (hk : 2 ≤ k) (hx : divisorProduct X ≠ 0)
    (hγ : RayAt (X,(0:ℂ)) γ) (hb : b ≠ 0) :
    RayAt (b • X,(0:ℂ)) (b • γ) ∧ terminalCoefficient (b • γ) = b * terminalCoefficient γ := by
  have hm := regular_multiplicity hk (divisor_ne_zero.mp hx).2
  have hd := natDegree_rootPolynomial X
  have hQ := monic_rootPolynomial X
  have hk' : 0 < k := by omega
  have h := similar_ray (p := (X,0)) hγ hk' hm hb 0
  have hs : similar 0 b (X,(0:ℂ)) = (b • X,0) := by
    apply Prod.ext
    · funext j
      simp [similar]
    · simp [similar]
  rw [hs] at h
  simp only [zero_add] at h
  refine ⟨h,?_⟩
  let Y := b • X
  have hi : Function.Injective Y := fun i j e ↦
    (divisor_ne_zero.mp hx).2 (mul_left_cancel₀ hb e)
  have ht := h.terminal_limit hk' (natDegree_rootPolynomial Y) (monic_rootPolynomial Y)
    (regular_multiplicity hk hi)
  exact tendsto_nhds_unique ht.2.1
    (((hγ.terminal_limit hk' hd hQ hm).2.1.const_mul b).congr'
      (Eventually.of_forall fun s ↦ (mul_div_assoc b (γ s) (Real.exp s:ℂ)).symm))

theorem rayEnds_nonzero (hk : 2 ≤ k) (hx : divisorProduct X ≠ 0)
    (hb : b ∈ rayEnds X) : b ≠ 0 := by
  obtain ⟨γ,hγ,rfl⟩ := hb
  exact (hγ.terminal_limit (by omega) (natDegree_rootPolynomial X) (monic_rootPolynomial X)
    (regular_multiplicity hk (divisor_ne_zero.mp hx).2)).1

theorem mark_scale (hk : 2 ≤ k) (hx : divisorProduct X ≠ 0)
    (hb : b ∈ rayEnds X) : 1 ∈ rayEnds (b⁻¹ • X) := by
  have hn := rayEnds_nonzero hk hx hb
  obtain ⟨γ,hγ,he⟩ := hb
  obtain ⟨h,h'⟩ := scale_shortest hk hx hγ (inv_ne_zero hn)
  exact ⟨_,h,h'.trans (by rw [he,inv_mul_cancel₀ hn])⟩

theorem normalize_tie (hk : 2 ≤ k) (hx : divisorProduct X ≠ 0)
    (hn : Nat.card {γ // RayAt (X,(0:ℂ)) γ} = k+1) (hb : b ∈ rayEnds X) :
    b⁻¹ • X ∈ normalizedTies k := by
  have hnz := inv_ne_zero (rayEnds_nonzero hk hx hb)
  have hy : divisorProduct (b⁻¹ • X) ≠ 0 := by
    rw [divisor_homogeneous]
    exact mul_ne_zero (pow_ne_zero _ hnz) hx
  refine ⟨hy,?_,mark_scale hk hx hb⟩
  obtain ⟨_,hf,hc⟩ := shortestRay_count (t := 0) (by omega : 0 < k)
    (natDegree_rootPolynomial (b⁻¹ • X)) (monic_rootPolynomial _)
    (regular_multiplicity hk (divisor_ne_zero.mp hy).2) (divisor_nonroot hy)
  let f : {γ // RayAt (X,(0:ℂ)) γ} → {γ // RayAt (b⁻¹ • X,(0:ℂ)) γ} :=
    fun γ ↦ ⟨_,(scale_shortest hk hx γ.property hnz).1⟩
  have hi : Function.Injective f := by
    intro γ δ he
    exact Subtype.ext (smul_right_injective _ hnz (congrArg Subtype.val he))
  exact le_antisymm hc (hn.symm.trans_le (Nat.card_le_card_of_injective f hi))

end HeunSpectralTrees.Selection
