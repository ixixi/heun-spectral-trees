module

public import HeunSpectralTrees.Selection.RankRows
public import HeunSpectralTrees.Selection.RankEnvelope
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp

/-!
# Full row rank after moving coincident labels together
-/

@[expose] public section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {ι κ : Type*} [Finite ι] [Fintype κ]
    {Γ : ι → ℝ → ℂ} {e : Fin (k+1) → κ} {X : κ → ℂ} {F : ι → Marked k → ℂ}

omit [Fintype κ] in
theorem independent_centres (hγ : ∀ i, RayAt p (Γ i)) (hinj : Function.Injective Γ)
    (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0) (hX : p.1 = X ∘ e) :
    LinearIndependent ℂ (fun i j ↦ rayMoment (Γ i) (X j)) := by
  let := Fintype.ofFinite ι
  have h := rayMoment_rows hγ hinj hk hm ht
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc i
  apply h c _ i
  rw [hX]
  ext j
  simpa only [Finset.sum_apply,Pi.smul_apply,Function.comp_apply,Pi.zero_apply]
    using congrFun hc (e j)

theorem centre_variation_surjective (hγ : ∀ i, RayAt p (Γ i))
    (hinj : Function.Injective Γ)
    (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0)
    (he : Function.Surjective e) (hX : p.1 = X ∘ e)
    (hd : ∀ i, ∀ v : Marked k, fderiv ℂ (F i) p v = (k:ℂ)⁻¹ *
      (v.2 * rayMoment (Γ i) p.2 - ∑ j, v.1 j * rayMoment (Γ i) (p.1 j))) :
    Function.Surjective (fun v : κ → ℂ ↦ fun i ↦ fderiv ℂ (F i) p (v ∘ e,0)) := by
  classical
  let M : Matrix ι κ ℂ := Matrix.of fun i j ↦ rayMoment (Γ i) (X j)
  have hM : LinearIndependent ℂ M.row := independent_centres hγ hinj hk hm ht hX
  intro y
  obtain ⟨v,hv⟩ := LinearIndependent.mulVec_surjective (M := M) hM y
  let n := fun l : κ ↦ ((Finset.univ.filter fun j ↦ e j = l).card : ℂ)
  have hn (l) : n l ≠ 0 := by
    obtain ⟨j,hj⟩ := he l
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_univ j,hj⟩⟩).ne'
  let u := fun j ↦ -(k:ℂ) * v j / n j
  refine ⟨u,?_⟩
  funext i
  have hh : ∑ j, u (e j) * rayMoment (Γ i) (X (e j)) = -(k:ℂ) * y i := by
    rw [← Finset.sum_fiberwise' Finset.univ e (fun j ↦ u j * rayMoment (Γ i) (X j)),
      ← congrFun hv i,Matrix.mulVec,dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    change n j * (u j * M i j) = -(k:ℂ) * (M i j * v j)
    rw [← mul_assoc,show n j * u j = -(k:ℂ) * v j from mul_div_cancel₀ _ (hn j),
      mul_assoc,mul_comm (v j)]
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  change fderiv ℂ (F i) p (u ∘ e,0) = y i
  rw [hd]
  simp only [hX,Function.comp_apply,zero_mul,zero_sub,hh,neg_mul,neg_neg,inv_mul_cancel_left₀ hk']

end HeunSpectralTrees.Selection
