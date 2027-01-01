module

public import HeunSpectralTrees.LowRadial.RealizePath

@[expose] public section

/-! # Realization of cyclically symmetric terminal directions -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry Selection HeunSpectralTrees.Finite
open LowContact.Motion WidthClosure
noncomputable section

variable {k : ℕ} {D : Type} {B : D → Fin (k+1) → ℂ} {d : D}

/-- Rotate one shortest ray to obtain the entire prescribed regular set of ends. -/
theorem symmetric_realization (hk : 2 ≤ k) (hs : SortedEnds (B d))
    {c : ℂ} (hc : c ≠ 0) (he : ∀ i, c * B d i = B d (i+1)) :
    ∃ X, Realizes B d X := by
  let A := B d
  have hn (i) : A i ≠ 0 := norm_ne_zero_iff.mp (by rw [show A i = B d i from rfl,hs.unit_norm];exact one_ne_zero)
  have hd := divisor_ne_zero.mpr ⟨hn,hs.injective⟩
  have hm := regular_multiplicity hk (divisor_ne_zero.mp hd).2
  have hk' : 0 < k := by omega
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay hk' (natDegree_rootPolynomial A)
    (monic_rootPolynomial A) hm 0
  have hQ : rootPolynomial (c • A) = rootPolynomial A := by
    have hA : c • A = A ∘ Equiv.addRight 1 := funext he
    rw [hA]
    exact Equiv.prod_comp (Equiv.addRight (1:Fin (k+1))) (fun i => Polynomial.X - Polynomial.C (A i))
  let Γ (i) : ℝ → ℂ := A i • γ
  have hr (i : Fin (k+1)) : RayAt (A,(0:ℂ)) (Γ i) := by
    induction i using Fin.induction with
    | zero => simpa [Γ,A,hs.one] using hγ
    | succ i ih =>
      have hj : i.castSucc + 1 = i.succ := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt' (by simp [i.isLt])]
        rfl
      have hr' := (scale_shortest hk hd ih hc).1
      change IsShortestRay k (rootPolynomial (c • A)) 0 (c • Γ i.castSucc) at hr'
      rw [hQ,show c • Γ i.castSucc = Γ i.succ by simp only [Γ,A,← mul_smul,he,hj]] at hr'
      exact hr'
  have htc (i) : terminalCoefficient (Γ i) = terminalCoefficient γ * A i :=
    (scale_shortest hk hd hγ (hn i)).2.trans (mul_comm _ _)
  have hnγ := (hγ.terminal_limit hk' (natDegree_rootPolynomial A) (monic_rootPolynomial A) hm).1
  have hd' : divisorProduct ((terminalCoefficient γ)⁻¹ • A) ≠ 0 := by
    rw [divisor_homogeneous]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hnγ)) hd
  refine ⟨_,realizes_of_ends hk hs.injective hs.one hd' ?_⟩
  intro i
  obtain ⟨hr',ht⟩ := scale_shortest hk hd (hr i) (inv_ne_zero hnγ)
  refine ⟨_,hr',?_⟩
  rw [ht,htc,inv_mul_cancel_left₀ hnγ]

end
end HeunSpectralTrees.LowRadial
