module

public import HeunSpectralTrees.Selection.JointScale
public import HeunSpectralTrees.Main.Domain

/-!
# Passing a chamber closure through the finite map of root labels
-/

@[expose] public noncomputable section

open Filter Topology Set Metric Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {X Y : Fin (k+1) → ℂ}

theorem coefficients_closed (k : ℕ) : IsClosedMap (coefficientsOfRoots (k := k)) := by
  have h : IsProperMap (coefficientsOfRoots (k := k)) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_coefficientsOfRoots k,?_⟩
    intro K hK
    obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    refine (isCompact_closedBall (0 : Fin (k+1) → ℂ) (R+1)).of_isClosed_subset
      (hK.isClosed.preimage (continuous_coefficientsOfRoots k)) ?_
    intro Z hz
    rw [mem_closedBall,dist_zero_right]
    exact (labelled_bound Z).trans (by gcongr; exact hR _ hz)
  exact h.isClosedMap

theorem permute_polynomial (σ : Equiv.Perm (Fin (k+1))) (X : Fin (k+1) → ℂ) :
    rootPolynomial (X ∘ σ) = rootPolynomial X :=
  Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)

theorem permute_coeffs (σ : Equiv.Perm (Fin (k+1))) (X : Fin (k+1) → ℂ) :
    coefficientsOfRoots (X ∘ σ) = coefficientsOfRoots X := by
  funext j
  rw [coefficientsOfRoots,coefficientsOfRoots,permute_polynomial]

theorem permute_mark (σ : Equiv.Perm (Fin (k+1))) (hX : X ∈ markedRoots k) :
    X ∘ σ ∈ markedRoots k := by
  obtain ⟨⟨hd,hn⟩,h⟩ := hX
  obtain ⟨hz,hi⟩ := divisor_ne_zero.mp hd
  refine ⟨⟨divisor_ne_zero.mpr ⟨fun j ↦ hz (σ j),hi.comp σ.injective⟩,?_⟩,?_⟩
  · rwa [permute_polynomial]
  · change ∃ γ, IsShortestRay k (rootPolynomial (X ∘ σ)) 0 γ ∧ terminalCoefficient γ = 1
    rw [permute_polynomial]
    exact h

theorem permutation_of_coeffs (hX : Function.Injective X)
    (he : coefficientsOfRoots Y = coefficientsOfRoots X) :
    ∃ σ : Equiv.Perm (Fin (k+1)), Y ∘ σ = X := by
  have hp : rootPolynomial Y = rootPolynomial X := by
    rw [← monicPolynomial_coefficientsOfRoots Y,he,monicPolynomial_coefficientsOfRoots]
  have h (i) : ∃ j, Y j = X i := by
    have hh : (rootPolynomial Y).eval (X i) = 0 := by
      rw [hp,eval_rootPolynomial]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [eval_rootPolynomial,Finset.prod_eq_zero_iff] at hh
    obtain ⟨j,_,hj⟩ := hh
    exact ⟨j,(sub_eq_zero.mp hj).symm⟩
  choose f hf using h
  have hi : Function.Injective f :=
    fun i j e ↦ hX ((hf i).symm.trans ((congrArg Y e).trans (hf j)))
  exact ⟨Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩,funext hf⟩

def markedPart (U : Set (Fin (k+1) → ℂ)) := markedRoots k ∩ coefficientsOfRoots ⁻¹' U

def markedLimit (U : Set (Fin (k+1) → ℂ)) :=
  coefficientsOfRoots '' closure (markedPart U)

theorem markedLimit_closed (U : Set (Fin (k+1) → ℂ)) : IsClosed (markedLimit U) :=
  coefficients_closed _ _ isClosed_closure

theorem markedLimit_iff (hx : Function.Injective X) (U : Set (Fin (k+1) → ℂ)) :
    coefficientsOfRoots X ∈ markedLimit U ↔ X ∈ closure (markedPart U) := by
  refine ⟨?_,fun h ↦ mem_image_of_mem _ h⟩
  rintro ⟨Y,hy,he⟩
  obtain ⟨σ,rfl⟩ := permutation_of_coeffs hx he
  have h : MapsTo (fun Z ↦ Z ∘ σ) (markedPart U) (markedPart U) := by
    intro Z hz
    exact ⟨permute_mark σ hz.1,by rw [mem_preimage,permute_coeffs]; exact hz.2⟩
  exact h.closure (continuous_pi fun j ↦ continuous_apply (σ j)) hy

end HeunSpectralTrees.Selection
