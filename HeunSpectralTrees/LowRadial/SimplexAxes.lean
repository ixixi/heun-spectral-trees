module

public import HeunSpectralTrees.LowRadial.ParametricAxes
public import HeunSpectralTrees.LowRadial.SimplexEnds

@[expose] public section

/-! # Continuity of the marked seams, axes and projective tips on the open simplex -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry Selection HeunSpectralTrees.Finite
open WidthClosure LowContact.Motion
noncomputable section

variable {k : ℕ}

/-- No continuous enumeration of a polynomial's roots is required as input. -/
theorem simplex_axes (hk : 2 ≤ k) :
    ∃ (X : widthSimplex k → Fin (k+1) → ℂ) (Γ : widthSimplex k → Fin (k+1) → ℝ → ℂ)
      (d : ∀ w, Cycle (Γ w)),
      (∀ w, Realizes widthEnds w (X w) ∧ Fan (X w) (Γ w) ∧ PhysicalEquation (X w) (d w) ∧
        widths (Γ w) = w.val ∧ rootPolynomial (d w).tips = rootPolynomial (X w) ∧
        ∀ i, terminalCoefficient (Γ w i) = widthEnds w i) ∧
      (∀ i, Continuous (fun p : widthSimplex k × ℝ => Γ p.1 i p.2)) ∧
      (∀ i, Continuous (fun p : widthSimplex k × unit => (d p.1).axis i p.2)) ∧
      Continuous (fun w => (d w).tips) ∧
      Continuous (fun w i => (d w).tips i / (d w).tips 0) := by
  choose X hX using simplex_realization hk
  choose Γ hΓ hE using fun w => sorted_realization hk (hX w) (ends_sorted w)
  choose d hd using fun w => (hΓ w).physical
  have hW (w) := widths_match (hΓ w) (hE w)
  have hL (i) : Continuous (fun w => lengths (Γ w) i) := by
    simp only [lengths,hW,axisLength]
    exact ((continuous_apply i).comp continuous_subtype_val).div_const _
  have hA := parametric_axes hk (ends_continuous k) ends_sorted hX hΓ hE hd hL
  have ht (i) : Continuous (fun w => (d w).tips i) :=
    (hA i).comp (continuous_id.prodMk
      (continuous_const (y := (⟨1,by simp [unit]⟩:unit))))
  exact ⟨X,Γ,d,fun w => ⟨hX w,hΓ w,hd w,hW w,polynomial_tips (hΓ w) (hd w).tips,hE w⟩,
    continuous_of_rigidity hk (ends_continuous k) ends_sorted hX hΓ hE,hA,
    continuous_pi ht,continuous_pi fun i => (ht i).div (ht 0) fun w => (d w).nonzero (hΓ w) 0⟩

end
end HeunSpectralTrees.LowRadial
