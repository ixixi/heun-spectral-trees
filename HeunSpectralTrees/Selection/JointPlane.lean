module

public import HeunSpectralTrees.Selection.GlueSimplex
public import HeunSpectralTrees.Selection.JointConnected
public import HeunSpectralTrees.LowRadial.FanParameter

@[expose] public section

/-! # Connectedness of the joint simple-root locus -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.LowRadial HeunSpectralTrees.WidthClosure

theorem sorted_prescribed (θ : terminalSimplex k) : SortedEnds (prescribedEnds θ) :=
  ⟨θ.val,θ.property.1,θ.property.2.1,fun i ↦ ⟨θ.property.2.2 i,rfl⟩⟩

theorem realize_simplex (hk : 2 ≤ k) (hn : (normalizedTies k).Nonempty) :
    ∃ f : terminalSimplex k → Fin (k+1) → ℂ, Continuous f ∧
      (∀ θ X, Realizes prescribedEnds θ X → f θ = coefficientsOfRoots X) ∧
      range f = coefficientsOfRoots '' normalizedTies k := by
  obtain ⟨X,hx⟩ := hn
  obtain ⟨θ,hθ⟩ := tie_angles hk hx
  let : PreconnectedSpace (terminalSimplex k) :=
    isPreconnected_iff_preconnectedSpace.mp (terminalSimplex_convex k).isPreconnected
  have hi (d : terminalSimplex k) := (sorted_prescribed d).injective
  have hs := all_ends hk (continuous_prescribedEnds k) hi
    (fun d ↦ (sorted_prescribed d).one) (fun d ↦ (sorted_prescribed d).unit_norm) hθ
  choose Y hy using hs
  let f := coefficientsOfRoots ∘ Y
  have he (d : terminalSimplex k) (Z : Fin (k+1) → ℂ) (h : Realizes prescribedEnds d Z) :
      coefficientsOfRoots Z = f d := by
    funext j
    exact congrArg (fun Q : Polynomial ℂ ↦ Q.coeff j)
      (sorted_unique hk (sorted_prescribed d) h (hy d))
  refine ⟨f,continuous_invariant hk (continuous_prescribedEnds k) hi (fun d ↦ ⟨Y d,hy d⟩)
    (continuous_coefficientsOfRoots k).continuousOn he,fun d Z h ↦ (he d Z h).symm,?_⟩
  ext z
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨Y d,(hy d).1,rfl⟩
  rintro ⟨Z,hZ,rfl⟩
  obtain ⟨d,hd⟩ := tie_angles hk hZ
  exact ⟨d,(he d Z hd).symm⟩

theorem ties_connected (hk : 2 ≤ k) :
    IsPreconnected (coefficientsOfRoots '' normalizedTies k) := by
  rcases (normalizedTies k).eq_empty_or_nonempty with he|hn
  · rw [he,image_empty]
    exact isPreconnected_empty
  obtain ⟨f,hf,_,he⟩ := realize_simplex hk hn
  let : PreconnectedSpace (terminalSimplex k) :=
    isPreconnected_iff_preconnectedSpace.mp (terminalSimplex_convex k).isPreconnected
  rw [← he]
  exact isPreconnected_range hf

theorem joint_connected (hk : 2 ≤ k) :
    IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable} :=
  joint_connected_of_ties hk (ties_connected hk)

end HeunSpectralTrees.Selection
