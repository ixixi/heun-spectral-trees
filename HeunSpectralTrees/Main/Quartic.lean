module

public import HeunSpectralTrees.Main.ThreeProblems
public import HeunSpectralTrees.Periods.VerticalPeriod
public import HeunSpectralTrees.Periods.QuarticTest

@[expose] public section

/-! # The quartic equation and the elementary star family -/

noncomputable section
namespace HeunSpectralTrees
open Geometry Selection Periods Polynomial MeasureTheory Filter Topology
open Bornology Metric Operator Planar Transfer Set
theorem quartic_characterization (A : Operator 3)
    (hn : ¬ Collinear ℝ ((A.Q 3).roots.toFinset : Set ℂ)) :
    let Q := A.Q 3
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      ∀ ρ : Measure ℂ, let F := cauchy ρ;
        (IsFiniteMeasure ρ ∧ IsCompact ρ.support ∧
          (∀ t ∈ ρ.support, Q.eval t ≠ 0 → ∃ σ : ProbabilityMeasure ℂ,
            IsCompact (σ : Measure ℂ).support ∧
            ∀ᵐ z ∂volume, cauchy σ z ^ 3 = (z-t) / Q.eval z) ∧
          (∀ᶠ t in cobounded ℂ,
            81 * Q.eval t * iteratedDeriv 3 F t +
            162 * Q.derivative.eval t * iteratedDeriv 2 F t +
            90 * Q.derivative.derivative.eval t * deriv F t +
            10 * Q.derivative.derivative.derivative.eval t * F t + 30 = 0)) ↔
            ρ = (μ : Measure ℂ) :=
  quartic_uniqueness A hn (joint_connected (by decide)) (connected_exterior A (by decide) hn)
theorem star_selection {k : ℕ} (A : Operator k) (hk : 3 ≤ k) (hQ : A.Q k = X^(k+1)-X) :
    spectralTree k (A.Q k) = radialStar k ∧
    (starLaw k).support = radialStar k ∧
    Tendsto A.spectralMeasure atTop (𝓝 (⟨starLaw k,star_probability (by omega)⟩ :
      ProbabilityMeasure ℂ)) ∧
    Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
      (radialStar k)) atTop (𝓝 0) :=
  selected_star A hk hQ (joint_connected (by omega))
    (connected_exterior A hk (star_noncollinear A hk hQ))

open Complex in
theorem vertical_jump
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    let Q := (X^4+C I*X : ℂ[X])
    let t := I*x
    ordinaryPoint 3 Q t ∧
      ∃ γ δ A B n, PairAt 3 Q t γ δ ∧ TwoBranches 3 Q t γ δ A B ∧
        IntegralBranch 3 Q t γ A ∧ IntegralBranch 3 Q t δ B ∧
        PairedPeriod 3 Q t (liftedAction (A-B) n) (jumpEta 3 A B) ∧
        (liftedAction (A-B) n t).re = 0 ∧
        (jumpEta 3 A B t).im = 0 ∧ (jumpEta 3 A B t).re ≠ 0 := by
  apply vertical_period Finite.third_orientation (joint_connected (by decide)) _ hx
  let P := (X^4-X : ℂ[X])
  have hd : P.natDegree = 3+1 :=
    (natDegree_sub_eq_left_of_natDegree_lt (by simp)).trans (by simp)
  have hm : P.Monic := (monic_X_pow 4).sub_of_left (by simp)
  let A : Operator 3 := ⟨fun i => if i = 3 then P else 0,by decide,
    fun i _ => by split <;> simp_all only [natDegree_zero,le_refl,Nat.zero_le],hd,hm⟩
  exact connected_exterior A (by decide) (star_noncollinear A (by decide) rfl)

end HeunSpectralTrees
