module

public import HeunSpectralTrees.Selection.BarrierProduct
public import HeunSpectralTrees.Geometry.Sample
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Rigidity for a local maximum of the weighted configuration norm
-/

@[expose] public noncomputable section

open Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {X : Fin (k+1) → ℂ}

theorem weightedRoots_rigid (hX : divisorProduct X ≠ 0) :
    ∀ᶠ Y in 𝓝 X, weightedRoots Y = weightedRoots X → Y = X := by
  filter_upwards [eventually_one_power (Nat.succ_pos (barrierDegree k))
    (w := divisorProduct X ^ (barrierDegree k + 1)) (divisor_analytic X).continuousAt.tendsto]
    with Y hy he
  have hh : divisorProduct Y • Y = divisorProduct X • X :=
    (EuclideanSpace.equiv (Fin (k+1)) ℂ).symm.injective he
  have hz := congrArg divisorProduct hh
  rw [divisor_homogeneous,divisor_homogeneous,← pow_succ,← pow_succ] at hz
  rw [hy hz] at hh
  exact smul_right_injective _ hX hh

theorem weighted_maximum {G : (Fin (k+1) → ℂ) → (Fin (k+1) → ℂ)}
    (hX : divisorProduct X ≠ 0) (ha : AnalyticAt ℂ G X) (h₀ : G X = X)
    (hm : ∀ᶠ Y in 𝓝 X, ‖weightedRoots (G Y)‖ ≤ ‖weightedRoots X‖) :
    ∀ᶠ Y in 𝓝 X, G Y = X := by
  have hmax : IsLocalMax (norm ∘ (weightedRoots ∘ G)) X := by
    change ∀ᶠ Y in 𝓝 X, ‖weightedRoots (G Y)‖ ≤ ‖weightedRoots (G X)‖
    rwa [h₀]
  have hh := Complex.eventually_eq_of_isLocalMax_norm
    (((weightedRoots_analytic (G X)).comp ha).eventually_analyticAt.mono
      fun _ h ↦ h.differentiableAt) hmax
  have ht := ha.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [hh,ht.eventually (weightedRoots_rigid hX)] with Y he hh'
  exact hh' (by simpa only [Function.comp_apply,h₀] using he)

end HeunSpectralTrees.Selection
