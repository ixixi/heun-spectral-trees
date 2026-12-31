module

public import HeunSpectralTrees.Selection.Equicontinuity
public import HeunSpectralTrees.Selection.Exclusion
public import HeunSpectralTrees.Selection.Discriminant

/-!
# Joint determinant limit from the geometric exclusion and the exterior germ
-/

@[expose] public noncomputable section

open Filter Topology Metric MeasureTheory

namespace HeunSpectralTrees.Selection

variable {k : ℕ} (A : Operator k) {U : JointPoint k → ℝ} {D : Set (JointPoint k)}

theorem determinant_limit (hk : 1 < k)
    (hD : IsOpen D) (hc : IsPreconnected {x ∈ D | (monicPolynomial x.1).Separable})
    (hs : IsOpen {x : JointPoint k | (monicPolynomial x.1).Separable})
    (huc : ∀ x ∈ D, ContinuousAt U x)
    (hU : ∀ x ∈ D, (monicPolynomial x.1).Separable →
      ∀ a b : JointPoint k, ∀ z : ℂ, x = a + z • b →
        AnalyticAt ℝ (fun s : ℂ ↦ U (a + s • b)) z)
    (hr : ∀ x ∈ D, (monicPolynomial x.1).eval x.2 ≠ 0)
    (hsep : ∀ x ∈ D, ¬ ∃ σ : ProbabilityMeasure ℂ, IsCompact (σ : Measure ℂ).support ∧
      ∀ᵐ z ∂volume, cauchy σ z ^ k = (z-x.2)/(monicPolynomial x.1).eval z)
    (hpatch : ∃ x ∈ D, ∀ᶠ y in 𝓝 x, Tendsto
      (fun i ↦ normalizedDet A i y) atTop (𝓝 (U y))) :
    TendstoLocallyUniformlyOn (normalizedDet A) U atTop D :=
  locally_uniform_determinant hD hc hs huc hU
    (fun x hx ↦ joint_exclusion A hk (hr x hx) (hsep x hx)) hpatch

def jointPointOf (t : ℂ) : JointPoint k := (fun i ↦ (A.Q k).coeff i, t)

theorem continuous_jointPointOf : Continuous (jointPointOf A) :=
  continuous_const.prodMk continuous_id

theorem jointDet_at (n : ℕ) (t : ℂ) :
    jointDet A n (jointPointOf A t) = (A.matrix n).charpoly.eval t := by
  simp only [jointDet,jointPointOf,recover_operator]

theorem normalizedDet_at (n : ℕ) (t : ℂ) :
    normalizedDet A n (jointPointOf A t) =
      Real.log ‖(A.matrix n).charpoly.eval t‖ / ((n:ℝ)+1) := by
  rw [normalizedDet,jointDet_at]

theorem determinant_limit_at (hL : TendstoLocallyUniformlyOn (normalizedDet A) U atTop D)
    {t : ℂ} (ht : jointPointOf A t ∈ D) :
    Tendsto (fun n ↦ Real.log ‖(A.matrix n).charpoly.eval t‖ / ((n:ℝ)+1))
      atTop (𝓝 (U (jointPointOf A t))) := by
  simpa only [normalizedDet_at] using hL.tendsto_at ht

end HeunSpectralTrees.Selection
