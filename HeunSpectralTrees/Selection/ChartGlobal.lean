module

public import HeunSpectralTrees.Selection.ChartDirections
public import HeunSpectralTrees.Geometry.Ray

/-!
# Extending the calibrated ascent to every prescribed distance
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t x y z : ℂ} {μ : ProbabilityMeasure ℂ}

theorem auxiliaryPotential_diff (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) (x y : ℂ) :
    auxiliaryPotential μ y - auxiliaryPotential μ x ≤ distanceTo k Q t x {y} := by
  have h := auxiliaryPotential_dist hk hd hm hs he x y
  rw [dist_comm,Real.dist_eq] at h
  exact (le_abs_self _).trans h

theorem auxiliary_ascent (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) (x : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ y, distanceTo k Q t x {y} = R ∧ auxiliaryPotential μ y = auxiliaryPotential μ x + R := by
  let d := fun y ↦ distanceTo k Q t x {y}
  let H := auxiliaryPotential μ
  have hd' : Continuous d :=
    (continuous_distanceTo hk hd hm t).comp (continuous_const.prodMk continuous_id)
  have hc : Continuous H := continuous_auxiliaryPotential hk hd hm hs he
  let S := {y : ℂ | d y ≤ R} ∩ {y : ℂ | H y = H x + d y}
  have hS : IsCompact S := (compact_metric_ball hk hd hQ hm t x R).inter_right
    (isClosed_eq hc (continuous_const.add hd'))
  have h₀ : x ∈ S := by simp [S,d,distanceTo_self,hR]
  obtain ⟨y,⟨hy,hy'⟩,hmax⟩ := hS.exists_isMaxOn ⟨x,h₀⟩ hd'.continuousOn
  change d y ≤ R at hy
  change H y = H x + d y at hy'
  have hdy : d y = R := by
    by_contra h
    have hlt := lt_of_le_of_ne hy h
    obtain ⟨s,⟨z,hz,hz'⟩,h₁,h₂⟩ := ((local_auxiliary_ascent hk hd hm hs he y).and
      (Ioo_mem_nhdsGT (sub_pos.mpr hlt))).exists
    change H z = H y + s at hz'
    have hlow : H z - H x ≤ d z := auxiliaryPotential_diff hk hd hm hs he x z
    have hhigh : d z ≤ d y + s := by rw [← hz]; exact distanceTo_triangle hk hd hm t x y z
    have hmem : z ∈ S := ⟨show d z ≤ R by linarith,show H z = H x + d z by linarith⟩
    have hle : d z ≤ d y := hmax hmem
    linarith
  exact ⟨y,hdy,hy'.trans (congrArg (H x + ·) hdy)⟩

end HeunSpectralTrees.Selection
