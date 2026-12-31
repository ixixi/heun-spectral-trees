module

public import HeunSpectralTrees.Selection.ChartCover
public import HeunSpectralTrees.Selection.ChartCalibrate
public import HeunSpectralTrees.Selection.ChartExtension

/-!
# Pullback of the potential to a slit disk on the normalized cover
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Complex
open HeunSpectralTrees.Geometry
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

variable {k n : ℕ} {Q : ℂ[X]} {c t p x : ℂ} {μ : ProbabilityMeasure ℂ}

/-- No global injectivity is required for local supports. -/
theorem auxiliary_sheet_support (hk : 0 < k) (hd : Q.natDegree = k + 1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z)
    {w : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U) (hx : x ∈ U)
    (hw : AnalyticOnNhd ℂ w U) (hq : ∀ z ∈ U, Q.eval (w z) ≠ 0)
    (hflat : ∀ z ∈ U, deriv w z ^ k * (w z - t) = Q.eval (w z)) :
    ∃ a : ℂ, a ^ k = 1 ∧ ∀ᶠ y in 𝓝 x,
      auxiliaryPotential μ (w x) + ((y-x)*a).re ≤ auxiliaryPotential μ (w y) := by
  have hdw : deriv w x ≠ 0 := by
    intro h
    apply hq x hx
    rw [← hflat x hx,h,zero_pow hk.ne',zero_mul]
  have h₁ := (hw x hx).hasStrictDerivAt.eventually_left_inverse hdw
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (h₁.and (ho.eventually_mem hx))
  have hi : Set.InjOn w (ball x r) := fun z hz y hy h ↦ (hball z hz).1.symm.trans
    ((congrArg _ h).trans (hball y hy).1)
  have hsub : ball x r ⊆ U := fun y hy ↦ (hball y hy).2
  obtain ⟨a,ha,h⟩ := (auxiliary_support hk isOpen_ball (mem_ball_self hr) (hw.mono hsub)
    hi (fun z hz ↦ hq z (hsub hz)) (fun z hz ↦ hflat z (hsub hz)) hs he).2
  have hEq (z : ℂ) (hz : z ∈ U) : auxiliaryPotential μ (w z) = regularValue μ (w z) := by
    have ht : w z ≠ t := by
      intro h
      apply hq z hz
      rw [← hflat z hz,h,sub_self,mul_zero]
    exact auxiliaryPotential_eq (auxiliary_regular hk hd hm ht (hq z hz) hs he).1
  refine ⟨a,ha,?_⟩
  filter_upwards [h,ho.mem_nhds hx] with y hy hy'
  rwa [hEq x hx,hEq y hy']

/-- The local normalization records a genuine analytic map and its equation. -/
structure MarkedDisk (k n : ℕ) (Q : ℂ[X]) (t c : ℂ) where
  ψ : ℂ → ℂ
  R : ℝ
  pos : 0 < R
  center : ψ 0 = 0
  inj : Set.InjOn ψ (ball 0 R)
  regular : AnalyticOnNhd ℂ (projection k c ψ) (ball 0 R)
  equation : ∀ u ∈ ball 0 R, u ≠ 0 → Q.eval (projection k c ψ u) ≠ 0 ∧
    deriv (projection k c ψ) u ^ k * (projection k c ψ u - t) =
      Q.eval (projection k c ψ u) * ((n:ℂ)*u^(n-1)) ^ k

theorem exists_markedDisk (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : Q.rootMultiplicity c < k)
    (hn : n = coverOrder k Q t c) : Nonempty (MarkedDisk k n Q t c) := by
  obtain ⟨ψ,R,hR,h₀,hi,hr,he⟩ := marked_cover (t := t) hk hQ hm hn
  exact ⟨⟨ψ,R,hR,h₀,hi,hr,he⟩⟩

section

variable (D : MarkedDisk k n Q t c)

def MarkedDisk.sheet (p x : ℂ) : ℂ → ℂ := projection k c D.ψ ∘ rootLift n p x

theorem MarkedDisk.sheet_regular (hn : 0 < n) (hp : p ≠ 0) (hx : x^n = p) :
    AnalyticOnNhd ℂ (D.sheet p x) (slitDisk p (D.R^n)) := by
  intro u hu
  exact (D.regular _ (rootLift_mem hn hp hx D.pos hu).1).comp (rootLift_analytic x n hu.2)

theorem MarkedDisk.sheet_equation (hn : 0 < n) (hp : p ≠ 0) (hx : x^n = p)
    {z : ℂ} (hz : z ∈ slitDisk p (D.R^n)) :
    Q.eval (D.sheet p x z) ≠ 0 ∧
      deriv (D.sheet p x) z ^ k * (D.sheet p x z - t) = Q.eval (D.sheet p x z) := by
  obtain ⟨hu,hu'⟩ := rootLift_mem hn hp hx D.pos hz
  obtain ⟨hq,hf⟩ := D.equation _ hu hu'
  exact ⟨hq,projection_flat (D.regular _ hu) (rootLift_analytic x n hz.2)
    (Eventually.of_forall (rootLift_pow hn hp hx)) hf⟩

theorem MarkedDisk.sheet_zero (hk : 0 < k) (hn : 0 < n) (hp : p ≠ 0) (hx : x^n = p) :
    D.sheet p x 0 = c ∧ ContinuousAt (D.sheet p x) 0 := by
  have he : rootLift n p x 0 = 0 := eq_zero_of_pow_eq_zero (rootLift_pow hn hp hx 0)
  have hcont : ContinuousAt (rootLift n p x) 0 := by
    have h : 0 < (((n:ℂ)⁻¹).re) := by
      rw [show ((n:ℂ)⁻¹) = (((n:ℝ)⁻¹:ℝ):ℂ) by simp,ofReal_re]
      exact inv_pos.mpr (by exact_mod_cast hn)
    have h' := continuousAt_cpow_const_of_re_pos (z := (0:ℂ)/p) (Or.inl (by simp)) h
    exact (h'.comp' (f := fun z : ℂ ↦ z/p) (continuousAt_id.div_const p)).const_mul x
  refine ⟨by simp [MarkedDisk.sheet,projection,he,D.center,zero_pow hk.ne'],?_⟩
  exact (D.regular _ (show rootLift n p x 0 ∈ ball 0 D.R by rw [he]; exact mem_ball_self D.pos)).continuousAt.comp hcont

theorem MarkedDisk.sheet_calibration (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z)
    (hn : 0 < n) (hp : ‖p‖ = 1) (hx : x^n = p)
    (hpa : ∀ a : ℂ, a ^ k = 1 → (conj a / p).im ≠ 0)
    {r : ℝ} (hr : 0 < r) (hrR : r < D.R^n) :
    ∃ a : ℂ, a ^ k = 1 ∧ auxiliaryPotential μ c + r ≤
      auxiliaryPotential μ (D.sheet p x ((r:ℂ)*conj a)) := by
  have hp₀ := norm_pos_iff.mp (zero_lt_one.trans_eq hp.symm)
  have hw := D.sheet_regular hn hp₀ hx
  have hc := continuous_auxiliaryPotential hk hd hm hs he
  obtain ⟨h₀,hc₀⟩ := D.sheet_zero hk hn hp₀ hx
  have h := slit_calibration hk hp hpa (hc.comp_continuousOn hw.continuousOn)
    (hc.continuousAt.comp hc₀)
    (fun z hz ↦ auxiliary_sheet_support hk hd hm hs he (slitDisk_open _ _) hz hw
      (fun u hu ↦ (D.sheet_equation hn hp₀ hx hu).1)
      (fun u hu ↦ (D.sheet_equation hn hp₀ hx hu).2)) hr hrR
  simpa only [Function.comp_apply,h₀] using h

end

end HeunSpectralTrees.Selection
