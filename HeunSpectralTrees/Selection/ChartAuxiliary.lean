module

public import HeunSpectralTrees.Selection.ChartEquation
public import HeunSpectralTrees.Selection.ChartValue

/-!
# Convexity and the unit bound on every convex flat chart
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Complex Polynomial

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t x : ℂ} {μ : ProbabilityMeasure ℂ}
    {w : ℂ → ℂ} {U : Set ℂ}

/-- The auxiliary equation gives local affine lower supports, even over the support of μ. -/
theorem auxiliary_support (hk : 0 < k) (ho : IsOpen U) (hx : x ∈ U)
    (hw : AnalyticOnNhd ℂ w U) (hinj : Set.InjOn w U)
    (hq : ∀ z ∈ U, Q.eval (w z) ≠ 0)
    (hflat : ∀ z ∈ U, deriv w z ^ k * (w z - t) = Q.eval (w z))
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    ContinuousAt (regularValue μ ∘ w) x ∧
    ∃ a : ℂ, a ^ k = 1 ∧ ∀ᶠ y in 𝓝 x,
      regularValue μ (w x) + ((y-x)*a).re ≤ regularValue μ (w y) := by
  classical
  let g := U.piecewise w (fun _ ↦ 0)
  have hm : Measurable g :=
    hw.continuousOn.measurable_piecewise continuous_const.continuousOn ho.measurableSet
  have hg (z : ℂ) (hz : z ∈ U) : g z = w z := Set.piecewise_eq_of_mem _ _ _ hz
  have heq (z : ℂ) (hz : z ∈ U) : w =ᶠ[𝓝 z] g := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact (hg y hy).symm
  have ha : AnalyticOnNhd ℂ g U := fun z hz ↦ (hw z hz).congr (heq z hz)
  have hi : Set.InjOn g U := fun z hz y hy h ↦ hinj hz hy
    ((hg z hz).symm.trans (h.trans (hg y hy)))
  have hq' (z : ℂ) (hz : z ∈ U) : Q.eval (g z) ≠ 0 := by rw [hg z hz]; exact hq z hz
  have hf (z : ℂ) (hz : z ∈ U) : deriv g z ^ k * (g z - t) = Q.eval (g z) := by
    rw [← (heq z hz).deriv_eq,hg z hz,hflat z hz]
  have hd (z : ℂ) (hz : z ∈ U) : deriv g z ≠ 0 := by
    intro h
    apply hq' z hz
    rw [← hf z hz,h,zero_pow hk.ne',zero_mul]
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have hv : closure (ball x r) ⊆ U :=
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans hr'
  obtain ⟨W,B,c,hW,hW',hB,_,hmx⟩ := auxiliary_envelope_compact hk hm ha hi hd hq' hf hs he
    isOpen_ball (convex_ball x r) ((isCompact_closedBall x r).of_isClosed_subset
      isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall)) hv
  have heW : regularValue μ ∘ w =ᶠ[𝓝 x] W := by
    filter_upwards [ball_mem_nhds x hr] with z hz
    change regularValue μ (w z) = W z
    have hz' := hv (subset_closure hz)
    rw [← hg z hz']
    exact chart_regularValue (isOpen_ball.mem_nhds hz) (ha.mono (subset_closure.trans hv))
      (hd z hz') hW.continuous.continuousAt hW'
  refine ⟨hW.continuous.continuousAt.congr heW.symm,?_⟩
  obtain ⟨a,ha',ha''⟩ := (hmx x (mem_ball_self hr)).1
  refine ⟨a,hB ha',?_⟩
  have hex : regularValue μ (w x) = W x := heW.eq_of_nhds
  filter_upwards [ball_mem_nhds x hr,heW] with y hy hy'
  have hle : c a + (y*a).re ≤ W y := (hmx y hy).2 ⟨a,ha',rfl⟩
  change regularValue μ (w y) = W y at hy'
  change c a + (x*a).re = W x at ha''
  rw [hy',hex,sub_mul,sub_re]
  linarith

theorem auxiliary_envelope (hk : 0 < k) (ho : IsOpen U) (hc : Convex ℝ U)
    (hw : AnalyticOnNhd ℂ w U) (hinj : Set.InjOn w U)
    (hq : ∀ z ∈ U, Q.eval (w z) ≠ 0)
    (hflat : ∀ z ∈ U, deriv w z ^ k * (w z - t) = Q.eval (w z))
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    ∃ (B : Set ℂ) (c : ℂ → ℝ), B ⊆ {a | a ^ k = 1} ∧ B.Finite ∧
      ∀ z ∈ U, IsGreatest ((fun a ↦ c a + (z*a).re) '' B) (regularValue μ (w z)) := by
  classical
  have hloc (x : ℂ) (hx : x ∈ U) := auxiliary_support hk ho hx hw hinj hq hflat hs he
  have hfin : Set.Finite {a : ℂ | a ^ k = 1} :=
    (nthRootsFinset k (1 : ℂ)).finite_toSet.subset (fun _ hz ↦ (mem_nthRootsFinset hk _).mpr hz)
  exact envelope_of_local_support hc (H := regularValue μ ∘ w)
    (fun z hz ↦ (hloc z hz).1.continuousWithinAt) hfin (fun z hz ↦ (hloc z hz).2)

end HeunSpectralTrees.Selection
