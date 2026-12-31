module

public import HeunSpectralTrees.Periods.PiecePF

/-! # A compact ordinary arc with two finite ends -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {z y : ℝ → ℂ}

theorem compact_pf (hk : 2 ≤ k) (hQ : Q.natDegree ≤ k+1)
    (hz : ContinuousOn z (Icc 0 1)) (hy : ContinuousOn y (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ z x)
    (hdz : ContinuousOn (deriv z) (Icc 0 1))
    (hn : ∀ x ∈ Icc (0 : ℝ) 1, z x - t ≠ 0)
    (hc : ∀ x ∈ Icc (0 : ℝ) 1, Q.eval (z x) * y x ^ k = z x - t) :
    ∀ᶠ s in 𝓝 t, -alpha k * pfOperator k Q (etaGerm k t z y) s =
      pathBracket k Q s z (shiftedLift k t s z y) 1 -
      pathBracket k Q s z (shiftedLift k t s z y) 0 := by
  have hu : ContinuousOn (invGap t z) (Icc 0 1) :=
    (hz.sub continuousOn_const).inv₀ hn
  obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hR : 0 < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖invGap t z x‖ ≤ max 1 r :=
    (hr x hx).trans (le_max_right _ _)
  have hi : Integrable (pathDensity t z y) pathMeasure :=
    (((hy.div (hz.sub continuousOn_const) hn).mul hdz).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  filter_upwards [ball_mem_nhds t (by positivity : 0 < 1/(2*max 1 r))] with s hs
  have hshift (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : shiftFactor t s z x ∈ Complex.slitPlane :=
    transport_slit hR (ball_subset_closedBall hs) (hb x hx)
  have hn' (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : z x-s ≠ 0 := by
    rw [shift_gap s (hn x hx)]
    exact mul_ne_zero (hn x hx) (Complex.slitPlane_ne_zero (hshift x hx))
  have hy' : ContinuousOn (shiftedLift k t s z y) (Icc 0 1) := hy.mul
    ((continuousOn_const.sub (continuousOn_const.mul hu)).cpow continuousOn_const hshift)
  have hg : ContinuousOn (pathBracket k Q s z (shiftedLift k t s z y)) (Icc 0 1) :=
    ((Q.continuous.comp_continuousOn hz).mul hy').div
      ((hz.sub continuousOn_const).pow k) fun x hx => pow_ne_zero _ (hn' x hx)
  refine piece_pf hk hQ hd (hy.mono Ioo_subset_Icc_self)
    (fun x hx => hn x (Ioo_subset_Icc_self hx)) (fun x hx => hc x (Ioo_subset_Icc_self hx))
    hR (fun x hx => hb x (Ioo_subset_Icc_self hx)) hi hs ?_ ?_
  · exact (hg 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  · exact (hg 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))

end HeunSpectralTrees.Periods
