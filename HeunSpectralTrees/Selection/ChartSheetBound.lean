module

public import HeunSpectralTrees.Selection.ChartSheet
public import HeunSpectralTrees.Geometry.Segment

/-!
# Length of an ascending radius on a marked disk
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Complex
open HeunSpectralTrees.Geometry
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

variable {k n : ℕ} {Q : ℂ[X]} {c t p x a : ℂ} {μ : ProbabilityMeasure ℂ}
  (D : MarkedDisk k n Q t c)

theorem inverse_density {w d : ℂ} (hk : 0 < k) (hq : Q.eval w ≠ 0)
    (hf : d ^ k * (w-t) = Q.eval w) :
    density k Q t w * ‖d‖ = 1 := by
  have hd : d ≠ 0 := fun h ↦ hq (by rw [← hf,h,zero_pow hk.ne',zero_mul])
  have he : d⁻¹ ^ k = (w-t) / Q.eval w := by
    rw [inv_pow,eq_div_iff hq,← hf,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hd),one_mul]
  rw [← density_of_kth_power hk he,norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]

theorem MarkedDisk.sheet_bound (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hn : 0 < n) (hp : ‖p‖ = 1) (hx : x^n = p)
    (ha : ‖a‖ = 1) (hpa : (conj a / p).im ≠ 0)
    {r : ℝ} (hr : 0 < r) (hrR : r < D.R^n) :
    distanceTo k Q t c {D.sheet p x ((r:ℂ)*conj a)} ≤ r := by
  have hp₀ := norm_pos_iff.mp (zero_lt_one.trans_eq hp.symm)
  obtain ⟨h₀,hc⟩ := D.sheet_zero hk hn hp₀ hx
  let f := fun s : ℝ ↦ (s:ℂ)*p
  let y := (r:ℂ)*conj a
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hf : Continuous f := by unfold f; fun_prop
    simpa [f] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hl := (continuous_distanceTo hk hd hm t).continuousAt.tendsto.comp
    ((hc.tendsto.comp ht).prodMk_nhds (tendsto_const_nhds (x := D.sheet p x y)))
  rw [h₀] at hl
  have hy : ‖y‖ = r := by
    rw [show y = (r:ℂ)*conj a from rfl,norm_mul,norm_conj,ha,mul_one,norm_real,
      Real.norm_eq_abs,abs_of_pos hr]
  have hu := ((tendsto_const_nhds (x := y)).sub ht).norm
  rw [sub_zero,hy] at hu
  refine le_of_tendsto_of_tendsto hl hu ?_
  filter_upwards [Ioo_mem_nhdsGT (hr.trans hrR)] with s h
  apply flat_inverse_segment
  intro u hu
  have hmem := slitDisk_segment hp ha hpa h.1 h.2 hr hrR hu
  obtain ⟨hq,hf⟩ := D.sheet_equation hn hp₀ hx hmem
  exact ⟨D.sheet_regular hn hp₀ hx u hmem,inverse_density hk hq hf⟩

theorem MarkedDisk.sheet_ascent (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z)
    (hn : 0 < n) (hp : ‖p‖ = 1) (hx : x^n = p)
    (hpa : ∀ a : ℂ, a ^ k = 1 → (conj a / p).im ≠ 0)
    {r : ℝ} (hr : 0 < r) (hrR : r < D.R^n) :
    ∃ a : ℂ, a ^ k = 1 ∧
      distanceTo k Q t c {D.sheet p x ((r:ℂ)*conj a)} = r ∧
      auxiliaryPotential μ (D.sheet p x ((r:ℂ)*conj a)) = auxiliaryPotential μ c + r := by
  obtain ⟨a,ha,h⟩ := D.sheet_calibration hk hd hm hs he hn hp hx hpa hr hrR
  have hl := D.sheet_bound hk hd hm hn hp hx (norm_eq_one_of_pow_eq_one ha hk.ne')
    (hpa a ha) hr hrR
  have h' := auxiliaryPotential_dist hk hd hm hs he c (D.sheet p x ((r:ℂ)*conj a))
  rw [Real.dist_eq,abs_le] at h'
  refine ⟨a,ha,?_,?_⟩ <;> linarith

end HeunSpectralTrees.Selection
