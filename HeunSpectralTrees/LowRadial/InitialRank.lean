module

public import HeunSpectralTrees.LowRadial.ArmTaylor
public import HeunSpectralTrees.LowRadial.Vandermonde
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! # Full moment rank at equal lengths -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {A : Fin (k+1) → Arm}

def RadialStart (X : Fin (k+1) → ℂ) (A : Fin (k+1) → Arm) :=
  ∃ (r : ℝ → ℝ) (c : Fin (k+1) → ℂ), ContinuousOn r (Icc 0 1) ∧
    (∀ s ∈ Ioo (0:ℝ) 1, 0 < r s) ∧ (∀ j, c j ≠ 0) ∧
    ∀ j, ∀ s ∈ Ioo (0:ℝ) 1, (A j).curve s = X j * r s ∧ (A j).weight s = c j

theorem radius_moment_pos {r : ℝ → ℝ} (hc : ContinuousOn r (Icc 0 1))
    (hp : ∀ s ∈ Ioo (0:ℝ) 1, 0 < r s) (n : ℕ) :
    0 < ∫ s in Ioo (0:ℝ) 1, r s ^ n := by
  have hi : IntegrableOn (fun s => r s ^ n) (Ioo 0 1) :=
    ((hc.pow n).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have ha : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 1), 0 < r s ^ n :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => pow_pos (hp s hs) n
  rw [integral_pos_iff_support_of_nonneg_ae (ha.mono fun _ h => h.le) hi]
  have he : Function.support (fun s => r s ^ n) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] univ := by
    filter_upwards [ha] with s hs
    simp [Function.mem_support,hs.ne']
  rw [measure_congr he,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr zero_lt_one)

theorem radial_moments (h : RadialStart X A) :
    ∃ c : Fin (k+1) → ℂ, (∀ j, c j ≠ 0) ∧ ∀ n : ℕ, ∃ b : ℂ, b ≠ 0 ∧
      ∀ j, (A j).moment n = b * (c j * X j ^ n) := by
  obtain ⟨r,c,hc,hp,hn,he⟩ := h
  refine ⟨c,hn,fun n => ⟨↑(∫ s in Ioo (0:ℝ) 1, r s ^ n),
    ofReal_ne_zero.mpr (radius_moment_pos hc hp n).ne',fun j => ?_⟩⟩
  rw [← integral_complex_ofReal,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  simp only [(he j s hs).1,(he j s hs).2,mul_pow,ofReal_pow]
  ring

theorem expand_linear (L : (Fin (k+1) → ℂ) →L[ℂ] ℂ) (Y : Fin (k+1) → ℂ) :
    L Y = ∑ j, Y j * L (Pi.single j 1) := by
  have h : Y = ∑ j, Y j • Pi.single j (1:ℂ) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [h]
  simp [map_sum]

theorem initial_rank (hi : Function.Injective X) (h : RadialStart X A)
    (L : (Fin (k+1) → ℂ) →L[ℂ] ℂ) (hL : Vanishes A L) : L = 0 := by
  obtain ⟨c,hn,hc⟩ := radial_moments h
  have hv : (fun j => c j * L (Pi.single j 1)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
    intro i
    obtain ⟨b,hb,he⟩ := hc i.val
    have h := hL i.val
    rw [expand_linear] at h
    apply (mul_right_inj' hb).mp
    rw [mul_zero]
    rw [Finset.mul_sum,← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [he]
    ring
  have he (j) : L (Pi.single j 1) = 0 := (mul_eq_zero.mp (congrFun hv j)).resolve_left (hn j)
  ext Y
  simp [expand_linear L Y,he]

end
end HeunSpectralTrees.LowRadial
