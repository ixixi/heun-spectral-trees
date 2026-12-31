module

public import HeunSpectralTrees.Periods.EndLimit
public import HeunSpectralTrees.Periods.Tip

/-! # Matching the transported sheets at the two ordinary joints -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {w t : ℂ} {Q : ℂ[X]} {z y : ℝ → ℂ} {x : ℝ}

theorem match_lift (hk : 2 ≤ k) (hn : z x - t ≠ 0)
    (hc : Q.eval (z x) * y x ^ k = z x - t)
    {g : ℂ → ℂ} (hg : ContinuousAt g t) (he : g t = y x)
    (hp : ∀ᶠ u in 𝓝 t, Q.eval (z x)*g u ^ k = z x-u) :
    ∀ᶠ u in 𝓝 t, g u = shiftedLift k t u z y x := by
  have hv := hc.trans_ne hn
  have hq := left_ne_zero_of_mul hv
  have hy : y x ≠ 0 := by
    intro h
    exact (right_ne_zero_of_mul hv) (by rw [h,zero_pow (by omega : k ≠ 0)])
  have hs : ContinuousAt (fun u => shiftedLift k t u z y x) t := by
    unfold shiftedLift shiftFactor
    exact continuousAt_const.mul ((continuousAt_const.sub
      ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)).cpow continuousAt_const
      (by simp [Complex.one_mem_slitPlane]))
  have hm : shiftedLift k t t z y x = y x := by simp [shiftedLift,shiftFactor]
  have hi := (hasStrictDerivAt_pow k (y x)).eventually_left_inverse
    (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hy))
  have hg' : Tendsto g (𝓝 t) (𝓝 (y x)) := he ▸ hg.tendsto
  have hs' : Tendsto (fun u => shiftedLift k t u z y x) (𝓝 t) (𝓝 (y x)) := hm ▸ hs.tendsto
  filter_upwards [hp,hg'.eventually hi,hs'.eventually hi] with u hu h₁ h₂
  have hu' := mul_left_cancel₀ hq (hu.trans (shifted_cover u hk hn hc).symm)
  rw [hu'] at h₁
  exact h₁.symm.trans h₂

theorem end_match (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hw : w ≠ 0)
    (hr : endRegion k Q t w) (hz : z 1 = w⁻¹) (hy : y 1 = endY k Q w t 1)
    (hn : z 1 - t ≠ 0) (hc : Q.eval (z 1) * y 1 ^ k = z 1 - t) :
    ∀ᶠ u in 𝓝 t, endY k Q w u 1 = shiftedLift k t u z y 1 := by
  refine match_lift hk hn hc ?_ hy.symm (Eventually.of_forall fun u => ?_)
  · have he := (hr 1 ⟨zero_le_one,le_rfl⟩).2 t (mem_closedBall_self zero_le_one)
    have hq := (hr 1 ⟨zero_le_one,le_rfl⟩).1.nonzero (by omega : 0 < k)
    unfold endY endFactor
    exact continuousAt_const.mul (((continuousAt_const.sub
      (continuousAt_id.mul continuousAt_const)).cpow continuousAt_const he).div continuousAt_const hq)
  · rw [hz]
    simpa only [endZ,Complex.ofReal_one,one_mul] using
      end_cover (by omega : 0 < k) hd hw zero_lt_one (hr 1 ⟨zero_le_one,le_rfl⟩).1 u

theorem tip_match (hk : 2 ≤ k) (hn : z 0 - t ≠ 0)
    (hc : Q.eval (z 0) * y 0 ^ k = z 0 - t)
    {G F : ℂ → ℂ} (hg : ContinuousAt (fun u => tipY k (z 0) G F u 1) t)
    (he : tipY k (z 0) G F t 1 = y 0)
    (hp : ∀ᶠ s in 𝓝 t, ∀ x ∈ Icc (0:ℝ) 1,
        Q.eval (tipZ k (z 0) s x)*tipY k (z 0) G F s x ^ k = tipZ k (z 0) s x-s) :
    ∀ᶠ u in 𝓝 t, tipY k (z 0) G F u 1 = shiftedLift k t u z y 0 := by
  refine match_lift hk hn hc hg he ?_
  filter_upwards [hp] with s hs
  simpa [tipZ] using hs 1 ⟨zero_le_one,le_rfl⟩

end HeunSpectralTrees.Periods
