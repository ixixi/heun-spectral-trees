module

public import HeunSpectralTrees.Finite.HighEndWidth
public import HeunSpectralTrees.Finite.HighCoordinates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! # Uniform convergence to the affine angles at the two ends -/

namespace HeunSpectralTrees.Finite.High

open Real Velocity Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {L : Filter ℝ}

def limitingAngle (e : Equiv.Perm (Fin (k+1))) (d : Fin (k+1) → ℝ)
    (i : Fin (k+1)) (φ : ℝ) :=
  cut (fun j => 2*π*d (e j)) i+(k:ℝ)*d (e i)*φ

theorem apex_width (x : Sectors k) (i : Fin (k+1)) :
    Tendsto (Phase.width x i) atBot (𝓝 (1/((k:ℝ)+1))) := by
  have h := (x.sBot.pow k).mul_const x.K
  rw [zero_pow x.hk0.ne',zero_mul] at h
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun t => by rw [Real.dist_eq]; exact x.width_error i t) h)

theorem cylinder_width (x : Sectors k) (i : Fin (k+1)) :
    Tendsto (Phase.width x i) atTop (𝓝 (x.r i / x.radiusSum)) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun t => by rw [Real.dist_eq]; exact x.width_fade i t) x.fade_top)

theorem phase_lip (a b : ℝ) :
    dist (phaseFactor (-1) a) (phaseFactor (-1) b) ≤ |a-b| := by
  have h : phaseFactor (-1) a-phaseFactor (-1) b =
      phaseFactor (-1) b * (Complex.exp (Complex.I*↑(b-a))-1) := by
    rw [mul_sub,mul_one,phaseFactor,phaseFactor,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [dist_eq_norm,h,norm_mul,phaseFactor_norm,one_mul,abs_sub_comm,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem angle_limit {d : Fin (k+1) → ℝ}
    (hw : ∀ i, Tendsto (Phase.width x i) L (𝓝 (d i)))
    (e : Equiv.Perm (Fin (k+1))) (c : ℂ) :
    ∀ ε > 0, ∀ᶠ t in L, ∀ i φ, φ ∈ Icc (0:ℝ) (2*π/k) →
      dist (c*phaseFactor (-1) (theta x e i φ t))
        (c*phaseFactor (-1) (limitingAngle e d i φ)) < ε := by
  intro ε hε
  refine eventually_all.mpr fun i => ?_
  let ls := fun j => 2*π*d (e j)
  have he (j : Fin (k+1)) : Tendsto (fun t => lengths x e t j) L (𝓝 (ls j)) :=
    (hw (e j)).const_mul _
  have hc : Tendsto (fun t => cut (lengths x e t) i) L (𝓝 (cut ls i)) :=
    tendsto_finsetSum _ fun j _ => he j
  have hb := ((hc.sub_const (cut ls i)).abs.add ((he i).sub_const (ls i)).abs).const_mul ‖c‖
  simp only [sub_self,abs_zero,add_zero,mul_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with t ht φ hφ
  let z := (k:ℝ)*φ/(2*π)
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (Nat.cast_nonneg k) hφ.1) turn_pos.le
  have hz' : z ≤ 1 := by
    unfold z
    rw [div_le_iff₀ turn_pos,one_mul,mul_comm]
    exact (le_div_iff₀ x.hkR).mp hφ.2
  have hid : theta x e i φ t - limitingAngle e d i φ =
      (cut (lengths x e t) i - cut ls i)+(lengths x e t i-ls i)*z := by
    unfold theta position limitingAngle z ls
    field_simp
    ring
  rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((phase_lip _ _).trans ?_) (norm_nonneg c)) ht
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hz]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hz')

end
end HeunSpectralTrees.Finite.High
