module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

/-! # Uniform estimates from a differential inequality on a bounded convex region -/

namespace HeunSpectralTrees.LowRadial
open Set Metric Filter Topology Complex
open scoped NNReal
noncomputable section

variable {S : Set ℂ} {f : ℂ → ℂ} {C : ℝ}

def controlBound (C : ℝ) := |gronwallBound 1 (4*C) (4*C) 1|

theorem chart_growth (hs : Convex ℝ S) (hball : S ⊆ ball 0 2) (h₀ : (0:ℂ) ∈ closure S)
    (hc : ContinuousOn f (closure S)) (hf : f 0 = 0)
    (hd : ∀ z ∈ S, DifferentiableAt ℂ f z)
    (_hC : 0 ≤ C) (hb : ∀ z ∈ S, ‖deriv f z‖ ≤ C * (1 + ‖f z‖))
    {z : ℂ} (hz : z ∈ S) : ‖f z‖ ≤ controlBound C := by
  have ht : Tendsto f (𝓝[S] 0) (𝓝 0) := by simpa only [hf] using ((hc 0 h₀).mono (subset_closure (s := S))).tendsto
  have : NeBot (𝓝[S] (0:ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp h₀
  obtain ⟨w,hw,hw'⟩ := ((show ∀ᶠ z in 𝓝[S] (0:ℂ), z ∈ S from self_mem_nhdsWithin).and (ht.eventually (ball_mem_nhds _ zero_lt_one))).exists
  let g := fun t : ℝ => w + (t:ℂ)*(z-w)
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : g t ∈ S := by
    simpa [AffineMap.lineMap_apply_module',g,Complex.real_smul,add_comm] using
      hs.mapsTo_lineMap hw hz ht
  have hr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r => f (g r)) (deriv f (g t)*(z-w)) t := by
    have he : HasDerivAt (fun r : ℂ => f (w+r*(z-w))) (deriv f (g t)*(z-w)) (t:ℂ) :=
      by
        have hd' : HasDerivAt f (deriv f (g t)) (w+(t:ℂ)*(z-w)) :=
          (hd _ (hg _ ht)).hasDerivAt
        simpa only [Function.comp_def,one_mul] using hd'.comp (t:ℂ)
          (((hasDerivAt_id' (t:ℂ)).mul_const (z-w)).const_add w)
    exact he.comp_ofReal
  have hm : ‖z-w‖ ≤ 4 := by
    have h₁ := mem_ball_zero_iff.mp (hball hz)
    have h₂ := mem_ball_zero_iff.mp (hball hw)
    linarith [norm_sub_le z w]
  have hb' (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖deriv f (g t)*(z-w)‖ ≤ 4*C * ‖f (g t)‖ + 4*C := by
    rw [norm_mul]
    have h := hb _ (hg _ (Ico_subset_Icc_self ht))
    exact (mul_le_mul h hm (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by ring)
  have hg' : ContinuousOn (fun r => f (g r)) (Icc (0:ℝ) 1) :=
    fun t ht => (hr _ ht).continuousAt.continuousWithinAt
  have hi : ‖f (g 0)‖ ≤ 1 := by simpa [g] using (mem_ball_zero_iff.mp hw').le
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hg'
    (fun t ht => (hr t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    hi hb' 1 (right_mem_Icc.mpr zero_le_one)
  exact (show ‖f z‖ ≤ gronwallBound 1 (4*C) (4*C) 1 by simpa [g] using h).trans (le_abs_self _)

theorem chart_control (hs : Convex ℝ S) (hball : S ⊆ ball 0 2) (h₀ : (0:ℂ) ∈ closure S)
    (hc : ContinuousOn f (closure S)) (hf : f 0 = 0)
    (hd : ∀ z ∈ S, DifferentiableAt ℂ f z)
    (hC : 0 ≤ C) (hb : ∀ z ∈ S, ‖deriv f z‖ ≤ C * (1 + ‖f z‖)) :
    LipschitzOnWith (C*(1+controlBound C)).toNNReal f (closure S) := by
  apply LipschitzOnWith.closure hc
  refine hs.lipschitzOnWith_of_nnnorm_deriv_le hd fun z hz => ?_
  apply NNReal.coe_le_coe.mp
  exact (hb z hz).trans ((mul_le_mul_of_nonneg_left
    (add_le_add_right (chart_growth hs hball h₀ hc hf hd hC hb hz) 1) hC).trans
    (Real.le_coe_toNNReal _))

end
end HeunSpectralTrees.LowRadial
