module

public import HeunSpectralTrees.Finite.HighSchwarzBound

@[expose] public section

/-! # Uniform asymptotes of the differential at the two ends -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ}

def scaled (k : ℕ) (r : ℝ) (v : ℂ) := (r:ℂ)*exp (-(log (1+v)/k))

theorem scaled_zero (k : ℕ) (r : ℝ) : ContinuousAt (scaled k r) 0 := by
  have h : (1:ℂ)+0 ∈ slitPlane := Or.inl (by simp)
  have hc : ContinuousAt (fun z : ℂ => 1+z) 0 := by fun_prop
  exact continuousAt_const.mul (((hc.clog h).div_const _).neg.cexp)

theorem scaled_end (hk : 0 < k) (r : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atBot, ∀ z : ℂ, z.re = x →
    ‖scaled k r (exp (k*z))-r‖ ≤ ε := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (scaled_zero k r) ε hε
  have ht := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot h)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with x hx
  intro z hz
  have hh : dist (exp (k*z)) 0 < δ := by simpa [norm_exp,mul_re,hz] using hx
  simpa [scaled,dist_eq_norm] using (hd hh).le

theorem D_top (hk : 0 < k) (r : ℝ) :
    Low.EndsAtZero (fun z => D k r z-r) 0 (π/k) atTop := by
  intro ε he
  filter_upwards [tendsto_neg_atTop_atBot.eventually (scaled_end hk r ε he),
    eventually_gt_atTop (0:ℝ)] with x hx hx'
  intro y hy
  have hz : (x:ℂ)+y*I ∈ enclosed k := by simpa [enclosed]
  rw [D_right hk hz (by simpa)]
  exact hx (-((x:ℂ)+y*I)) (by simp)

theorem D_scaled (k : ℕ) (r : ℝ) (z : ℂ) :
    D k r z/exp z = scaled k r (exp (k*z)) := by
  rw [D,scaled,core,sub_eq_add_neg,exp_add]
  field_simp [exp_ne_zero]

end
end HeunSpectralTrees.Finite.High.Strip
