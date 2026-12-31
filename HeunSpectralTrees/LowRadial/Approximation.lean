module
public import HeunSpectralTrees.LowRadial.Tube
public import HeunSpectralTrees.LowRadial.Separation
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Holomorphicity along strips in the boundary faces -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Set Filter Topology

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}
variable {R : (Fin (k+1) → ℂ) → ℂ}

theorem moveIn_slide (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (ε : ℝ) :
    Differentiable ℂ (fun z => moveIn ε (slide Q i j z)) := by
  have h : Differentiable ℂ (slide Q i j) := by
    apply differentiable_pi.mpr
    intro r
    by_cases hr : i < r ∧ r ≤ j
    · simp only [slide,ite_eq_left hr]; fun_prop
    · simp only [slide,ite_eq_right hr]; exact differentiable_const _
  unfold moveIn
  fun_prop

theorem local_limit (hk : 3 ≤ k) (hc : ContinuousOn R {P | Good P})
    (hQ : Good Q) (h : i < j) :
    TendstoLocallyUniformlyOn (fun ε z => R (moveIn ε (slide Q i j z))) (R ∘ slide Q i j)
      (𝓝[>] (0:ℝ)) (strip (lower Q i j) (upper Q i j)) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  let S := strip (lower Q i j) (upper Q i j)
  let T := 𝓝[>] (0:ℝ) ×ˢ 𝓝[S] z
  have h₁ : Tendsto Prod.fst T (𝓝[>] (0:ℝ)) := tendsto_fst
  have h₂ : Tendsto Prod.snd T (𝓝[S] z) := tendsto_snd
  have hs : Tendsto (fun p : ℝ × ℂ => slide Q i j p.2) T (𝓝 (slide Q i j z)) :=
    ((slide_cont Q i j).continuousWithinAt.tendsto).comp h₂
  have he : Tendsto (fun p : ℝ × ℂ => moveIn p.1 (slide Q i j p.2)) T (𝓝 (slide Q i j z)) := by
    have h₃ := (h₁.mono_right nhdsWithin_le_nhds).ofReal
    simpa only [moveIn,Complex.ofReal_zero,sub_zero,one_smul,zero_smul,add_zero] using
      ((h₃.const_sub 1).smul hs).add (h₃.smul (tendsto_const_nhds (x := regular k)))
  have hm : ∀ᶠ p : ℝ × ℂ in T, Good (slide Q i j p.2) := by
    filter_upwards [h₂.eventually self_mem_nhdsWithin] with p hp using good_inside hQ h hp
  have hm' : ∀ᶠ p : ℝ × ℂ in T, Good (moveIn p.1 (slide Q i j p.2)) := by
    filter_upwards [hm,h₁.eventually self_mem_nhdsWithin,
      (h₁.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)] with p hp ha hb
    exact tube_good (in_tube hk ⟨ha,hb⟩ hp)
  have hr := hc _ (good_inside hQ h hz)
  exact ((hr.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hs,hm⟩)).prodMk_nhds
    (hr.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨he,hm'⟩))).mono_right (nhds_le_uniformity _)

theorem analytic_slide (hk : 3 ≤ k) (hc : ContinuousOn R {P | Good P})
    (hd : DifferentiableOn ℂ R (tube k)) (hQ : Good Q) (h : i < j) :
    AnalyticOnNhd ℂ (R ∘ slide Q i j) (strip (lower Q i j) (upper Q i j)) := by
  apply DifferentiableOn.analyticOnNhd _ (strip_open _ _)
  refine (local_limit hk hc hQ h).differentiableOn ?_ (strip_open _ _)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with ε ha hb
  exact hd.comp (moveIn_slide Q i j ε).differentiableOn
    (fun _ hz => in_tube hk ⟨ha,hb⟩ (good_inside hQ h hz))

end HeunSpectralTrees.LowRadial
