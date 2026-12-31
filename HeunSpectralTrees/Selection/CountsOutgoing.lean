module

public import HeunSpectralTrees.Selection.CountsInverse

/-!
# One half-line in the common end coordinate
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

variable {p : Marked k} {P G : Marked k × ℂ → ℂ} {A : Marked k → ℝ → ℂ}
    {s r ρ : ℝ}

variable {c : Marked k → ℂ}

theorem MotionEnd.near (he : MotionEnd p P G r ρ) : ∀ᶠ q in 𝓝 p, MotionEnd q P G r ρ := by
  have ht := (continuous_id.prodMk (continuous_const (y:=(0:ℂ)))).tendsto p
  filter_upwards [ht.eventually he.2.2.1.eventually_analyticAt,
    ht.eventually he.2.2.2.1.eventually_analyticAt,he.2.2.2.2.eventually_nhds]
    with q hp hg hx
  exact ⟨he.1,he.2.1,hp,hg,hx⟩

theorem MotionEnd.outgoing_fixed (he : MotionEnd p P G r ρ) (hn : c p ≠ 0) :
    Tendsto (fun u ↦ outgoing G c p u / (Real.exp u:ℂ)) atTop (𝓝 (c p)⁻¹) := by
  have hl := he.outgoing_limit (c:=fun _ ↦ c p) continuousAt_const hn
  exact hl.comp (tendsto_const_nhds.prodMk (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop))

theorem MotionEnd.outgoing_control (he : MotionEnd p P G r ρ) (hc : ContinuousAt c p)
    (hn : c p ≠ 0) {a : ℝ} (hle : a ≤ ρ) (hb : c p / (Real.exp s:ℂ) ∈ ball (0:ℂ) a)
    (hg : ∀ u ∈ ball (0:ℂ) a, ContinuousAt G (p,u)) :
    (∀ t ≥ s, ContinuousAt (Function.uncurry (outgoing G c)) (p,t)) ∧
    ∀ᶠ q in 𝓝 p, ContinuousOn (outgoing G c q) (Ici s) ∧ InjOn (outgoing G c q) (Ici s) := by
  have hb' {q : Marked k} {t : ℝ} (ht : s ≤ t)
      (hb'' : c q / (Real.exp s:ℂ) ∈ ball (0:ℂ) a) :
      c q / (Real.exp t:ℂ) ∈ ball (0:ℂ) a := by
    simp only [mem_ball,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hb'' ⊢
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (norm_nonneg _) (Real.exp_pos _)
      (Real.exp_le_exp.mpr ht)) hb''
  have hn' {q : Marked k} {t : ℝ} (hn' : c q ≠ 0) : c q / (Real.exp t:ℂ) ≠ 0 :=
    div_ne_zero hn' (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  constructor
  · intro t ht
    have hb₁ := hb' ht hb
    have hi := he.2.2.2.2.self_of_nhds.inverse_ne_zero (ball_subset_ball hle hb₁) (hn' hn)
    have hm : ContinuousAt (fun u : Marked k × ℝ ↦ c u.1 / (Real.exp u.2:ℂ)) (p,t) :=
      (hc.comp continuous_fst.continuousAt).div
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)).continuousAt
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne')
    exact ((hg _ hb₁).tendsto.comp ((continuous_fst.tendsto (p,t)).prodMk_nhds hm.tendsto)).inv₀ hi
  filter_upwards [hc.eventually_ne hn,he.2.2.2.2,
    (hc.div_const (Real.exp s:ℂ)).eventually (isOpen_ball.mem_nhds hb)] with q hn₁ hp hb₁
  constructor
  · intro t ht
    have hi := hp.inverse_ne_zero (ball_subset_ball hle (hb' ht hb₁)) (hn' hn₁)
    have hu := (hp.2.2.2 _ (ball_subset_ball hle (hb' ht hb₁))).1.continuousAt
    have hv : ContinuousAt (fun t ↦ c q / (Real.exp t:ℂ)) t :=
      continuousAt_const.div
        (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    have hco : ContinuousAt (outgoing G c q) t := (hu.tendsto.comp hv.tendsto).inv₀ hi
    exact hco.continuousWithinAt
  intro t ht u hu htu
  have hi := inv_injective htu
  have ht' := (hp.2.2.2 _ (ball_subset_ball hle (hb' ht hb₁))).2.1
  have hu' := (hp.2.2.2 _ (ball_subset_ball hle (hb' hu hb₁))).2.1
  dsimp only at ht' hu'
  rw [hi,hu'] at ht'
  rw [div_eq_mul_inv,div_eq_mul_inv] at ht'
  exact Real.exp_injective (Complex.ofReal_injective (inv_injective ((mul_right_inj' hn₁).mp ht'.symm)))

end HeunSpectralTrees.Selection
