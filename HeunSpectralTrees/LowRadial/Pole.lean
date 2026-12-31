module
public import HeunSpectralTrees.LowRadial.Strip
import Mathlib.Tactic.Linarith

/-! # A nonnegative harmonic function diverging at one point of either boundary line -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology InnerProductSpace

variable {a b : ℝ} {p : ℂ}

def outside (a b : ℝ) (p : ℂ) : ℂ := ⟨p.re,b+(b-a)⟩

def pole (a b : ℝ) (p z : ℂ) :=
  Real.log ‖z-outside a b p‖ - Real.log ‖z-p‖

theorem edge_ne (hp : edge a b p) {z : ℂ} (hz : z ∈ strip a b) : z ≠ p := by
  rintro rfl
  rcases hp with h|h
  · exact hz.1.ne h.symm
  · exact hz.2.ne h

theorem outside_bound (p : ℂ) {z : ℂ} (hz : z ∈ strip a b) :
    b-a ≤ ‖z-outside a b p‖ := by
  apply le_trans _ (abs_im_le_norm _)
  apply le_trans _ (neg_le_abs _)
  rw [sub_im]
  change b-a ≤ -(z.im-(b+(b-a)))
  linarith [hz.2]

theorem pole_harmonic (hp : edge a b p) :
    HarmonicOnNhd (pole a b p) (strip a b) := by
  intro z hz
  have hn := (sub_pos.mpr (hz.1.trans hz.2)).trans_le (outside_bound p hz)
  exact HarmonicAt.sub ((show AnalyticAt ℂ (fun y => y-outside a b p) z by fun_prop).harmonicAt_log_norm
    (norm_pos_iff.mp hn)) ((show AnalyticAt ℂ (fun y => y-p) z by fun_prop).harmonicAt_log_norm
      (sub_ne_zero.mpr (edge_ne hp hz)))

theorem pole_nonneg (hp : edge a b p) : ∀ z ∈ strip a b, 0 ≤ pole a b p z := by
  intro z hz
  unfold pole
  apply sub_nonneg.mpr
  apply Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (edge_ne hp hz)))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply,sub_re,sub_re,sub_im,sub_im]
  change _ ≤ (z.re-p.re)*(z.re-p.re)+(z.im-(b+(b-a)))*(z.im-(b+(b-a)))
  have h : |z.im-p.im| ≤ b-a := by
    rcases hp with h|h <;> rw [h] <;> exact abs_le.mpr ⟨by linarith [hz.1,hz.2],by linarith [hz.1,hz.2]⟩
  have he := h.trans (show b-a ≤ |z.im-(b+(b-a))| from
    (show b-a ≤ -(z.im-(b+(b-a))) by linarith [hz.2]).trans (neg_le_abs _))
  linarith only [sq_le_sq.mpr he]

theorem pole_large (hp : edge a b p) (c : ℝ) :
    ∀ᶠ z in 𝓝[strip a b] p, c ≤ pole a b p z := by
  have ht : Tendsto (fun z : ℂ => z-p) (𝓝[strip a b] p) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (((show Tendsto id (𝓝 p) (𝓝 p) from tendsto_id).sub_const p).mono_left
        (nhdsWithin_le_nhds (s := strip a b)))
    · filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.mpr (edge_ne hp hz)
  have hl := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero.comp ht)
  filter_upwards [self_mem_nhdsWithin,hl.eventually (eventually_le_atBot (Real.log (b-a)-c))]
    with z hz hc
  have hg := Real.log_le_log (sub_pos.mpr (hz.1.trans hz.2)) (outside_bound p hz)
  change Real.log ‖z-p‖ ≤ _ at hc
  unfold pole
  linarith only [hg,hc]

end HeunSpectralTrees.LowRadial
