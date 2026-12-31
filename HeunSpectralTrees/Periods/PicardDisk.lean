module

public import HeunSpectralTrees.Periods.PicardStep
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Linarith

/-! # Holomorphic solutions with a radius independent of the initial value -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Metric Filter Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c a : ℂ} {r K : ℝ} {f : ℂ → E → E}

theorem picard_disk (ha : a ∈ ball c r) (hK : 1 ≤ K)
    (hsmall : 2*r*K ≤ 1/2)
    (hb : ∀ z ∈ ball c r, ‖f z 0‖ ≤ K)
    (hl : ∀ z ∈ ball c r, ∀ x y, ‖f z x - f z y‖ ≤ K*‖x-y‖)
    (h : ∀ g : ℂ → E, DifferentiableOn ℂ g (ball c r) →
      DifferentiableOn ℂ (fun z => f z (g z)) (ball c r)) (y : E) :
    ∃ g : ℂ → E, g a = y ∧ ∀ z ∈ ball c r, HasDerivAt g (f z (g z)) z := by
  obtain ⟨u,h₀,hi,hu⟩ := picard_approximants a y h
  let D := fun (n : ℕ) (z : ℂ) => u (n+1) z - u n z
  let g := fun z => (∑' n, D n z) + y
  have hs : Summable (fun n : ℕ => (1+‖y‖)*(1/2:ℝ)^(n+1)) :=
    (summable_nat_add_iff 1).mpr
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)
  have hc := tendstoUniformlyOn_tsum_nat (f := D) hs (picard_bounds ha hK hsmall hb hl h₀ hi hu)
  have hl₀ : TendstoUniformlyOn u g atTop (ball c r) := by
    rw [Metric.tendstoUniformlyOn_iff] at hc ⊢
    intro ε hε
    filter_upwards [hc ε hε] with n hn z hz
    have he : ∑ j ∈ Finset.range n, D j z = u n z - y := by
      unfold D
      rw [Finset.sum_range_sub (fun m => u m z),h₀]
    have hh := hn z hz
    rw [he] at hh
    simpa only [g,dist_eq_norm,sub_sub_eq_add_sub] using hh
  have hk : 0 < K := by linarith
  have hf : TendstoUniformlyOn (fun n z => f z (u n z)) (fun z => f z (g z)) atTop (ball c r) := by
    rw [Metric.tendstoUniformlyOn_iff] at hl₀ ⊢
    intro ε hε
    filter_upwards [hl₀ (ε/K) (div_pos hε hk)] with n hn z hz
    have he := hn z hz
    rw [dist_eq_norm,lt_div_iff₀ hk,mul_comm] at he
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hl z hz _ _) he
  refine ⟨g,?_,?_⟩
  · simpa only [hi] using tendsto_nhds_unique (hl₀.tendsto_at ha)
      (show Tendsto (fun n => u n a) atTop (𝓝 y) by simpa only [hi] using
        (tendsto_const_nhds (x := y) (f := (atTop : Filter ℕ))))
  intro z hz
  exact hasDerivAt_of_tendstoUniformlyOn (f := fun n => u (n+1)) isOpen_ball hf
    (Eventually.of_forall hu) (fun w hw => (hl₀.tendsto_at hw).comp (tendsto_add_atTop_nat 1)) hz

end HeunSpectralTrees.Periods
