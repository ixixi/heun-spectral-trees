module

public import HeunSpectralTrees.Main.RayAngular
public import HeunSpectralTrees.Geometry.RaySum
public import HeunSpectralTrees.Main.RayFar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform estimates on angular frames at a puncture -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Set Filter Topology Metric Complex Bornology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {D : ℂ → ℂ} {l : Filter ℝ}

def turnFilter (l : Filter ℝ) := l ×ˢ (⊤ : Filter ℝ)

theorem all_angles {P : ℝ × ℝ → Prop} (h : ∀ᶠ p in turnFilter l, P p) :
    ∀ᶠ r in l, ∀ θ, P (r,θ) := by
  obtain ⟨u,hu,v,hv,he⟩ := eventually_prod_iff.mp h
  exact hu.mono fun _ hr θ => he hr (eventually_top.mp hv θ)

theorem angle_path (l : Filter ℝ) (A : ℝ → ℝ) :
    Tendsto (fun r => (r,A r)) l (turnFilter l) := tendsto_id.prodMk tendsto_top

theorem uniform_tip (t : ℂ) :
    Tendsto (fun p : ℝ × ℝ => turnPoint t p.1 p.2) (turnFilter (𝓝[>] 0)) (𝓝[≠] t) := by
  have hr : Tendsto (@Prod.fst ℝ ℝ) (turnFilter (𝓝[>] 0)) (𝓝[>] 0) := tendsto_fst
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact (hr.mono_right nhdsWithin_le_nhds).congr'
      ((hr.eventually self_mem_nhdsWithin).mono fun _ hp => (turn_radius _ _ hp).symm)
  filter_upwards [hr.eventually self_mem_nhdsWithin] with p hp
  exact sub_ne_zero.mp (norm_pos_iff.mp ((turn_radius t p.2 hp).trans_gt hp))

theorem uniform_end (t : ℂ) :
    Tendsto (fun p : ℝ × ℝ => turnPoint t p.1 p.2) (turnFilter atTop) (cobounded ℂ) := by
  have hr : Tendsto (@Prod.fst ℝ ℝ) (turnFilter atTop) atTop := tendsto_fst
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hr.eventually (eventually_ge_atTop (b+‖t‖)),
    hr.eventually (eventually_gt_atTop 0)] with p hp hp'
  have hh := norm_sub_le (turnPoint t p.1 p.2) t
  rw [turn_radius _ _ hp'] at hh
  exact le_of_add_le_add_right (hp.trans hh)

def angularFrame (t : ℂ) (A : ℂ → ℂ) (ρ : ℝ → ℝ) (α r θ : ℝ) : ℂ :=
  A (turnPoint t r θ) * (ρ r:ℂ) * phase (α*θ)

structure EndFrame (l : Filter ℝ) (k : ℕ) (Q : ℂ[X]) (t : ℂ) (D : ℂ → ℂ)
    (α : ℝ) (V : ℝ → ℝ → ℂ) (b : ℂ) : Prop where
  nonzero : b ≠ 0
  regular : ∀ᶠ r in l, 0 < r ∧ Differentiable ℝ (V r) ∧
    ∀ θ, Q.eval (turnPoint t r θ) ≠ 0 ∧ V r θ ^ k * (turnPoint t r θ - t) = Q.eval (turnPoint t r θ)
  decay : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in l, ∀ θ, ‖V r θ‖ * ‖D (turnPoint t r θ)‖ * r ≤ ε
  direction : ∀ {f : ℝ → ℝ} {a : ℝ}, Tendsto f l (𝓝 a) →
    Tendsto (fun r => unitDirection (V r (f r))) l (𝓝 (b * phase (α*a)))

theorem endFrame_of_gauge {A : ℂ → ℂ} {ρ : ℝ → ℝ} {α : ℝ} {b : ℂ}
    (hb : b ≠ 0)
    (h₁ : Tendsto (fun p : ℝ × ℝ => A (turnPoint t p.1 p.2)) (turnFilter l) (𝓝 b))
    (h₂ : ∀ᶠ r in l, 0 < r ∧ 0 < ρ r ∧ ∀ θ, DifferentiableAt ℂ A (turnPoint t r θ) ∧
      Q.eval (turnPoint t r θ) ≠ 0 ∧
      angularFrame t A ρ α r θ ^ k * (turnPoint t r θ-t) = Q.eval (turnPoint t r θ))
    (h₃ : Tendsto (fun p : ℝ × ℝ => ρ p.1 * ‖D (turnPoint t p.1 p.2)‖ * p.1)
      (turnFilter l) (𝓝 0)) :
    EndFrame l k Q t D α (angularFrame t A ρ α) (unitDirection b) := by
  refine ⟨div_ne_zero hb (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)),?_,?_,?_⟩
  · filter_upwards [h₂] with r hr
    refine ⟨hr.1,fun θ => ?_,fun θ => (hr.2.2 θ).2⟩
    have ha := ((hr.2.2 θ).1.hasDerivAt.comp θ (turn_deriv t r θ)).differentiableAt
    have ht := (angle_deriv (α*θ)).differentiableAt.comp θ
      ((differentiableAt_id (𝕜 := ℝ)).const_mul α)
    exact (ha.mul_const _).mul ht
  · intro ε hε
    have h := h₁.norm.mul h₃
    rw [mul_zero] at h
    filter_upwards [h₂,all_angles (h.eventually (ge_mem_nhds hε))] with r hr hh
    intro θ
    rw [angularFrame,norm_mul,phase_one,mul_one,norm_mul,norm_real,Real.norm_eq_abs,
      abs_of_pos hr.2.1,mul_assoc ‖A _‖,mul_assoc ‖A _‖]
    exact hh θ
  intro f a hf
  have ht := h₁.comp (angle_path l f)
  have hu := ht.div (continuous_ofReal.continuousAt.tendsto.comp ht.norm)
    (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb))
  refine (hu.mul (continuous_phase.continuousAt.tendsto.comp (hf.const_mul α))).congr' ?_
  filter_upwards [h₂] with r hr
  have hc : unitDirection (ρ r:ℂ) = 1 := by
    rw [unitDirection,norm_real,Real.norm_eq_abs,abs_of_pos hr.2.1,
      div_self (ofReal_ne_zero.mpr hr.2.1.ne')]
  have hp : unitDirection (phase (α*f r)) = phase (α*f r) := by
    rw [unitDirection,phase_one,ofReal_one,div_one]
  dsimp only [Function.comp_apply,Pi.div_apply]
  rw [angularFrame,unitDirection_mul,unitDirection_mul,hc,mul_one,hp]
  rfl

end HeunSpectralTrees.Energy
