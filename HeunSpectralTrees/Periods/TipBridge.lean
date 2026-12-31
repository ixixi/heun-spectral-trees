module

public import HeunSpectralTrees.Periods.TipPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A regular connecting arc in the initial cone chart -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w y v z : ℂ} {F G H C D : ℂ → ℂ} {R x : ℝ}

def initialZ (k : ℕ) (t a b : ℂ) (x : ℝ) := t + bridge a b x ^ k
def initialY (k : ℕ) (t a b : ℂ) (F : ℂ → ℂ) (x : ℝ) :=
  bridge a b x * F (initialZ k t a b x)

theorem TipCut.start (h : TipCut k t w y C R F G) :
    G t ^ k = w-t ∧ G t * F w = y := by
  exact ⟨h.power.self_of_nhds,by simpa using h.sheet.self_of_nhds⟩

theorem TipCut.init_ne (h : TipCut k t w y C R F G) (hk : 0 < k) : G t ≠ 0 := by
  intro he
  have h₁ := h.start.1
  rw [he,zero_pow hk.ne'] at h₁
  exact h.ordinary (sub_eq_zero.mp h₁.symm)

theorem TipCut.shift (h : TipCut k t w y C R F G)
    (hf : TipPatch k Q t R F) (hk : 0 < k) :
    ∀ᶠ s in 𝓝 t, G s = G t * (1-(s-t)*(w-t)⁻¹)^((k:ℂ)⁻¹) := by
  filter_upwards [h.sheet] with s hs
  apply mul_right_cancel₀ (hf.ne hk (ball_subset_closedBall h.inside))
  rw [mul_right_comm (G t),h.start.2,hs]

theorem initialZ_smooth (k : ℕ) (t a b : ℂ) :
    ContDiff ℝ 1 (initialZ k t a b) :=
  contDiff_const.add ((bridge_smooth a b).pow k)

theorem initialZ_bound (hk : 0 < k)
    (ha : TipCut k t w y C R F G) (hb : TipCut k t v z D R F H)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ‖initialZ k t (G t) (H t) x-t‖ ≤ max ‖w-t‖ ‖v-t‖ := by
  rw [initialZ,add_sub_cancel_left,norm_pow,← ha.start.1,← hb.start.1,norm_pow,norm_pow]
  have h := bridge_norm_le (ha.init_ne hk) (hb.init_ne hk) hx
  rcases le_total ‖G t‖ ‖H t‖ with hv|hv
  · rw [max_eq_right hv] at h
    exact le_max_of_le_right (pow_le_pow_left₀ (norm_nonneg _) h _)
  · rw [max_eq_left hv] at h
    exact le_max_of_le_left (pow_le_pow_left₀ (norm_nonneg _) h _)

theorem ordinary_initial (hk : 0 < k)
    (hf : TipPatch k Q t R F) (ha : TipCut k t w y C R F G)
    (hb : TipCut k t v z D R F H) :
    OrdinaryArc k Q t (initialZ k t (G t) (H t)) (initialY k t (G t) (H t) F) := by
  have hz := initialZ_smooth k t (G t) (H t)
  have h x (hx : x ∈ Icc (0:ℝ) 1) : initialZ k t (G t) (H t) x ∈ closedBall t R := by
    rw [mem_closedBall,dist_eq_norm]
    exact (initialZ_bound hk ha hb hx).trans (max_le
      (by simpa [mem_closedBall,dist_eq_norm] using ball_subset_closedBall ha.inside)
      (by simpa [mem_closedBall,dist_eq_norm] using ball_subset_closedBall hb.inside))
  refine ⟨?_,fun x _ => hz.differentiable one_ne_zero x,
    (hz.continuous_deriv le_rfl).continuousOn,?_⟩
  · intro x hx
    constructor
    · rw [initialZ,add_sub_cancel_left]
      exact pow_ne_zero _ (bridge_ne _ _ _)
    rw [initialY,mul_pow,mul_comm (_ ^ k),← mul_assoc,(hf.factor _ (h x hx)).2,one_mul,
      initialZ,add_sub_cancel_left]
  intro x hx
  exact (bridge_smooth _ _).continuous.continuousAt.mul
    ((hf.factor _ (h x hx)).1.continuousAt.comp hz.continuous.continuousAt)

end HeunSpectralTrees.Periods
