module

public import HeunSpectralTrees.Periods.TipCharts
public import HeunSpectralTrees.Periods.StartEta
public import HeunSpectralTrees.Periods.Rotation
import Mathlib.Tactic.FieldSimp

/-! # Countably many local primitives on the moving regular cover -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t z y : ℂ}

def regularTriples (k : ℕ) (Q : ℂ[X]) : Set (ℂ × ℂ × ℂ) :=
  {a | a.2.1 - a.1 ≠ 0 ∧ Q.eval a.2.1 * a.2.2 ^ k = a.2.1 - a.1}

theorem triple_graph (hk : 0 < k) (h : (t,z,y) ∈ regularTriples k Q) :
    ∃ (Y : ℂ × ℂ → ℂ) (r : ℝ), 0 < r ∧ ContinuousAt Y (t,z) ∧ Y (t,z) = y ∧
      (∀ s ∈ ball t r, ∀ u ∈ ball z r, (s,u,Y (s,u)) ∈ regularTriples k Q ∧
        AnalyticAt ℂ (fun w => Y (s,w)) u) ∧
      ∀ᶠ a in 𝓝 (t,z,y), a ∈ regularTriples k Q → Y (a.1,a.2.1) = a.2.2 := by
  change z-t ≠ 0 ∧ Q.eval z * y^k = z-t at h
  have hn := h.2.trans_ne h.1
  have hQ := left_ne_zero_of_mul hn
  have hy : y ≠ 0 := fun e => (right_ne_zero_of_mul hn) (by rw [e,zero_pow hk.ne'])
  let p := fun v : ℂ => v^k
  have hp : AnalyticAt ℂ p y := analyticAt_id.pow k
  have hd : deriv p y ≠ 0 := by
    rw [show deriv p y = (k:ℂ)*y^(k-1) from (hasDerivAt_pow k y).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (pow_ne_zero _ hy)
  let g := hp.hasStrictDerivAt.localInverse _ _ _ hd
  have hg : AnalyticAt ℂ g (p y) := hp.analyticAt_localInverse hd
  have hr : ∀ᶠ u in 𝓝 (p y), (g u) ^ k = u := hp.hasStrictDerivAt.eventually_right_inverse hd
  have hl : ∀ᶠ u in 𝓝 y, g (u ^ k) = u := hp.hasStrictDerivAt.eventually_left_inverse hd
  let f := fun a : ℂ × ℂ => (a.2-a.1)/Q.eval a.2
  have he : f (t,z) = p y := (div_eq_iff hQ).mpr (by rw [mul_comm]; exact h.2.symm)
  have ha : ContinuousAt f (t,z) := (continuous_snd.continuousAt.sub
    continuous_fst.continuousAt).div (Q.continuous.comp continuous_snd).continuousAt hQ
  have hf := ha.tendsto
  rw [he] at hf
  have hgood : ∀ᶠ a in 𝓝 (t,z), a.2-a.1 ≠ 0 ∧ Q.eval a.2 ≠ 0 ∧
      AnalyticAt ℂ g (f a) ∧ g (f a)^k = f a :=
    (((continuous_snd.sub continuous_fst).continuousAt (x := (t,z))).eventually_ne h.1).and
      ((((Q.continuous.comp continuous_snd).continuousAt (x := (t,z))).eventually_ne hQ).and
        (hf.eventually (hg.eventually_analyticAt.and hr)))
  obtain ⟨r,hr',hu⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨g ∘ f,r,hr',hg.continuousAt.comp_of_eq ha he,?_,?_,?_⟩
  · rw [Function.comp_apply,he]
    exact hl.self_of_nhds
  · intro s hs u hu'
    obtain ⟨h₁,h₂,h₃,h₄⟩ := @hu (s,u) (by rw [Prod.dist_eq]; exact max_lt hs hu')
    have hq : AnalyticAt ℂ (fun w => Q.eval w) u := analyticAt_id.aeval_polynomial Q
    refine ⟨⟨h₁,?_⟩,h₃.comp (f := fun w : ℂ => (w-s)/Q.eval w)
      ((analyticAt_id.sub analyticAt_const).div hq h₂)⟩
    simp only [Function.comp_apply,h₄,f]
    exact mul_div_cancel₀ _ h₂
  · have hv : ContinuousAt (fun a : ℂ × ℂ × ℂ => a.2.2) (t,z,y) := by fun_prop
    filter_upwards [hv.eventually hl] with a ha
    intro hb
    have hq := left_ne_zero_of_mul (hb.2.trans_ne hb.1)
    have he : f (a.1,a.2.1) = a.2.2^k := (div_eq_iff hq).mpr (by rw [mul_comm]; exact hb.2.symm)
    rw [Function.comp_apply,he]
    exact ha

def localPeriodPrimitive (k : ℕ) (Q : ℂ[X]) (P : ℂ → ℂ → ℂ)
    (a : ℂ × ℂ × ℂ) : Prop :=
  ∀ᶠ b in 𝓝 a, b ∈ regularTriples k Q → HasDerivAt (P b.1) (b.2.2 / (b.2.1-b.1)) b.2.1

theorem triple_primitive (hk : 0 < k) (h : (t,z,y) ∈ regularTriples k Q) :
    ∃ P : ℂ → ℂ → ℂ, localPeriodPrimitive k Q P (t,z,y) := by
  obtain ⟨Y,r,hr,_,_,hs,he⟩ := triple_graph hk h
  have hd (s : ℂ) (hs' : s ∈ ball t r) : DifferentiableOn ℂ
      (fun u => Y (s,u)/(u-s)) (ball z r) := by
    intro u hu
    have ha := hs s hs' u hu
    exact (ha.2.differentiableAt.div (differentiableAt_id.sub (differentiableAt_const s))
      ha.1.1).differentiableWithinAt
  choose! P _ hP using fun s hs' => (hd s hs').isExactOn_ball.with_val_at z 0
  refine ⟨P,?_⟩
  unfold localPeriodPrimitive
  have ht : ContinuousAt (fun a : ℂ × ℂ × ℂ => a.1) (t,z,y) := by fun_prop
  have hz : ContinuousAt (fun a : ℂ × ℂ × ℂ => a.2.1) (t,z,y) := by fun_prop
  filter_upwards [he,ht.eventually (ball_mem_nhds t hr),hz.eventually (ball_mem_nhds z hr)]
    with b hb ht' hz'
  intro hc
  rw [← hb hc]
  exact hP _ ht' _ hz'

end HeunSpectralTrees.Periods
