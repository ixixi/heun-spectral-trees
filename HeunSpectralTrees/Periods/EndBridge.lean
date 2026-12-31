module

public import HeunSpectralTrees.Periods.Bridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Joining two cut points in the punctured chart of the normalized end -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t a b v s : ℂ} {r : ℝ}

def tailZ (a b : ℂ) (x : ℝ) := (bridge a b x)⁻¹
def tailY (k : ℕ) (Q : ℂ[X]) (t a b : ℂ) (x : ℝ) :=
  bridge a b x * endFactor k Q t (bridge a b x)

theorem tailZ_smooth (a b : ℂ) : ContDiff ℝ 1 (tailZ a b) :=
  (bridge_smooth a b).inv (bridge_ne a b)

theorem terminal_data (hk : 0 < k) (hd : Q.natDegree = k+1) (hv : v ≠ 0)
    (hr : endRegion k Q t v) :
    v⁻¹-t ≠ 0 ∧ (∀ s, Q.eval v⁻¹ * (v * endFactor k Q s v)^k = v⁻¹-s) ∧
    AnalyticAt ℂ (endFactor k Q t) v := by
  have h := hr 1 (right_mem_Icc.mpr zero_le_one)
  simp only [ofReal_one,one_mul] at h
  have hn := slitPlane_ne_zero (h.2 t (mem_closedBall_self zero_le_one))
  refine ⟨?_,fun s => ?_,endFactor_analytic hk h.1 (h.2 t (mem_closedBall_self zero_le_one))⟩
  · exact fun h₀ => hn (by rw [← sub_eq_zero.mp h₀,inv_mul_cancel₀ hv,sub_self])
  · simpa [endZ,endY] using end_cover hk hd hv zero_lt_one
      (hr 1 (right_mem_Icc.mpr zero_le_one)).1 s

theorem ordinary_tail (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, endRegion k Q t (bridge a b x)) :
    OrdinaryArc k Q t (tailZ a b) (tailY k Q t a b) := by
  have hz := tailZ_smooth a b
  have h := fun x hx => terminal_data hk hd (bridge_ne a b x) (hr x hx)
  refine ⟨fun x hx => ⟨(h x hx).1,(h x hx).2.1 _⟩,
    fun x _ => hz.differentiable one_ne_zero x,(hz.continuous_deriv le_rfl).continuousOn,?_⟩
  intro x hx
  have hc := (bridge_smooth a b).continuous.continuousAt (x := x)
  exact hc.mul ((h x hx).2.2.continuousAt.comp hc)

theorem tail_selection (hk : 2 ≤ k) (hd : Q.natDegree = k+1)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, endRegion k Q t (bridge a b x)) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ Icc (0:ℝ) 1,
      shiftedLift k t s (tailZ a b) (tailY k Q t a b) x = tailY k Q s a b x := by
  have h := ordinary_tail (by omega) hd hr
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h.continuous.1.sub (continuousOn_const (c := t))).inv₀ (fun x hx => (h.regular x hx).1))
  have hA : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [ball_mem_nhds t (by positivity : 0 < min 1 (1/(2*max 1 M)))]
    with s hs x hx
  let U := ball t (min 1 (1/(2*max 1 M)))
  let v := bridge a b x
  have hne := bridge_ne a b x
  have hq := terminal_data (by omega) hd hne (hr x hx)
  have h' := hr x hx 1 (right_mem_Icc.mpr zero_le_one)
  simp only [ofReal_one,one_mul] at h'
  have h₁ : AnalyticOnNhd ℂ (fun s => v * endFactor k Q s v) U := by
    intro s hs'
    have hs₀ : s ∈ closedBall t 1 := (lt_min_iff.mp (mem_ball.mp hs')).1.le
    exact analyticAt_const.mul (((analyticAt_const.sub
      (analyticAt_id.mul analyticAt_const)).cpow analyticAt_const (h'.2 s hs₀)).div
        analyticAt_const (h'.1.nonzero (by omega)))
  have h₂ : AnalyticOnNhd ℂ (fun s => shiftedLift k t s (tailZ a b) (tailY k Q t a b) x) U := by
    intro s hs'
    have he := transport_slit hA
      (show s ∈ closedBall t (1/(2*max 1 M)) from (lt_min_iff.mp (mem_ball.mp hs')).2.le)
      (show ‖invGap t (tailZ a b) x‖ ≤ max 1 M from (hM x hx).trans (le_max_right _ _))
    exact analyticAt_const.mul ((analyticAt_const.sub
      ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)).cpow analyticAt_const he)
  have h₀ : t ∈ U := mem_ball_self (by positivity)
  have he := match_lift (Q := Q) (t := t) (z := tailZ a b) (y := tailY k Q t a b) (x := x) (g := fun s => v * endFactor k Q s v) hk
    (h.regular x hx).1 (h.regular x hx).2 (h₁ _ h₀).continuousAt rfl
    (Eventually.of_forall hq.2.1)
  exact h₂.eqOn_of_preconnected_of_eventuallyEq h₁ (convex_ball t _).isPreconnected h₀
    (EventuallyEq.symm he) hs

end HeunSpectralTrees.Periods
