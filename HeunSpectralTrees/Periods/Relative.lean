module

public import HeunSpectralTrees.Periods.Match
import Mathlib.Tactic.Ring

/-! # The relative action, including both ends and an arbitrary ordinary middle arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {t : ℂ} {Q : ℂ[X]}

def relativeAction (k : ℕ) (Q : ℂ[X]) (t w : ℂ) (z y : ℝ → ℂ) (G F : ℂ → ℂ) (s : ℂ) :=
  tipAction k (z 0) G F s + actionGerm k t z y s + endAction k Q w s

def relativeC (k : ℕ) (Q : ℂ[X]) (t w : ℂ) (z y : ℝ → ℂ) (G F : ℂ → ℂ) (s : ℂ) :=
  tipC k (z 0) G F s + (k:ℂ)⁻¹ * etaGerm k t z y s + endC k Q w s

theorem relative_action (hk : 2 ≤ k) (hm : Q.Monic) (hd : Q.natDegree = k+1)
    (hQ : Q.eval t ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ w in 𝓝[≠] (0:ℂ), ∀ z y : ℝ → ℂ,
      z 0 ∈ closedBall t R → z 1 = w⁻¹ → y 1 = endY k Q w t 1 →
      ContinuousOn z (Icc 0 1) → ContinuousOn y (Icc 0 1) →
      ContinuousOn (deriv z) (Icc 0 1) →
      (∀ x ∈ Icc (0:ℝ) 1, z x - t ≠ 0) →
      (∀ x ∈ Icc (0:ℝ) 1, Q.eval (z x)*y x ^ k = z x-t) →
      ∃ G F : ℂ → ℂ, (∀ u ∈ closedBall t R, AnalyticAt ℂ F u ∧ Q.eval u * F u ^ k = 1) ∧
        (∀ᶠ s in 𝓝 t, G s ^ k = z 0-s) ∧ tipY k (z 0) G F t 1 = y 0 ∧
        AnalyticAt ℂ (relativeAction k Q t w z y G F) t ∧
        AnalyticAt ℂ (relativeC k Q t w z y G F) t ∧
        ∀ᶠ s in 𝓝 t,
          HasDerivAt (relativeAction k Q t w z y G F) (-relativeC k Q t w z y G F s) s ∧
          tipY k (z 0) G F s 1 = shiftedLift k t s z y 0 ∧
          endY k Q w s 1 = shiftedLift k t s z y 1 ∧
          (∀ x ∈ Icc (0:ℝ) 1, Q.eval (z x) * shiftedLift k t s z y x ^ k = z x-s) ∧
          (∀ x ∈ Icc (0:ℝ) 1, Q.eval (tipZ k (z 0) s x)*tipY k (z 0) G F s x ^ k =
            tipZ k (z 0) s x-s) ∧
          (∀ x : ℝ, 0 < x → x ≤ 1 → Q.eval (endZ w x)*endY k Q w s x ^ k = endZ w x-s) ∧
          Tendsto (fun u : ℝ => (∫ x in (1:ℝ)..u, omegaDensity (endZ w) (endY k Q w s) x)
            - endLog w u) (𝓝[>] 0) (𝓝 (endAction k Q w s)) := by
  have hk' : 0 < k := by omega
  obtain ⟨R,hR,htip⟩ := tip_action_exists hk hQ
  refine ⟨R,hR,?_⟩
  filter_upwards [(eventually_endRegion k hm t).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hr hw
  change w ≠ 0 at hw
  intro z y hstart hend hlast hz hy hdz hn hc
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨G,F,hF,hG,hv,hg,ha₁,hc₁,h₁'⟩ := htip _ hstart (hn 0 h₀) _ (hc 0 h₀)
  obtain ⟨ha₂,hc₂,h₂'⟩ := compact_action k hz hy hdz hn
  obtain ⟨ha₃,hc₃⟩ := end_analytic hk' hm hr hw
  refine ⟨G,F,hF,hG,hv,(ha₁.add ha₂).add ha₃,(hc₁.add (analyticAt_const.mul hc₂)).add hc₃,?_⟩
  have hm₀ := tip_match hk (hn 0 h₀) (hc 0 h₀) hg hv (h₁'.mono fun _ h => h.2)
  have hm₁ := end_match hk hd hw hr hend hlast (hn 1 h₁) (hc 1 h₁)
  have hu : ContinuousOn (invGap t z) (Icc 0 1) :=
    (hz.sub continuousOn_const).inv₀ hn
  obtain ⟨r,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hr' : 0 < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb' (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ‖invGap t z x‖ ≤ max 1 r :=
    (hb x (Ioo_subset_Icc_self hx)).trans (le_max_right _ _)
  filter_upwards [h₁',h₂',hm₀,hm₁,ball_mem_nhds t zero_lt_one,
    ball_mem_nhds t (by positivity : 0 < 1/(2*max 1 r))] with s hA hB hC hD hs hs'
  refine ⟨?_,hC,hD,(fun x hx => shifted_cover s hk (hn x hx) (hc x hx)),hA.2,
    (fun x hx hx' => end_cover hk' hd hw hx (hr x ⟨hx.le,hx'⟩).1 s),
    end_action_limit hk' hm hr hw (ball_subset_closedBall hs)⟩
  rw [← eta_integral k hr' hb' (fun x hx => hn x (Ioo_subset_Icc_self hx)) hs' y] at hB
  apply ((hA.1.fun_add hB).fun_add (end_derivative hk' hm hr hw hs)).congr_deriv
  rw [relativeC]
  ring

end HeunSpectralTrees.Periods
