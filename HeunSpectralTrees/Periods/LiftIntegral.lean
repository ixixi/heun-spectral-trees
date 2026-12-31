module

public import HeunSpectralTrees.Periods.GeneralPair

/-! # Regularizing an arbitrary lifted middle arc between the two end charts -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ}

theorem relative_integral_of_arc (hk : 2 ≤ k) (hQ : Q.Monic)
    (hd : Q.natDegree = k+1) (ht : Q.eval t ≠ 0) :
    ∃ ε > 0, ∀ᶠ u in 𝓝[≠] (0:ℂ), ∀ z y, OrdinaryArc k Q t z y →
      z 0 ∈ ball t ε → z 1 = u⁻¹ → y 1 = endY k Q u t 1 →
      ∃ G F : ℂ → ℂ, RelativeIntegral k Q t (relativeC k Q t u z y G F) ∧
        AnalyticAt ℂ (relativeC k Q t u z y G F) t ∧
        AnalyticAt ℂ (relativeAction k Q t u z y G F) t ∧
        ∀ᶠ s in 𝓝 t,
          HasDerivAt (relativeAction k Q t u z y G F) (-relativeC k Q t u z y G F s) s ∧
          pfOperator k Q (relativeC k Q t u z y G F) s = -1/((k:ℂ)-1) ∧
          tipY k (z 0) G F s 1 = shiftedLift k t s z y 0 ∧
          endY k Q u s 1 = shiftedLift k t s z y 1 ∧
          (∀ x ∈ Icc (0:ℝ) 1, Q.eval (z x) * shiftedLift k t s z y x ^ k = z x-s) ∧
          (∀ x ∈ Icc (0:ℝ) 1, Q.eval (tipZ k (z 0) s x)*tipY k (z 0) G F s x ^ k =
            tipZ k (z 0) s x-s) ∧
          (∀ x : ℝ, 0 < x → x ≤ 1 → Q.eval (endZ u x)*endY k Q u s x ^ k = endZ u x-s) ∧
          Tendsto (fun v : ℝ => (∫ x in (1:ℝ)..v, omegaDensity (endZ u) (endY k Q u s) x)
            - endLog u v) (𝓝[>] 0) (𝓝 (endAction k Q u s)) := by
  obtain ⟨R,hR,h⟩ := relative_action hk hQ hd ht
  obtain ⟨r,hr⟩ := terminalRadius_exists k hQ t
  refine ⟨min R ((min 1 (R/2))^k/2),by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:ℂ) hr.1)] with u hu hn hb
  intro z y hz ha hz₁ hy₁
  rw [mem_ball,lt_min_iff] at ha
  have hw := ha.2
  rw [dist_eq_norm] at hw
  obtain ⟨G,F,hf,hg,_,h₁,h₂,h₃⟩ := hu z y (ball_subset_closedBall ha.1) hz₁ hy₁
    hz.continuous.1 hz.continuous.2 hz.smooth (fun x hx => (hz.regular x hx).1)
      (fun x hx => (hz.regular x hx).2)
  have hc : TipCut k t (z 0) (y 0) (tipC k (z 0) G F) R F G := by
    refine ⟨sub_ne_zero.mp (hz.regular 0 (by simp)).1,ha.1,hw,hg,?_,EventuallyEq.rfl⟩
    filter_upwards [h₃] with s hs
    simpa [shiftedLift,shiftFactor,invGap,tipY,tipZ] using hs.2.1
  have hp : RelativeIntegral k Q t (relativeC k Q t u z y G F) := by
    rw [mem_ball,dist_zero_right] at hb
    exact ⟨_,_,u,_,_,_,fun s => (k:ℂ)⁻¹ * etaGerm k t z y s,_,_,⟨hR,hf⟩,hc,hn,hr,hb,
      ⟨z,y,hz,rfl,rfl,hz₁,hy₁,Eventually.of_forall fun _ => rfl⟩,Eventually.of_forall fun _ => rfl⟩
  obtain ⟨_,_,_,he⟩ := hp.equation hk hQ hd
  refine ⟨G,F,hp,h₂,h₁,?_⟩
  filter_upwards [h₃,he] with s hs hs'
  exact ⟨hs.1,hs'.2,hs.2⟩

end HeunSpectralTrees.Periods
