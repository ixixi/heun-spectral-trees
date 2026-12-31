module

public import HeunSpectralTrees.Selection.GlueEuler
public import HeunSpectralTrees.Selection.GlueLift
import Mathlib.Tactic.Ring

/-!
# Local normal form of the developed primitive at the ramification point
-/

@[expose] public section

open Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {U : Set ℂ} {a : ℂ} {B P G : ℂ → ℂ}

theorem lifted_euler_derivative (hk : 2 ≤ k) (u : ℂ)
    (ha : AnalyticAt ℂ G (u^k))
    (he : ((k-1:ℕ):ℂ)*G (u^k) + (k:ℂ)*u^k*deriv G (u^k) = (k:ℂ)*B (tipLift k a u)) :
    HasDerivAt (fun v ↦ v^(k-1)*G (v^k)) (tipDifferential k a B u) u := by
  have h := (hasDerivAt_pow (k-1) u).mul
    (ha.differentiableAt.hasDerivAt.comp (h := fun v ↦ v^k) u (hasDerivAt_pow k u))
  have hp : u^(k-1)*u^(k-1) = u^(k-2)*u^k := by
    rw [← pow_add,← pow_add,show k-1+(k-1)=k-2+k by omega]
  convert! h using 1
  simp only [Function.comp_apply,show k-1-1=k-2 by omega,tipDifferential]
  calc
    _ = u^(k-2)*(((k-1:ℕ):ℂ)*G (u^k)+(k:ℂ)*u^k*deriv G (u^k)) := by rw [he]; ring
    _ = ((k-1:ℕ):ℂ)*u^(k-2)*G (u^k) +
        (u^(k-2)*u^k)*((k:ℂ)*deriv G (u^k)) := by ring
    _ = _ := by rw [← hp]; ring

theorem TipDevelopment.normal_form (h : TipDevelopment k a B P U) (hk : 2 ≤ k)
    (hu : IsOpen U) (ha : a ∈ U) (hb : AnalyticAt ℂ B a) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ((k-1:ℕ):ℂ)*G 0 = (k:ℂ)*B a ∧
      ∀ᶠ u in 𝓝 (0:ℂ), P u = u^(k-1)*G (u^k) := by
  have hB : AnalyticAt ℂ (fun z ↦ B (a+z)) 0 :=
    (show AnalyticAt ℂ B (a+0) by rwa [add_zero]).comp (f := fun z ↦ a+z)
      (analyticAt_const.add analyticAt_id)
  obtain ⟨G,hG,he⟩ := tip_euler hk hB
  refine ⟨G,hG,by simpa using he.self_of_nhds,?_⟩
  have hk' : k ≠ 0 := by omega
  have ht : Tendsto (fun u : ℂ ↦ u^k) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hk'] using (show Tendsto (fun z : ℂ ↦ z) (𝓝 0) (𝓝 0) from tendsto_id).pow k
  have ha' : tipLift k a 0 ∈ U := by simpa [tipLift,zero_pow hk'] using ha
  let F := fun u ↦ P u - u^(k-1)*G (u^k)
  have hd : ∀ᶠ u in 𝓝 0, HasDerivAt F 0 u := by
    filter_upwards [ht.eventually he,ht.eventually hG.eventually_analyticAt,
      (tipLift_continuous k a).continuousAt.eventually (hu.mem_nhds ha')] with u hu' hu'' hmu
    have hh := (h.2 u hmu).sub (lifted_euler_derivative (a := a) (B := B) hk u hu'' hu')
    rw [sub_self] at hh
    exact hh
  obtain ⟨r,hr,hd'⟩ := eventually_nhds_iff_ball.mp hd
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with u hmu
  have hh := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) r).isPreconnected
    (show DifferentiableOn ℂ F (ball 0 r) from fun z hz ↦
      (hd' z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hd' z hz).deriv) hmu (mem_ball_self hr)
  simpa [F,h.1,zero_pow (show k-1 ≠ 0 by omega),sub_eq_zero] using hh

end HeunSpectralTrees.Selection
