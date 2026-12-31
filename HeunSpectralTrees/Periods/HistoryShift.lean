module

public import HeunSpectralTrees.Periods.LiftAlong
import Mathlib.Tactic.Ring

/-! # A transported action ending at a sample, and the regular induction step -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {x y : ℝ}
    {U : Marked k × ℂ → ℂ} {f g : Marked k → ℂ}

def sampleAction (p : Marked k) (γ : ℝ → ℂ) (x : ℝ) (g : Marked k → ℂ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ G F : ℂ → ℂ,
    (∀ z ∈ closedBall p.2 ρ, AnalyticAt ℂ F z ∧ (rootPolynomial p.1).eval z * F z ^ k = 1) →
    (∀ᶠ s in 𝓝 p.2, G s ^ k = γ r-s) →
    (∀ᶠ s in 𝓝 p.2, tipY k (γ r) G F s 1 = liftSpeed k p.2 γ s r) →
    ∀ V, LiftChart k (rootPolynomial p.1) p.2 (γ x) (deriv γ x)⁻¹ V →
    ∀ᶠ s in 𝓝 p.2, tipAction k (γ r) G F s + (∫ u in r..x, shiftSpeed k p.2 γ s u)
      + (V (s,g (markSlice p s))-V (s,γ x)) = (x:ℂ)

theorem sampleAction_step (hγ : RayAt p γ) (hk : 2 ≤ k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0) (hx : 0 < x) (hxy : x ≤ y)
    (hg : AnalyticAt ℂ g p) (hnext : g p = γ y)
    (hu : ∀ t ∈ Icc x y, ∀ᶠ z in 𝓝 (p,γ t), AnalyticAt ℂ U z ∧
      deriv (fun w => U (z.1,w)) z.2 ^ k =
        (z.2-z.1.2) / (rootPolynomial z.1.1).eval z.2)
    (he : ∀ᶠ q in 𝓝 p, U (q,g q) - U (q,f q) = U (p,γ y) - U (p,γ x))
    (ih : sampleAction p γ x f) : sampleAction p γ y g := by
  have hk' : 0 < k := by omega
  let M := chartSpeed U p γ x
  let W := regularSlice p U M
  have hc : ∀ r ∈ Icc x y, LiftChart k (rootPolynomial p.1) p.2 (γ r) (deriv γ r)⁻¹ W :=
    fun _ hr => regularSlice_chart hγ hk' hm ht hx hxy hu hr
  have hmiddle := integrated_chart hγ hk hm hx hxy hc
  have hzero : W (p.2,γ y)-W (p.2,γ x) = (y:ℂ)-(x:ℂ) := by
    rw [← hmiddle.self_of_nhds]
    simp [shiftSpeed,shiftFactor,real_smul]
  have h1 : Tendsto (fun s => g (markSlice p s)) (𝓝 p.2) (𝓝 (γ y)) := by
    rw [← hnext]
    exact hg.continuousAt.tendsto.comp (markSlice_at p)
  have hn := hγ.velocity_ne_zero hk' (natDegree_rootPolynomial p.1)
      (monic_rootPolynomial p.1) hm (hx.trans_le hxy)
  intro ρ hρ
  filter_upwards [ih ρ hρ,Ioo_mem_nhdsGT hx] with r hi hr
  intro G F hF hG he' V hV
  filter_upwards [hi G F hF hG he' W (hc x (left_mem_Icc.mpr hxy)),hmiddle,
    hV.displacement (hc y (right_mem_Icc.mpr hxy)) hk' (inv_ne_zero hn) h1,
    (markSlice_at p).eventually he,shiftSpeed_integrable hγ hk' hm hr.1 hr.2.le,
    shiftSpeed_integrable hγ hk' hm hx hxy] with s hA hB hC hs hD hE
  have hw : W (s,g (markSlice p s))-W (s,f (markSlice p s)) =
      (y:ℂ)-(x:ℂ) := by
    rw [← hzero]
    unfold W regularSlice planeSlice
    rw [← sub_div,← sub_div,hs]
    rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hD hE,hB,hC]
  linear_combination hA + hw

end HeunSpectralTrees.Periods
