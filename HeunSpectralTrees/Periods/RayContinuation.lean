module

public import HeunSpectralTrees.Periods.History
public import HeunSpectralTrees.Periods.EndDisplacement
public import HeunSpectralTrees.Periods.EndNormalize
import Mathlib.Tactic.Ring

/-! # Transport of a terminal logarithm fixes one integer on an entire germ -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {P : Marked k × ℂ → ℂ}
    {g B : Marked k → ℂ} {G F : ℂ → ℂ} {r R : ℝ}

theorem constant_log_shift {f : ℂ → ℂ} {t : ℂ} (h : ContinuousAt f t)
    (he : ∀ᶠ s in 𝓝 t, exp (f s) = 1) :
    ∃ n : ℤ, ∀ᶠ s in 𝓝 t, f s = n * (2 * Real.pi * I) := by
  obtain ⟨n,hn⟩ := exp_eq_one_iff.mp he.self_of_nhds
  have hi := (hasStrictDerivAt_exp (f t)).eventually_left_inverse (exp_ne_zero _)
  refine ⟨n,?_⟩
  filter_upwards [he,h.eventually hi] with s hs hs'
  rw [← he.self_of_nhds] at hs
  rw [hs,hi.self_of_nhds] at hs'
  exact hs'.symm.trans hn

theorem action_from_sample (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hr : 0 < r) (hrR : r ≤ R) (hn : γ R ≠ 0)
    (hb : SelectedAction p γ P R B g)
    (he : ∀ᶠ q in 𝓝 p, exp (B q + (R:ℂ)) = (endMap (fun z => P (q,z)) (g q)⁻¹)⁻¹)
    (hu : ∀ᶠ s in 𝓝 p.2, exp (endAction k (rootPolynomial p.1) (γ R)⁻¹ s) =
      endMap (fun w => P (markSlice p s,w)) (γ R)⁻¹)
    (hA : AnalyticAt ℂ (rayAction k (rootPolynomial p.1) p.2 γ r R G F) p.2)
    (hv : ∀ᶠ s in 𝓝 p.2, tipAction k (γ r) G F s + (∫ u in r..R, shiftSpeed k p.2 γ s u)
      + (endSlice p P (γ R) (s,g (markSlice p s))-endSlice p P (γ R) (s,γ R)) = (R:ℂ)) :
    ∃ n : ℤ, ∀ᶠ s in 𝓝 p.2, rayAction k (rootPolynomial p.1) p.2 γ r R G F s =
      -B (markSlice p s) + n * (2 * Real.pi * I) := by
  have hg := hb.2.1.continuousAt.comp (markSlice_analytic p p.2).continuousAt
  have hg' : (g ∘ markSlice p) p.2 ≠ 0 := by change g p ≠ 0; rwa [hb.2.2.1]
  have hc := hA.continuousAt.add (hb.1.1.continuousAt.comp (markSlice_analytic p p.2).continuousAt)
  have ha : ∀ᶠ s in 𝓝 p.2, exp (rayAction k (rootPolynomial p.1) p.2 γ r R G F s +
      B (markSlice p s)) = 1 := by
    filter_upwards [hg.eventually_ne hg',(markSlice_at p).eventually he,hu,hv] with s hs he' hu' hv'
    have hx := endSlice_exp p P hn (show g (markSlice p s) ≠ 0 from hs) s
    rw [← he',← hu',← exp_add] at hx
    rw [rayAction,relativeAction,show rayArc γ r R 0 = γ r by simp [rayArc,rayTime],
      shifted_middle_action hγ hk hm hr hrR]
    convert exp_eq_exp_iff_exp_sub_eq_one.mp hx.symm using 2
    linear_combination hv'
  obtain ⟨n,hn'⟩ := constant_log_shift hc ha
  refine ⟨n,?_⟩
  filter_upwards [hn'] with s hs
  change rayAction k (rootPolynomial p.1) p.2 γ r R G F s + B (markSlice p s) = _ at hs
  linear_combination hs

end HeunSpectralTrees.Periods
