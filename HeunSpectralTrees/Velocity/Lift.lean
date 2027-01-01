module

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Convex.Contractible
public import HeunSpectralTrees.Finite.HighTransport

@[expose] public section

/-! # A branch of the logarithm on the unwrapped cylinder -/

namespace HeunSpectralTrees.Velocity
open Complex Set Filter Topology Finite.High
noncomputable section

theorem log_lift {G : ℝ × ℝ → ℂ} (hc : Continuous G) (hn : ∀ x, G x ≠ 0) :
    ∃ W : ℝ × ℝ → ℂ, Continuous W ∧ ∀ x, exp (W x) = G x := by
  let F : C(ℝ × ℝ, ℂ) := ⟨G,hc⟩
  have e : exp (log (G 0)) = F 0 := exp_log (hn 0)
  obtain ⟨W,⟨_,h⟩,_⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts F e (fun x => hn x)
  exact ⟨W,W.continuous,fun x => congrFun h x⟩

theorem unique_log {X : Type} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f g : X → ℂ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (h : ∀ x ∈ s, exp (f x) = exp (g x)) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    f x-g x = f y-g y := by
  refine isCoveringMap_exp.constOn_of_comp hs (hf.sub hg) ?_ hx hy
  intro a ha b hb
  apply Subtype.ext
  change exp (f a-g a) = exp (f b-g b)
  rw [exp_sub,exp_sub,h a ha,h b hb,div_self (exp_ne_zero _),div_self (exp_ne_zero _)]

theorem dlog {W G : ℝ → ℂ} (hc : Continuous W) (he : ∀ x, exp (W x) = G x)
    {t : ℝ} {d : ℂ} (hd : HasDerivAt G d t) : HasDerivAt W (d/G t) t := by
  have hn : G t ≠ 0 := (he t) ▸ exp_ne_zero _
  have hp : G t/G t ∈ slitPlane := by rw [div_self hn]; exact one_mem_slitPlane
  have hl := ((hasDerivAt_log hp).comp t (hd.div_const (G t))).add_const (W t)
  rw [div_self hn,inv_one,one_mul] at hl
  refine hl.congr_of_eventuallyEq ?_
  have ht : Tendsto (fun x => (W x-W t).im) (𝓝 t) (𝓝 (0:ℝ)) := by
    simpa [Function.comp_def] using ((Complex.continuous_im.comp (hc.sub (continuous_const (y := W t)))).tendsto t)
  filter_upwards [ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
    with x hx
  change W x = log (G x/G t)+W t
  rw [← he,← he,← exp_sub,log_exp hx.1 hx.2.le,sub_add_cancel]

theorem dre {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (hd : HasDerivAt f d x) :
    HasDerivAt (fun s => (f s).re) d.re x :=
  reCLM.hasFDerivAt.comp_hasDerivAt x hd

theorem dimag {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (hd : HasDerivAt f d x) :
    HasDerivAt (fun s => (f s).im) d.im x :=
  imCLM.hasFDerivAt.comp_hasDerivAt x hd

end
end HeunSpectralTrees.Velocity
