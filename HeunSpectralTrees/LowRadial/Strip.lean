module
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # The minimum principle for a horizontal strip -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology Metric InnerProductSpace

def strip (a b : ℝ) := {z : ℂ | a < z.im ∧ z.im < b}

def edge (a b : ℝ) (p : ℂ) := p.im = a ∨ p.im = b

def above (a b : ℝ) (f : ℂ → ℝ) (p : ℂ) :=
  ∃ c > (0:ℝ), ∀ᶠ z in 𝓝[strip a b] p, c ≤ f z

theorem strip_open (a b : ℝ) : IsOpen (strip a b) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

theorem strip_connected (a b : ℝ) : IsPreconnected (strip a b) :=
  ((convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt b)).isPreconnected

variable {a b : ℝ} {f : ℂ → ℝ}

theorem min_constant (hf : HarmonicOnNhd f (strip a b)) {p : ℂ} (hp : p ∈ strip a b)
    (hm : IsLocalMin f p) : ∀ z ∈ strip a b, f z = f p := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((strip_open _ _).mem_nhds hp)
  have hh : HarmonicOnNhd f (ball p r) := fun z hz => hf z (hr' hz)
  obtain ⟨g,hg,he⟩ := hh.exists_analyticOnNhd_ball_re_eq
  let G := fun z => exp (-g z)
  have h₁ : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ G z := by
    filter_upwards [ball_mem_nhds p hr] with z hz using (hg z hz).differentiableAt.neg.cexp
  have h₂ (z : ℂ) (hz : z ∈ ball p r) : ‖G z‖ = Real.exp (-f z) := by
    unfold G
    rw [norm_exp,neg_re,show (g z).re = f z from he hz]
  have h₃ : IsLocalMax (norm ∘ G) p := by
    filter_upwards [ball_mem_nhds p hr,hm] with z hz hz'
    change ‖G z‖ ≤ ‖G p‖
    rw [h₂ z hz,h₂ p (mem_ball_self hr)]
    exact Real.exp_le_exp.mpr (neg_le_neg hz')
  have h₄ : f =ᶠ[𝓝 p] fun _ => f p := by
    filter_upwards [ball_mem_nhds p hr,norm_eventually_eq_of_isLocalMax h₁ h₃] with z hz hz'
    rw [h₂ z hz,h₂ p (mem_ball_self hr)] at hz'
    exact neg_injective (Real.exp_injective hz')
  have ha : AnalyticOnNhd ℝ f (strip a b) := fun z hz => HarmonicAt.analyticAt (hf z hz)
  exact fun _ hz => ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (strip_connected _ _) hp h₄ hz

theorem edge_left {p : ℂ} (hp : p ∈ closure (strip a b)) (ho : p ∉ strip a b) :
    edge a b p := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hp
  have h := (continuous_im.tendsto p).mono_left
    (nhdsWithin_le_nhds (s := strip a b))
  have ha := ge_of_tendsto h ((show ∀ᶠ z in 𝓝[strip a b] p, z ∈ strip a b from self_mem_nhdsWithin).mono fun z hz => hz.1.le)
  have hb := le_of_tendsto h ((show ∀ᶠ z in 𝓝[strip a b] p, z ∈ strip a b from self_mem_nhdsWithin).mono fun z hz => hz.2.le)
  unfold edge
  exact or_iff_not_imp_left.mpr fun h₀ => hb.eq_or_lt.resolve_right
    fun h₁ => ho ⟨lt_of_le_of_ne ha (Ne.symm h₀),h₁⟩

end HeunSpectralTrees.LowRadial
