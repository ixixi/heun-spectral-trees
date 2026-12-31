module

public import HeunSpectralTrees.Selection.JointActions
public import HeunSpectralTrees.Selection.BarrierSection
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A branch can be recovered from its strict winning region -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Set Filter Topology Metric
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [Fintype ι] {p : E}
    {A : E → ι → ℂ} {i : ι}

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem wins_open (h : ContinuousAt A p) (hi : wins i (A p)) :
    ∀ᶠ y in 𝓝 p, wins i (A y) := by
  unfold wins
  refine eventually_all.mpr fun j => ?_
  by_cases hji : j = i
  · exact Eventually.of_forall fun _ h' => False.elim (h' hji)
  have ht (l : ι) : Tendsto (fun x => (A x l).re) (𝓝 p) (𝓝 (A p l).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp ((continuous_apply l).continuousAt.tendsto.comp
      h.tendsto)
  have hu := ((ht j).prodMk_nhds (ht i)).eventually
    ((isOpen_lt continuous_fst continuous_snd).mem_nhds (hi j hji))
  exact hu.mono fun _ h _ => h

theorem wins_frequent (ha : AnalyticAt ℂ A p) (hs : Function.Surjective (fderiv ℂ A p))
    (he : ∀ j, (A p j).re = (A p i).re) :
    ∃ᶠ y in 𝓝 p, wins i (A y) := by
  obtain ⟨G,h₀,hg,_,hr⟩ := analytic_fibre_section ha hs
  let f (s : ℝ) (j : ι) := A p j + if j = i then (s:ℂ) else 0
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (A p)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hji : j = i
    · simp only [f,ite_eq_left hji]
      simpa using ((Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).const_add (A p j)
    · simp only [f,ite_eq_right hji,add_zero]
      exact tendsto_const_nhds
  have ht : Tendsto (fun s => (p,f s)) (𝓝[>] 0) (𝓝 (p,A p)) :=
    tendsto_const_nhds.prodMk_nhds hf
  have hv := hg.continuousAt.tendsto.comp ht
  rw [h₀] at hv
  intro h
  obtain ⟨s,hs',hw,hy⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    ((ht.eventually hr).and (hv.eventually h))).exists
  apply hy
  change wins i (A (G (p,f s)))
  rw [hw]
  intro j hj
  simp only [f,ite_eq_right hj,ite_true,add_zero,Complex.add_re,Complex.ofReal_re,he j]
  exact lt_add_of_pos_right _ hs'

theorem winner_identity {f g : E → ℂ} (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (ha : AnalyticAt ℂ A p) (hs : Function.Surjective (fderiv ℂ A p))
    (he : ∀ j, (A p j).re = (A p i).re)
    (h : ∀ᶠ y in 𝓝 p, wins i (A y) → f y = g y) :
    f =ᶠ[𝓝 p] g := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and
      (ha.eventually_analyticAt.and h)))
  have hf' : AnalyticOnNhd ℂ f (ball p r) := fun y hy => (hh hy).1
  have hg' : AnalyticOnNhd ℂ g (ball p r) := fun y hy => (hh hy).2.1
  obtain ⟨y,hy,hy'⟩ := ((wins_frequent ha hs he).and_eventually
    (eventually_mem_set.mpr (ball_mem_nhds p hr))).exists
  have hb : ball p r ∈ 𝓝 y := isOpen_ball.mem_nhds hy'
  have he' : f =ᶠ[𝓝 y] g := by
    filter_upwards [hb,wins_open (hh hy').2.2.1.continuousAt hy] with z hz hw
    exact (hh hz).2.2.2 hw
  exact (hf'.eqOn_of_preconnected_of_eventuallyEq hg'
    (convex_ball p r).isPreconnected hy' he').eventuallyEq_of_mem (ball_mem_nhds p hr)

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem fderiv_eq_of_exp {f g : E → ℂ} (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (h : (fun y => Complex.exp (f y)) =ᶠ[𝓝 p] (fun y => Complex.exp (g y))) :
    fderiv ℂ f p = fderiv ℂ g p := by
  have hh := hf.differentiableAt.hasFDerivAt.cexp.unique
    (hg.differentiableAt.hasFDerivAt.cexp.congr_of_eventuallyEq h)
  rw [show Complex.exp (f p) = Complex.exp (g p) from h.self_of_nhds] at hh
  exact smul_right_injective _ (Complex.exp_ne_zero _) hh

end HeunSpectralTrees.Transfer
