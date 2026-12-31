module

public import HeunSpectralTrees.Geometry.TipVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuous lifts of the actual terminal angle on each regular portion -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open scoped Real
variable {x y r θ B : ℝ} {U : Set ℝ} {A : ℝ → ℝ}

/-- A real lift of the terminal direction of the winner along a parameter circle. -/
def TerminalLift (k : ℕ) (Q : Polynomial ℂ) (ξ : ℂ) (r : ℝ)
    (U : Set ℝ) (A : ℝ → ℝ) : Prop :=
  ContinuousOn A U ∧ ∀ θ ∈ U, ∀ γ, IsShortestRay k Q (ξ+(r:ℂ)*phase θ) γ →
    phase (A θ) = terminalDirection γ

/-- One angular derivative bound, common to every regular point of a circle. -/
def CircleRate (k : ℕ) (Q : Polynomial ℂ) (ξ : ℂ) (r B : ℝ) : Prop :=
  ∀ θ : ℝ, ¬ IsTie k Q (ξ+(r:ℂ)*phase θ) →
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f ((r:ℂ)*phase θ) ∧
      ‖(r:ℂ)*phase θ * deriv f ((r:ℂ)*phase θ)‖ ≤ B ∧
      ∀ᶠ z in 𝓝 ((r:ℂ)*phase θ), ∀ η, IsShortestRay k Q (ξ+z) η →
        Complex.exp (f z) = terminalCoefficient η

theorem CircleRate.lift (hc : CircleRate k Q ξ r B) (H : RootInput k m Q P ξ)
    (h₁ : Convex ℝ U) (h₂ : IsOpen U) (h₃ : U.Nonempty)
    (ht : ∀ θ ∈ U, ¬ IsTie k Q (ξ+(r:ℂ)*phase θ)) :
    ∃ A, TerminalLift k Q ξ r U A := by
  choose G hg using fun θ => (exists_shortestRay H.hk H.hd H.hQ H.hM
    (ξ+(r:ℂ)*phase θ)).imp fun _ h => h.1
  let T := fun θ => terminalCoefficient (G θ)
  have hu (θ) (hθ : θ ∈ U) : ContinuousAt T θ ∧ T θ ≠ 0 := by
    obtain ⟨f,hf,_,he⟩ := hc θ (ht θ hθ)
    have ha := continuous_phase.continuousAt (x := θ) |>.const_mul (r:ℂ)
    have h : T =ᶠ[𝓝 θ] (fun x => Complex.exp (f ((r:ℂ)*phase x))) :=
      (ha.eventually he).mono fun x hx => (hx _ (hg x)).symm
    refine ⟨(hf.cexp'.continuousAt.comp (f := fun x => (r:ℂ)*phase x) ha).congr_of_eventuallyEq h,?_⟩
    rw [show T θ = _ from h.self_of_nhds]
    exact Complex.exp_ne_zero _
  obtain ⟨A,hA,hA'⟩ := phase_lift h₁ h₂ h₃ (f := T)
    (fun θ hθ => (hu θ hθ).1.continuousWithinAt) (fun θ hθ => (hu θ hθ).2)
  refine ⟨A,hA,?_⟩
  intro θ hθ γ hγ
  have he : γ = G θ := by_contra fun hn => ht θ hθ ⟨_,_,hγ,hg θ,hn⟩
  exact he.symm ▸ (hA' θ hθ).symm

theorem same_phase_derivative {a b : ℝ → ℝ} (ha : ContinuousAt a θ)
    (hb : HasDerivAt b y θ) (he : ∀ᶠ t in 𝓝 θ, phase (a t) = phase (b t)) :
    HasDerivAt a y θ := by
  let c := a θ-b θ
  have ht : Tendsto (fun t => a t-b t) (𝓝 θ) (𝓝 c) := (ha.sub hb.continuousAt).tendsto
  have h₀ : c ∈ Ioo (c-π) (c+π) := ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  refine (hb.const_add c).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds h₀),he] with t h₁ h₂
  have he' : phase (a t-b t) = phase c := by
    unfold c
    rw [phase_sub,phase_sub,h₂,he.self_of_nhds,div_self (phase_ne _),div_self (phase_ne _)]
  have hh := Circle.exp_injOn_Ico (show c+π-(c-π) ≤ 2*π by linarith)
    (Ioo_subset_Ico_self h₁) (Ioo_subset_Ico_self h₀) (Subtype.ext he')
  exact sub_eq_iff_eq_add.mp hh

theorem CircleRate.lift_derivative (hc : CircleRate k Q ξ r B) (H : RootInput k m Q P ξ)
    (ht : ¬ IsTie k Q (ξ+(r:ℂ)*phase θ))
    (hA : TerminalLift k Q ξ r U A) (hθ : U ∈ 𝓝 θ) :
    DifferentiableAt ℝ A θ ∧ ‖deriv A θ‖ ≤ B := by
  obtain ⟨f,hf,hb,he⟩ := hc θ ht
  let z := fun t : ℂ => (r:ℂ)*Complex.exp (t*Complex.I)
  have hd : HasDerivAt z (z θ * Complex.I) (θ:ℂ) := by
    have hd' := (((hasDerivAt_id' (θ:ℂ)).mul_const Complex.I).cexp.const_mul (r:ℂ))
    simpa only [z,one_mul,mul_assoc] using! hd'
  have hd' := (hf.differentiableAt.hasDerivAt.comp (θ:ℂ) hd).comp_ofReal
  have hi : HasDerivAt (fun t : ℝ => (f (z t)).im)
      (deriv f (z θ)*(z θ*Complex.I)).im θ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hd'
  have hd'' : HasDerivAt A (deriv f (z θ)*(z θ*Complex.I)).im θ := by
    refine same_phase_derivative (hA.1.continuousAt hθ) hi ?_
    filter_upwards [hθ,hd.comp_ofReal.continuousAt.eventually he] with t ht' hh
    obtain ⟨γ,hγ,_⟩ := exists_shortestRay H.hk H.hd H.hQ H.hM (ξ+(r:ℂ)*phase t)
    rw [hA.2 _ ht' _ hγ,terminalDirection,← hh _ hγ,unitDirection,Complex.norm_exp,
      Complex.ofReal_exp,← Complex.exp_sub,phase]
    congr 1
    exact Complex.ext (by simp [z]) (by simp [z])
  refine ⟨hd''.differentiableAt,?_⟩
  rw [hd''.deriv,Real.norm_eq_abs]
  apply (Complex.abs_im_le_norm _).trans
  rw [← mul_assoc,mul_comm _ (z _),norm_mul,Complex.norm_I,mul_one]
  exact hb

end HeunSpectralTrees.Geometry
