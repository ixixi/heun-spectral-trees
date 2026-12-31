module

public import HeunSpectralTrees.Main.TreeComponent
public import HeunSpectralTrees.Geometry.Phase
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # A continuous angular coordinate prevents separation of the plane -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter Complex
open scoped Topology Real
variable {x z : ℂ} {T U : Set ℂ} {F : ℂ → ℂ}

theorem local_log_analytic (hc : ContinuousAt F z)
    (h : ∀ᶠ w in 𝓝 z, exp (F w) = w-x) :
    AnalyticAt ℂ F z ∧ deriv F z = 1/(z-x) := by
  have hn : z-x ≠ 0 := h.self_of_nhds ▸ exp_ne_zero (F z)
  have h₀ := ((continuous_im.continuousAt.comp (hc.sub continuousAt_const)) :
    ContinuousAt (fun w ↦ (F w - F z).im) z)
  have ho : ∀ᶠ w in 𝓝 z, (F w - F z).im ∈ Ioo (-π) π :=
    h₀.eventually (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  let g := fun w : ℂ ↦ (w-x)/(z-x)
  have hg : g z ∈ slitPlane := by simp [g,hn]
  have he : F =ᶠ[𝓝 z] (fun w ↦ log (g w) + F z) := by
    filter_upwards [h,ho] with w hw ha
    dsimp only [g]
    rw [← hw,← h.self_of_nhds,← exp_sub,log_exp ha.1 ha.2.le,sub_add_cancel]
  have ha : AnalyticAt ℂ g z := (analyticAt_id.sub analyticAt_const).div analyticAt_const hn
  have hd : HasDerivAt g (1/(z-x)) z := ((hasDerivAt_id' z).sub_const x).div_const _
  have hh := (((hd.clog hg).add_const (F z)).congr_of_eventuallyEq he).deriv
  rw [show g z = 1 from div_self hn,div_one] at hh
  exact ⟨((ha.clog hg).add analyticAt_const).congr he.symm,hh⟩

def HasArgument (T : Set ℂ) (x : ℂ) : Prop :=
  ∃ θ : ℂ → ℝ, ContinuousOn θ T ∧ ∀ z ∈ T, phase (θ z) = unitDirection (z-x)

theorem HasArgument.primitive (ht : IsClosed T) (hx : x ∈ Tᶜ)
    (h : HasArgument T x) :
    ∃ (F : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ T ⊆ U ∧
      ∀ z ∈ U, AnalyticAt ℂ F z ∧ deriv F z = 1/(z-x) := by
  obtain ⟨θ,hθ,he⟩ := h
  let a : C(T,ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hθ⟩
  obtain ⟨φ,hφ⟩ := a.exists_restrict_eq ht
  let g := fun z : ℂ ↦ (z-x)/phase (φ z)
  have hg : Continuous g := (continuous_id.sub continuous_const).div
    (continuous_phase.comp φ.continuous) (fun _ ↦ exp_ne_zero _)
  let U := g ⁻¹' slitPlane
  have hu : IsOpen U := isOpen_slitPlane.preimage hg
  let F := fun z : ℂ ↦ log (g z) + (φ z:ℂ)*I
  refine ⟨F,U,hu,?_,?_⟩
  · intro z hz
    have hn : z-x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx (h ▸ hz))
    have he' : φ z = θ z := DFunLike.congr_fun hφ ⟨z,hz⟩
    have he'' : g z = ‖z-x‖ := by
      dsimp only [g]
      rw [he',he _ hz,unitDirection,div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ hn]
    change g z ∈ slitPlane
    rw [he'']
    exact Or.inl (by simpa using norm_pos_iff.mpr hn)
  intro z hz
  apply local_log_analytic
  · exact ((continuousAt_clog (show g z ∈ slitPlane from hz)).comp hg.continuousAt).add
      ((continuous_ofReal.continuousAt.comp φ.continuous.continuousAt).mul continuousAt_const)
  filter_upwards [hu.mem_nhds hz] with w hw
  dsimp only [F]
  rw [exp_add,exp_log (slitPlane_ne_zero hw)]
  exact div_mul_cancel₀ _ (exp_ne_zero _)

theorem complement_of_arguments (ht : IsCompact T) (h : ∀ x ∈ Tᶜ, HasArgument T x) :
    IsPreconnected Tᶜ :=
  complement_of_primitives ht (fun x hx ↦ (h x hx).primitive ht.isClosed hx)

end HeunSpectralTrees.Planar
