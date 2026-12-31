module

public import HeunSpectralTrees.Geometry.TipPair
public import HeunSpectralTrees.Main.CornerField
public import HeunSpectralTrees.Main.ArmChart
public import HeunSpectralTrees.Main.RayPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering the winning holomorphic germs at a two-ray point -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

open Selection
variable {f g : ℂ → ℂ} {b : ℂ}

theorem real_contact {F : ℂ → ℂ} (ha : AnalyticAt ℂ F b)
    (h : ∀ᶠ z in 𝓝[≠] b, (F z).re ≤ (F b).re) : deriv F b = 0 := by
  by_contra hn
  have hh : ∀ᶠ w in 𝓝 (F b), w.re ≤ (F b).re := by
    rw [← ha.hasStrictDerivAt.map_nhds_eq hn,eventually_map]
    exact eventually_nhdsWithin_iff.mp h |>.mono fun z hz => by
      by_cases he : z = b
      · exact he.symm ▸ le_rfl
      exact hz he
  have ht : Tendsto (fun t : ℝ => F b + (t:ℂ)) (𝓝[>] 0) (𝓝 (F b)) := by
    simpa only [Complex.ofReal_zero,add_zero] using!
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))).const_add (F b)
  obtain ⟨x,hx,hx'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (ht.eventually hh)).exists
  rw [Complex.add_re,Complex.ofReal_re,add_le_iff_nonpos_right] at hx'
  exact (show 0 < x from hx).not_ge hx'

theorem winner_germ {F G : ℂ → ℂ} (hf : AnalyticAt ℂ f b) (hg : AnalyticAt ℂ g b)
    (hF : AnalyticAt ℂ F b) (hG : AnalyticAt ℂ G b)
    (he : (F b).re = (G b).re) (hne : deriv F b ≠ deriv G b)
    (hd : Complex.exp (F b) ≠ Complex.exp (g b))
    (hw : ∀ᶠ z in 𝓝 b, (G z).re ≤ (F z).re →
      Complex.exp (f z) = Complex.exp (F z) ∨ Complex.exp (g z) = Complex.exp (F z)) :
    deriv f b = deriv F b := by
  have hh : (fun z => Complex.exp (f z)) =ᶠ[𝓝 b] (fun z => Complex.exp (F z)) := by
    apply (hf.cexp'.eventually_eq_or_eventually_ne hF.cexp').resolve_right
    intro hn
    have hx : ∀ᶠ z in 𝓝 b, Complex.exp (F z) ≠ Complex.exp (g z) :=
      (hF.cexp'.continuousAt.sub hg.cexp'.continuousAt).eventually_ne
        (sub_ne_zero.mpr hd) |>.mono fun z hz => sub_ne_zero.mp hz
    have hv : ∀ᶠ z in 𝓝[≠] b, ((F-G) z).re ≤ ((F-G) b).re := by
      filter_upwards [hn,hw.filter_mono nhdsWithin_le_nhds,hx.filter_mono nhdsWithin_le_nhds]
        with z hz hz' hz''
      have hlt : (F z).re < (G z).re :=
        lt_of_not_ge fun h => hz'' ((hz' h).resolve_left hz).symm
      simp only [Pi.sub_apply,Complex.sub_re,he,sub_self,sub_nonpos]
      exact hlt.le
    have hz := real_contact (hF.sub hG) hv
    rw [(hF.differentiableAt.hasDerivAt.sub hG.differentiableAt.hasDerivAt).deriv] at hz
    exact hne (sub_eq_zero.mp hz)
  have hx := (hf.differentiableAt.hasDerivAt.cexp.congr_of_eventuallyEq hh.symm).unique
    hF.differentiableAt.hasDerivAt.cexp
  rw [show Complex.exp (f b) = _ from hh.self_of_nhds] at hx
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hx

end HeunSpectralTrees.Geometry
