module

public import HeunSpectralTrees.Geometry.TipDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform angular derivative bound on the one-ray set -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


open scoped Real
variable {φ : ℝ} {B' : ℂ → ℂ}

open Planar Selection
open scoped Real

/-- Upper bound for all lifted germs, independent of the angular coordinate. -/
def tipRate (k m : ℕ) : ℝ :=
  ‖(collisionExponent k m:ℂ)‖ * ‖(heightFactor k m:ℂ)‖ + 1

theorem tipRate_pos (k m : ℕ) : 0 < tipRate k m := by unfold tipRate; positivity

theorem LiftList.all_rates (H : RootInput k m Q P ξ)
    (hx : RootExpansion k m P ξ V R ρ r D C)
    {F : TipLabel k Q ξ (phase θ) → ℂ → ℂ}
    (hf : LiftList k m Q P ξ θ D C F) :
    ∀ᶠ b in towardAngle θ, ∀ i, AnalyticAt ℂ (F i) b ∧
      ‖b * deriv (F i) b‖ ≤ tipRate k m * heightScale k m P ξ b := by
  have : Finite (TipLabel k Q ξ (phase θ)) := H.finite_lifts (phase_ne _)
  refine eventually_all.mpr fun i => ?_
  obtain ⟨A,ha,_,he⟩ := hf.branch i
  obtain ⟨hb,hv⟩ := towardAngle_iff.mp (tendsto_id : Tendsto id (towardAngle θ) _)
  rw [← (label_argument H i).2] at hv
  have hl := (hx.branch_limit ha H.hk H.hm H.hm' H.hp hb hv).2.norm
  have hlt : ‖(collisionExponent k m:ℂ) * angularTerm k m i.val.2‖ < tipRate k m := by
    rw [norm_mul,angularTerm,norm_mul,phase_one,one_mul,tipRate]
    exact lt_add_one _
  filter_upwards [hl.eventually_lt_const hlt,hx.branch_analytic ha hb hv,
    heightScale_pos k m H.hp hb] with b h₁ h₂ hp
  rw [he]
  refine ⟨h₂.1,?_⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_lt_iff₀ hp] at h₁
  exact h₁.le

theorem RootInput.sole_germ (H : RootInput k m Q P ξ)
    (hq : Q.eval (ξ+b) ≠ 0) (ht : ¬ IsTie k Q (ξ+b)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f b ∧ ∀ᶠ z in 𝓝 b, ∀ η,
      IsShortestRay k Q (ξ+z) η → Complex.exp (f z) = terminalCoefficient η := by
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay H.hk H.hd H.hQ H.hM (ξ+b)
  obtain ⟨F,hF⟩ := exists_sideField H.hk H.hd H.hQ H.hM hq
  let i : LocalRay k Q (ξ+b) := ⟨γ,hγ⟩
  let A := fun z : ℂ => ξ+z
  have ha : AnalyticAt ℂ A b := analyticAt_const.add analyticAt_id
  refine ⟨F i ∘ A,(hF.analytic i).comp (f := A) ha,?_⟩
  filter_upwards [ha.continuousAt.eventually hF.cover] with z hz η hη
  obtain ⟨j,hj⟩ := hz _ hη
  have he : i = j := Subtype.ext (by_contra fun hn => ht ⟨_,_,i.property,j.property,hn⟩)
  rw [he]
  exact hj

theorem RootInput.directional_rate (H : RootInput k m Q P ξ) (θ : ℝ) :
    ∀ᶠ b in towardAngle θ, ¬ IsTie k Q (ξ+b) →
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f b ∧ ‖b * deriv f b‖ ≤ tipRate k m * heightScale k m P ξ b ∧
        ∀ᶠ z in 𝓝 b, ∀ η, IsShortestRay k Q (ξ+z) η →
          Complex.exp (f z) = terminalCoefficient η := by
  obtain ⟨V,R,ρ,r,D,C,hx⟩ := root_expansion H.hk H.hm H.hm' H.hp
  obtain ⟨F,hF⟩ := H.lift_list θ hx
  have : Finite (TipLabel k Q ξ (phase θ)) := H.finite_lifts (phase_ne _)
  have hb := (towardAngle_iff.mp (tendsto_id : Tendsto id (towardAngle θ) _)).1
  filter_upwards [hF.all_rates H hx,towardAngle_eventually hF.winners,
    collision_off_root H.h H.hp hb] with b h₁ h₂ hq ht
  obtain ⟨f,hf,he⟩ := H.sole_germ hq ht
  have hh : ∃ i, (fun z => Complex.exp (F i z)) =ᶠ[𝓝 b] (fun z => Complex.exp (f z)) := by
    by_contra! h
    have hn : ∀ᶠ z in 𝓝[≠] b, ∀ i, Complex.exp (F i z) ≠ Complex.exp (f z) :=
      eventually_all.mpr fun i =>
        ((h₁ i).1.cexp'.eventually_eq_or_eventually_ne hf.cexp').resolve_left (h i)
    obtain ⟨z,hz,hw,hu⟩ := (hn.and ((h₂.and he).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨γ,hγ,_⟩ := exists_shortestRay H.hk H.hd H.hQ H.hM (ξ+z)
    obtain ⟨i,hi⟩ := hw _ hγ
    exact hz i (hi.trans (hu _ hγ).symm)
  obtain ⟨i,hi⟩ := hh
  refine ⟨F i,(h₁ i).1,(h₁ i).2,?_⟩
  filter_upwards [he,hi] with z hz he' η hη
  exact he'.trans (hz _ hη)

theorem RootInput.angular_rate (H : RootInput k m Q P ξ) :
    ∀ᶠ b in 𝓝[≠] (0:ℂ), ¬ IsTie k Q (ξ+b) →
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f b ∧ ‖b * deriv f b‖ ≤ tipRate k m * heightScale k m P ξ b ∧
        ∀ᶠ z in 𝓝 b, ∀ η, IsShortestRay k Q (ξ+z) η →
          Complex.exp (f z) = terminalCoefficient η := by
  by_contra h
  obtain ⟨L,hL,hbad⟩ := bad_ultrafilter h
  have hb : Tendsto id L (𝓝[≠] (0:ℂ)) := hL
  obtain ⟨v,hv,hd⟩ := collision_unit_limit L hb
  have hu : Tendsto id L (towardAngle v.arg) := by
    rw [towardAngle_iff,phase_arg (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)),unitDirection,
      hv,Complex.ofReal_one,div_one]
    exact ⟨hb,hd⟩
  obtain ⟨_,hf,hn⟩ := ((hu.eventually (H.directional_rate v.arg)).and hbad).exists
  exact hn hf

end HeunSpectralTrees.Geometry
