module

public import HeunSpectralTrees.Geometry.TipWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real-analytic arcs through the equality points -/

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

variable {θ ε R x : ℝ} {F G₀ : ℂ}

variable {z : ℝ → ℂ}

structure TipTrace (k : ℕ) (Q : Polynomial ℂ) (ξ : ℂ) (θ ε R : ℝ)
    (f g : ℂ → ℂ) (z : ℝ → ℂ) : Prop extends TipWindow k Q ξ θ ε R f g where
  start : z 0 = 0
  points : ∀ x ∈ Ioo (0:ℝ) R, z x ∈ tipSector θ ε ∧ ‖z x‖ = x ∧ IsTie k Q (ξ+z x)

theorem TipWindow.trace (h : TipWindow k Q ξ θ ε R f g) :
    ∃ z, TipTrace k Q ξ θ ε R f g z := by
  classical
  choose! w hw using h.hits
  refine ⟨fun x => if x = 0 then 0 else w x,h,ite_eq_left rfl,?_⟩
  intro x hx
  simpa only [ite_eq_right hx.1.ne'] using hw x hx

theorem TipTrace.identify (h : TipTrace k Q ξ θ ε R f g z)
    (H : RootInput k m Q P ξ) (hx : x ∈ Ioo 0 R)
    (hb : b ∈ tipSector θ ε) (hb' : ‖b‖ = x) (he : (f b-g b).re = 0) : z x = b := by
  obtain ⟨hz,hz',ht⟩ := h.points x hx
  exact h.unique hx hz hz' (H.tied_equal (h.holds _ hz (hz'.trans_lt hx.2)) ht) hb hb' he

theorem TipTrace.analytic (h : TipTrace k Q ξ θ ε R f g z)
    (H : RootInput k m Q P ξ) (hx : x ∈ Ioo 0 R) :
    AnalyticAt ℝ z x ∧ ((deriv f (z x) - deriv g (z x))*deriv z x).im < 0 := by
  obtain ⟨hz,hz',ht⟩ := h.points x hx
  have hp := h.holds _ hz (hz'.trans_lt hx.2)
  have he := H.tied_equal hp ht
  have hd := (hp.analytic_first.differentiableAt.hasDerivAt.sub
    hp.analytic_second.differentiableAt.hasDerivAt).deriv
  obtain ⟨w,hw,ha,hm,hh⟩ := level_inverse (hp.analytic_first.sub hp.analytic_second)
    (by rw [hd]; exact hp.transverse) hx.1 hz'
  have ht' : Tendsto w (𝓝 x) (𝓝 (z x)) := hw ▸ ha.continuousAt.tendsto
  have heq : z =ᶠ[𝓝 x] w := by
    filter_upwards [hh,isOpen_Ioo.mem_nhds hx,
      ht'.eventually ((tipSector_open θ h.narrow).mem_nhds hz)] with y hy hy' hy''
    exact h.identify H hy' hy'' hy.1 (hy.2.trans he)
  rw [hd] at hm
  exact ⟨ha.congr heq.symm,by rwa [heq.deriv_eq]⟩

theorem TipTrace.oriented (h : TipTrace k Q ξ θ ε R f g z)
    (H : RootInput k m Q P ξ) (hk : 1 < k) (hx : x ∈ Ioo 0 R) :
    ∃ γ δ, OrientedPair k Q (ξ+z x) (deriv z x) γ δ ∧
      Complex.exp (f (z x)) = terminalCoefficient γ ∧
      Complex.exp (g (z x)) = terminalCoefficient δ := by
  obtain ⟨hz,hz',ht⟩ := h.points x hx
  exact H.tied_oriented hk (h.near hz (hz'.trans_lt hx.2)) ht (h.analytic H hx).2

end HeunSpectralTrees.Geometry
