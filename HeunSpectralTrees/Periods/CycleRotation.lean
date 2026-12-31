module

public import HeunSpectralTrees.Periods.PeriodChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Rotation of genuinely integral chains, including the boundary condition -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {b t : ℂ} {z y : ℝ → ℂ} {p : ℂ → ℂ}

theorem OrdinaryArc.rotate (h : OrdinaryArc k Q t z y) (hd : Q.natDegree = k+1) (hb : b ≠ 0) :
    OrdinaryArc k (Q.scaleRoots b) (b*t) (fun x => b*z x) (fun x => y x/b) := by
  refine ⟨?_,fun x hx => (h.diff _ hx).const_mul _,?_,fun x hx => (h.lift _ hx).div_const _⟩
  · intro x hx
    have he := h.regular x hx
    exact ⟨by rw [← mul_sub]; exact mul_ne_zero hb he.1,rotation_cover hd hb he.2⟩
  · rw [show deriv (fun x => b*z x) = fun x => b*deriv z x from funext (fun _ => deriv_const_mul_field _)]
    exact continuousOn_const.mul h.smooth

theorem IntegralPeriod.rotate (h : IntegralPeriod k Q t p) (hd : Q.natDegree = k+1) (hb : b ≠ 0) :
    IntegralPeriod k (Q.scaleRoots b) (b*t) (fun s => p (b⁻¹*s) / b) := by
  obtain ⟨m,z,y,n,ha,hc,he⟩ := h
  refine ⟨m,fun i x => b*z i x,fun i x => y i x/b,n,fun i => (ha i).rotate hd hb,
    fun f => hc (fun u v => f (b*u) (v/b)),?_⟩
  have ht : Tendsto (fun s => b⁻¹*s) (𝓝 (b*t)) (𝓝 t) := by
    simpa only [inv_mul_cancel_left₀ hb] using
      (show Continuous (fun s : ℂ => b⁻¹*s) by fun_prop).tendsto (b*t)
  filter_upwards [ht.eventually he] with a ha'
  rw [ha',Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ := rotation_period hb (alpha k) t (b⁻¹*a) (z i) (y i)
  rw [mul_inv_cancel_left₀ hb] at h₁
  rw [etaGerm,etaGerm,h₁,mul_div_assoc]

theorem IntegralPeriod.unrotate
    (h : IntegralPeriod k (Q.scaleRoots b) (b*t) p) (hd : Q.natDegree = k+1) (hb : b ≠ 0) :
    IntegralPeriod k Q t (fun s => p (b*s)*b) := by
  have hd' : (Q.scaleRoots b).natDegree = k+1 := by rw [natDegree_scaleRoots,hd]
  have he := h.rotate hd' (inv_ne_zero hb)
  simpa only [← scaleRoots_mul,mul_inv_cancel₀ hb,scaleRoots_one,inv_mul_cancel_left₀ hb,
    inv_inv,div_inv_eq_mul] using he

end HeunSpectralTrees.Periods
