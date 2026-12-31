module

public import HeunSpectralTrees.Periods.PeriodChain
public import HeunSpectralTrees.Periods.RelativePF
public import HeunSpectralTrees.Periods.ExteriorPF
import Mathlib.Tactic.Ring

/-! # The homogeneous equation on every regular integral cycle -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {A : ℂ → ℂ}

theorem pf_finite_sum {ι : Type*} (k : ℕ) (Q : ℂ[X]) (s : ℂ) (g : ι → ℂ → ℂ)
    (hg : ∀ i, AnalyticAt ℂ (g i) s) (S : Finset ι) :
    pfOperator k Q (fun w => ∑ i ∈ S, g i w) s = ∑ i ∈ S, pfOperator k Q (g i) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty,zero_mul] using
      (pf_const_mul k Q s 0 (fun _ => 0))
  | @insert i S hi ih =>
    have h : AnalyticAt ℂ (fun w => ∑ j ∈ S, g j w) s := by
      apply Finset.analyticAt_fun_sum
      exact fun j _ => hg j
    simp only [Finset.sum_insert hi]
    rw [pf_add k Q (hg i) h,ih]

theorem IntegralPeriod.pf (h : IntegralPeriod k Q t A) (hk : 2 ≤ k) (hd : Q.natDegree ≤ k+1) :
    ∀ᶠ s in 𝓝 t, pfOperator k Q A s = 0 := by
  obtain ⟨m,z,y,n,ha,hb,hp⟩ := h
  have h₁ := fun i => compact_pf hk hd (ha i).continuous.1 (ha i).continuous.2
    (fun x hx => (ha i).diff x (Ioo_subset_Icc_self hx)) (ha i).smooth
    (fun x hx => ((ha i).regular x hx).1) (fun x hx => ((ha i).regular x hx).2)
  have h₂ (i) := (compact_action k (ha i).continuous.1 (ha i).continuous.2 (ha i).smooth
    (fun x hx => ((ha i).regular x hx).1)).2.1.eventually_analyticAt
  have hn : -alpha k ≠ 0 := neg_ne_zero.mpr (by
    simpa [rising] using rising_alpha_ne_zero hk 1)
  filter_upwards [eventually_all.mpr h₁,eventually_all.mpr h₂,hp.eventually_nhds] with s hq hq' he
  have he' : A =ᶠ[𝓝 s] (fun u => ∑ i, (n i:ℂ)*etaGerm k t (z i) (y i) u) := he
  rw [pf_congr k Q he',pf_finite_sum k Q s (fun i u => (n i:ℂ)*etaGerm k t (z i) (y i) u)
    (fun i => analyticAt_const.mul (hq' i))]
  apply mul_left_cancel₀ hn
  rw [mul_zero,Finset.mul_sum]
  let D := fun w u : ℂ => Q.eval w * (u*(1-(s-t)*(w-t)⁻¹)^((k:ℂ)⁻¹))/(w-s)^k
  refine Eq.trans ?_ (hb D)
  apply Finset.sum_congr rfl
  intro i _
  rw [pf_const_mul,mul_left_comm,hq i]
  rfl

end HeunSpectralTrees.Periods
