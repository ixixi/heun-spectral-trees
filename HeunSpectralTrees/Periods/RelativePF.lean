module

public import HeunSpectralTrees.Periods.TipPF
public import HeunSpectralTrees.Periods.TerminalPF
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Cancellation of the two interior joints of a relative period -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w s : ℂ} {G F : ℂ → ℂ} {z y : ℝ → ℂ} {r R : ℝ}

theorem pf_add (k : ℕ) (Q : ℂ[X]) (hf : AnalyticAt ℂ F t) (hg : AnalyticAt ℂ G t) :
    pfOperator k Q (fun s => F s + G s) t = pfOperator k Q F t + pfOperator k Q G t := by
  unfold pfOperator
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,mul_add]

theorem pf_normalized (hk : 2 ≤ k) {p : ℂ} (hp : -alpha k * p = (k:ℂ)⁻¹) :
    p = -1/((k:ℂ)-1) := by
  have hn : (k : ℂ) ≠ 0 := by exact_mod_cast show k ≠ 0 by omega
  have hn' : (k : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast show k ≠ 1 by omega)
  unfold alpha at hp
  field_simp at hp ⊢
  linear_combination -hp

theorem relative_pf (hk : 2 ≤ k) (hm : Q.Monic) (hd : Q.natDegree = k+1)
    (hR : 0 < R) (hr : 0 < r) (hr₁ : r ≤ 1) (hr₂ : r ≤ R/2)
    (hstart : z 0 ∈ closedBall t R) (hsmall : ‖z 0-t‖ < r^k/2)
    (hw : w ≠ 0) (hre : endRegion k Q t w) (hend : z 1 = w⁻¹)
    (hz : ContinuousOn z (Icc 0 1)) (hy : ContinuousOn y (Icc 0 1))
    (hdz : ContinuousOn (deriv z) (Icc 0 1))
    (hz' : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ z x)
    (hn : ∀ x ∈ Icc (0 : ℝ) 1, z x - t ≠ 0)
    (hc : ∀ x ∈ Icc (0 : ℝ) 1, Q.eval (z x) * y x ^ k = z x - t)
    (hf : ∀ u ∈ closedBall t R, AnalyticAt ℂ F u ∧ Q.eval u * F u ^ k = 1)
    (hG : ∀ᶠ s in 𝓝 t, G s ^ k = z 0-s)
    (ha : AnalyticAt ℂ (relativeC k Q t w z y G F) t)
    (hjoin : ∀ᶠ s in 𝓝 t, tipY k (z 0) G F s 1 = shiftedLift k t s z y 0 ∧
      endY k Q w s 1 = shiftedLift k t s z y 1) :
    ∀ᶠ s in 𝓝 t, pfOperator k Q (relativeC k Q t w z y G F) s = -1/((k:ℂ)-1) := by
  have hk' : 0 < k := by omega
  have he := (end_analytic hk' hm hre hw).2
  have hb := (compact_action k hz hy hdz hn).2.1
  have hb' : AnalyticAt ℂ (fun u => (k:ℂ)⁻¹ * etaGerm k t z y u) t :=
    analyticAt_const.mul hb
  have ht : AnalyticAt ℂ (tipC k (z 0) G F) t := by
    apply ((ha.sub he).sub hb').congr
    filter_upwards with a
    simp [relativeC]
  have hY := hjoin.self_of_nhds.1
  simp [tipY,tipZ,shiftedLift,shiftFactor] at hY
  have hF : F (z 0) ≠ 0 := by
    intro e
    have h := (hf _ hstart).2
    rw [e,zero_pow hk'.ne',mul_zero] at h
    exact zero_ne_one h
  have hg : ∀ᶠ s in 𝓝 t, G s = G t * (1-(s-t)*(z 0-t)⁻¹)^((k:ℂ)⁻¹) := by
    filter_upwards [hjoin] with u hu
    apply mul_right_cancel₀ hF
    rw [mul_right_comm,hY]
    simpa [tipY,tipZ,shiftedLift,shiftFactor,invGap] using hu.1
  have h₀ := tip_pf hk hd hR hr hr₁ hr₂ hstart hsmall
    (hn 0 (left_mem_Icc.mpr zero_le_one)) hf hG hg
  have h₁ := compact_pf hk hd.le hz hy hz' hdz hn hc
  have h₂ := terminal_pf hk hm hd hre hw
  filter_upwards [ht.eventually_analyticAt,hb'.eventually_analyticAt,
    he.eventually_analyticAt,h₀,h₁,h₂,hjoin] with a ha₀ ha₁ ha₂ hp₀ hp₁ hp₂ hj
  rw [hj.1] at hp₀
  rw [pathBracket,hj.2,show endZ w 1 = z 1 by simp [endZ,hend]] at hp₂
  simp only [pathBracket] at hp₁
  apply pf_normalized hk
  unfold relativeC
  rw [pf_add k Q (F := fun b => tipC k (z 0) G F b + (k:ℂ)⁻¹ * etaGerm k t z y b) (ha₀.add ha₁) ha₂,pf_add k Q ha₀ ha₁,pf_const_mul,
    mul_add,mul_add,hp₀,hp₂,mul_left_comm (-alpha k),hp₁]
  ring

end HeunSpectralTrees.Periods
