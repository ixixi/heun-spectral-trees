module

public import HeunSpectralTrees.Periods.ConePrimitive
public import HeunSpectralTrees.Periods.LiftChart
import Mathlib.Tactic.FieldSimp

/-! # Nondegeneracy of a cone chart, including its moving centre -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {t z y : ℂ} {Q : ℂ[X]} {U : ℂ × ℂ → ℂ}

def coneIdentity (k : ℕ) (Q : ℂ[X]) (U : ℂ × ℂ → ℂ) (a : ℂ × ℂ) : Prop :=
  (coneExponent k:ℂ)^k * U a * (dz U a)^k = (a.2-a.1)/Q.eval a.2

theorem cone_nondegenerate (hk : 0 < k) (hQ : Q.eval z ≠ 0) (ha : AnalyticAt ℂ U (t,z))
    (h : ∀ᶠ q in 𝓝 (t,z), coneIdentity k Q U q) (h₀ : U (t,t) = 0) :
    dz U (t,z) ≠ 0 := by
  by_cases e : z = t
  · subst z
    have hc := ((analytic_at_slice ha).differentiableAt.hasDerivAt.const_mul
      ((coneExponent k:ℂ)^k)).fun_mul
        ((analytic_at_slice (dz_analytic ha)).differentiableAt.hasDerivAt.fun_pow k)
    have hd := hc.fun_mul (Q.hasDerivAt t)
    have hu : Tendsto (fun w : ℂ => (t,w)) (𝓝 t) (𝓝 (t,t)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have h' := hd.unique (((hasDerivAt_id' t).sub_const t).congr_of_eventuallyEq
      (by filter_upwards [hu.eventually h,
            Q.continuous.continuousAt.eventually_ne hQ] with w hw hw'
          exact (eq_div_iff hw').mp hw))
    intro hn
    simp only [h₀,hn,zero_pow hk.ne',mul_zero,zero_mul,add_zero] at h'
    exact zero_ne_one h'
  have hh := h.self_of_nhds
  unfold coneIdentity at hh
  have hn := hh.trans_ne (div_ne_zero (sub_ne_zero.mpr e) hQ)
  intro he
  exact hn (by rw [he,zero_pow hk.ne',mul_zero])

theorem cone_nonzero (hne : z ≠ t) (hQ : Q.eval z ≠ 0)
    (h : coneIdentity k Q U (t,z)) : U (t,z) ≠ 0 := by
  have hh : (coneExponent k:ℂ)^k * U (t,z) * (dz U (t,z))^k ≠ 0 :=
    Eq.trans_ne h (div_ne_zero (sub_ne_zero.mpr hne) hQ)
  exact right_ne_zero_of_mul (left_ne_zero_of_mul hh)

theorem cone_lift_power (hd : dz U (t,z) ≠ 0) (h : coneIdentity k Q U (t,z))
    (hy : y ^ k = (z-t)/Q.eval z) :
    flatPrimitive k (U (t,z)) (dz U (t,z)) y ^ k = U (t,z) ^ (k+1) :=
  flatPrimitive_power hd (Eq.trans h hy.symm)

end HeunSpectralTrees.Periods
