module

public import HeunSpectralTrees.Geometry.MatchedRegion
public import HeunSpectralTrees.Geometry.RayLog
public import HeunSpectralTrees.Geometry.TrialGrowth
public import HeunSpectralTrees.Geometry.RelativeExit
public import HeunSpectralTrees.Geometry.DirectionLabels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalizing the annular differential on an outgoing direction -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ z b : ℂ} {γ : ℝ → ℂ}
    {θ α ρ r s : ℝ} {V R : AnnularPair → ℂ} {ι : Type*} {l : Filter ι} {u : ι → ℂ}


def collisionUnit (k : ℕ) (P : Polynomial ℂ) (ξ z : ℂ) : ℂ :=
  binomialRoot k (1 - P.eval ξ / P.eval (ξ+z))

theorem collisionUnit_zero (k : ℕ) (hp : P.eval ξ ≠ 0) :
    collisionUnit k P ξ 0 = 1 := by
  rw [collisionUnit,add_zero,div_self hp,sub_self,binomialRoot_one]

theorem collisionUnit_pow (hk : 0 < k) (P : Polynomial ℂ) (ξ z : ℂ) :
    collisionUnit k P ξ z ^ k = P.eval ξ / P.eval (ξ+z) := by
  rw [collisionUnit,binomialRoot,Complex.cpow_nat_inv_pow _ hk.ne',sub_sub_cancel]

theorem collisionUnit_analytic (k : ℕ) (hp : P.eval ξ ≠ 0) :
    AnalyticAt ℂ (collisionUnit k P ξ) 0 := by
  have ha : AnalyticAt ℂ (fun z => P.eval z) (ξ+0) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall P.differentiable)
  have hb : AnalyticAt ℂ (fun z => 1-P.eval ξ/P.eval (ξ+z)) 0 :=
    analyticAt_const.sub (analyticAt_const.div
      (ha.comp (f := fun z : ℂ => ξ+z) (analyticAt_const.add analyticAt_id)) (by simpa using hp))
  have hc := analytic_binomialRoot k
  rw [← show 1-P.eval ξ/P.eval (ξ+0) = 0 by rw [add_zero,div_self hp,sub_self]] at hc
  exact hc.comp (f := fun z => 1-P.eval ξ/P.eval (ξ+z)) hb

def branchScale (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (θ : ℝ) : ℂ :=
  (↑(‖P.eval ξ‖ ^ (1/(k:ℝ))):ℂ)⁻¹ / phase (collisionExponent k m * θ)

theorem branchScale_pow (hk : 0 < k) (hp : P.eval ξ ≠ 0) (hn : m+n=k+1)
    (hd : phase θ ^ n = unitDirection (P.eval ξ)) :
    branchScale k m P ξ θ ^ k = (P.eval ξ)⁻¹ := by
  have he : (k:ℝ)*collisionExponent k m = (n:ℝ) := by
    rw [collisionExponent_eq hk hn,mul_div_cancel₀ _ (show (k:ℝ) ≠ 0 by positivity)]
  rw [branchScale,div_pow,inv_pow,← Complex.ofReal_pow,one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) hk.ne',← phase_nat_mul,
    ← mul_assoc,he,phase_nat_mul,hd,unitDirection]
  have hne := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp)
  field_simp

theorem collision_exponential_pow (hk : 0 < k) (hn : m+n=k+1) {L : ℂ}
    (hL : Complex.exp L = z) :
    Complex.exp ((collisionExponent k m:ℂ)*L) ^ k = z ^ n := by
  have he : (k:ℂ)*collisionExponent k m = (n:ℂ) := by
    rw [collisionExponent_eq hk hn,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_natCast,mul_div_cancel₀ _ (show (k:ℂ) ≠ 0 by exact_mod_cast hk.ne')]
  rw [← Complex.exp_nat_mul,← mul_assoc,he,Complex.exp_nat_mul,hL]

theorem IsShortestRay.departure_pow (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hm : m < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0) (hn : m+n=k+1) :
    initialDirection ξ γ ^ n = unitDirection (P.eval ξ) ∧
    Tendsto (fun s => unitDirection (deriv γ s)) (𝓝[>] 0) (𝓝 (initialDirection ξ γ)) := by
  have hn' : 0 < n := by omega
  obtain ⟨a,ha,hpow,hl⟩ := hγ.tip_coefficient hk hd hQ hM h hp hn hn'
  obtain ⟨hu,hv⟩ := hγ.tip_direction_limits hk hd hQ hM h hp hn hn' ha hl
  rw [tendsto_nhds_unique (hγ.initial_direction hk hd hQ hM) hu]
  exact ⟨tip_direction_pow hk hn' hpow,hv⟩

end HeunSpectralTrees.Geometry
