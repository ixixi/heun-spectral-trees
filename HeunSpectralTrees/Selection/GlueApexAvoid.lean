module

public import HeunSpectralTrees.Selection.GlueApexFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation of the two cone arcs from their boundary rays
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t D : ℂ} {Γ : Bool → ℝ → ℂ} {F G : ℂ → ℂ}

theorem ApexLines.on_ray (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (i : Bool) :
    ∀ᶠ z in 𝓝 t, z ≠ t → z ∈ range (Γ i) →
      unitDirection (F z) = phase (edgeHeight (apexGap k) i) * D := by
  let C := fun z ↦ distanceTo k (rootPolynomial ξ) t t {z}
  have hC : Continuous C := (continuous_distanceTo hγ.pos (natDegree_rootPolynomial ξ)
    hγ.mult t).comp (continuous_const.prodMk continuous_id)
  have h₀ : C t = 0 := by
    have he := (hγ.ray i).time (show (0:ℝ) ≤ 0 from le_rfl)
    rw [(hγ.ray i).1 _ le_rfl] at he
    exact he
  have ht := hC.tendsto t
  rw [h₀] at ht
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp (h.2 i))] with z hz hn hi
  obtain ⟨s,rfl⟩ := hi
  have hs : 0 < s := lt_of_not_ge fun he ↦ hn ((hγ.ray i).1 _ he)
  rw [show C (Γ i s) = s from (hγ.ray i).time hs.le] at hz
  have hd := Complex.norm_eq_one_of_pow_eq_one h.1 (Nat.succ_ne_zero k)
  rw [(hz hs).1,mul_comm,direction_real_mul _ (departureScale_pos _ hs)]
  rw [unitDirection,norm_mul,phase_one,hd,one_mul,Complex.ofReal_one,div_one]

theorem wedgeParameter_direction (hd : D^(k+1) = 1) (w : ℂ) :
    unitDirection (wedgeParameter k D w) = phase (stretch k*w.im) * D := by
  have hh := Complex.norm_eq_one_of_pow_eq_one hd (Nat.succ_ne_zero k)
  rw [wedgeParameter,endParameter_direction,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,unitDirection,hh,Complex.ofReal_one,div_one]

theorem ApexLines.avoid (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (hc : ApexChart ξ t F G) :
    ∀ᶠ w in leftEnd, stretch k * w.im ∈ Ioo 0 (2*π) →
      stretch k * w.im ≠ apexGap k → wedgeInverse k G D w ∈ rayComplement Γ := by
  have hu := wedgeParameter_limit hγ.pos D
  have hg := hc.local_right.self_of_nhds.1.continuousAt.tendsto.comp hu
  rw [hc.inverse_base] at hg
  have hh : ∀ᶠ z in 𝓝 t, ∀ i, z ≠ t → z ∈ range (Γ i) →
      unitDirection (F z) = phase (edgeHeight (apexGap k) i) * D :=
    eventually_all.mpr (h.on_ray hγ)
  filter_upwards [hu.eventually hc.local_right,hg.eventually hh] with w hw hw' hy hn i hi
  have he : F (wedgeInverse k G D w) = wedgeParameter k D w := hw.2.1
  have ht : wedgeInverse k G D w ≠ t := fun e ↦ wedgeParameter_nonzero h.1 w
    (he.symm.trans ((congrArg F e).trans hc.base))
  have hs : unitDirection (F (wedgeInverse k G D w)) = phase (edgeHeight (apexGap k) i) * D :=
    hw' i ht hi
  rw [he,wedgeParameter_direction h.1] at hs
  have hd := Complex.norm_eq_one_of_pow_eq_one h.1 (Nat.succ_ne_zero k)
  cases i
  · exact (arcParam_phase hd hy).1 (by simpa [edgeHeight,phase] using hs)
  · exact hn (phase_inj_of_Ioo hy (apexGap_mem hγ.pos)
      (mul_right_cancel₀ (norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)) hs))

end HeunSpectralTrees.Selection
