module

public import HeunSpectralTrees.Periods.ReflectRay
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Every radial segment lies in the shortest-ray tree -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Polynomial MeasureTheory Filter Set
open scoped Topology Real ComplexConjugate

variable {k : ℕ} {ζ z : ℂ} {Q : ℂ[X]}

def radialStar (k : ℕ) : Set ℂ := {t | ∃ ζ : ℂ, ζ^k = 1 ∧ t ∈ segment ℝ 0 ζ}

theorem reflect_axis (hζ : ‖ζ‖ = 1) (hz : reflectArm ζ z = z) :
    z = ((z*conj ζ).re : ℂ)*ζ := by
  have he : conj (z*conj ζ) = z*conj ζ := by
    calc
      _ = ζ^2 * conj z * conj ζ := by
        rw [map_mul,starRingEnd_self_apply]
        calc
          _ = conj z * ζ * (ζ * conj ζ) := by rw [unit_conj hζ,mul_one]
          _ = _ := by ring
      _ = _ := by rw [← show reflectArm ζ z = ζ^2 * conj z from rfl, hz]
  have hm := congrArg Complex.im he
  rw [Complex.conj_im] at hm
  have h0 : ((z*conj ζ).re : ℂ) = z*conj ζ := by
    rw [Complex.ext_iff]
    simp [show (z*conj ζ).im = 0 by linarith]
  rw [h0, mul_assoc, mul_comm (conj ζ),unit_conj hζ, mul_one]

theorem no_fixed_ray (hk : 2 ≤ k) (hQ : Q = X^(k+1)-X)
    (hd : Q.natDegree = k+1) (hm : Q.Monic) (hp : ζ^k = 1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hn : Q.eval (x*ζ) ≠ 0) {γ : ℝ → ℂ}
    (hγ : IsShortestRay k Q (x*ζ) γ) :
    γ ≠ reflectArm ζ ∘ γ := by
  intro e
  have hk' : 0 < k := by omega
  have hζ := Complex.norm_eq_one_of_pow_eq_one hp hk'.ne'
  have hmul := arm_multiplicity hk hQ hm
  let q := fun u => (γ u * conj ζ).re
  have hc : Continuous q := by
    have h0 := hγ.2.1
    unfold q
    fun_prop
  have he (u : ℝ) : γ u = (q u : ℂ)*ζ := reflect_axis hζ (congrFun e u).symm
  have hq : q 0 = x := by
    unfold q
    rw [hγ.1 0 le_rfl,mul_assoc,unit_conj hζ,mul_one, Complex.ofReal_re]
  obtain ⟨s,hs,hs'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((hγ.escape hk' hd hm hmul).eventually (eventually_gt_atTop 1))).exists
  change 1 < ‖γ s‖ at hs'
  rw [he s,norm_mul,hζ,mul_one,Complex.norm_real,Real.norm_eq_abs] at hs'
  have hex : ∃ u ∈ Icc (0:ℝ) s, q u = 0 ∨ q u = 1 := by
    rcases lt_abs.mp hs' with h|h
    · obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hs.le hc.continuousOn
        (show (1:ℝ) ∈ Icc (q 0) (q s) from ⟨hq.trans_le hx.2,h.le⟩)
      exact ⟨u,hu,.inr hu'⟩
    · obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' hs.le hc.continuousOn
        (show (0:ℝ) ∈ Icc (q s) (q 0) from ⟨by linarith,hq ▸ hx.1⟩)
      exact ⟨u,hu,.inl hu'⟩
  obtain ⟨u,hu,hu'⟩ := hex
  have h : u ≠ 0 := by
    intro hu0
    subst u
    apply hn
    rw [arm_eval hQ,← hq]
    rcases hu' with h|h <;> simp [h,hp]
  have hr := (hγ.regular hk' hd hmul (lt_of_le_of_ne hu.1 (Ne.symm h))).2
  apply hr
  rw [arm_eval hQ, he]
  rcases hu' with h|h <;> simp [h,hp]

theorem star_subset_tree (hk : 2 ≤ k) (hQ : Q = X^(k+1)-X)
    (hd : Q.natDegree = k+1) (hm : Q.Monic) :
    radialStar k ⊆ spectralTree k Q := by
  rintro t ⟨ζ,hp,ht⟩
  by_cases h : Q.eval t = 0
  · exact .inl (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr h)))
  refine Or.inr ⟨h,?_⟩
  rw [segment_eq_image] at ht
  obtain ⟨x,hx,rfl⟩ := ht
  simp only [smul_zero,zero_add,Complex.real_smul] at h ⊢
  have hk' : 0 < k := by omega
  have hζ := Complex.norm_eq_one_of_pow_eq_one hp hk'.ne'
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay hk' hd hm (arm_multiplicity hk hQ hm) (x*ζ)
  exact ⟨γ,reflectArm ζ ∘ γ,hγ,reflect_ray hQ hp hζ (reflect_fixed hζ x) hγ,
    no_fixed_ray hk hQ hd hm hp hx h hγ⟩

end HeunSpectralTrees.Periods
