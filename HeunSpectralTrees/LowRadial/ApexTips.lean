module

public import HeunSpectralTrees.LowRadial.Disk
public import HeunSpectralTrees.Geometry.RaySum
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-! # The initial directions reach both sides of each line through the apex -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Geometry
open scoped Real RealInnerProductSpace ComplexConjugate
noncomputable section

variable {k : ℕ} {a ζ : ℂ} {γ : Fin (k+1) → ℝ → ℂ}

theorem roots_positive (hk : 1 < k) (ha : a ≠ 0) (hi : ζ.im ≠ 0) (hp : ζ^(k+1) = 1) :
    PositiveTips (fun j : Fin (k+1) => a*ζ^j.val) := by
  have hz : ζ ≠ 1 := fun e => hi (by rw [e];rfl)
  have hs : ∑ j : Fin (k+1), a*ζ^j.val = 0 := by
    rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun j => ζ^j),geom_sum_eq hz,
      hp,sub_self,zero_div,mul_zero]
  intro n hn
  by_contra! h
  have he : ∑ j : Fin (k+1), ⟪n,a*ζ^j.val⟫ = 0 := by
    rw [← inner_sum,hs,inner_zero_right]
  have he' (j : Fin (k+1)) : (conj n * a * ζ^j.val).re = 0 := by
    have hl := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => h j)).mp he j (Finset.mem_univ _)
    rw [← hl,Complex.inner]
    simp [mul_re,mul_im]
    ring
  have h₀ : (conj n * a).re = 0 := by simpa using he' 0
  have h₁ := he' ⟨1,by omega⟩
  simp only [pow_one,mul_re (conj n * a),h₀,zero_mul,zero_sub,neg_eq_zero] at h₁
  exact mul_ne_zero (show conj n ≠ 0 by simpa using hn) ha
    (Complex.ext h₀ ((mul_eq_zero.mp h₁).resolve_right hi))

theorem regular_positive (hk : 1 < k) (ha : ‖a‖ = 1) :
    PositiveTips (fun j : Fin (k+1) => a*phase (2*π*j.val/(k+1))) := by
  let x := 2*π/(k+1)
  have hp : 0 < x := by unfold x; positivity
  have hb : x < π := by
    have hh : 2 < (k:ℝ)+1 := by exact_mod_cast (show 2 < k+1 by omega)
    unfold x
    rw [div_lt_iff₀ (by positivity),mul_comm π]
    exact mul_lt_mul_of_pos_right hh Real.pi_pos
  have hi : (phase x).im ≠ 0 := by
    simpa only [phase,Complex.exp_ofReal_mul_I_im] using (Real.sin_pos_of_pos_of_lt_pi hp hb).ne'
  have he : phase x ^ (k+1) = 1 := by
    rw [← phase_nat_mul,Nat.cast_add,Nat.cast_one,show ((k:ℝ)+1)*x = 2*π by
      unfold x;field_simp,phase]
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha];norm_num)
  have h := roots_positive hk hn hi he
  convert h using 1
  funext j
  rw [← phase_nat_mul,show 2*π*j.val/(k+1) = (j.val:ℝ)*x by unfold x;ring]

theorem apex_positive (hk : 1 < k) (ha : ‖a‖ = 1)
    (hd : ∀ j, Tendsto (fun s => unitDirection (γ j s)) (𝓝[>] 0)
      (𝓝 (a*phase (2*π*j.val/(k+1))))) :
    ∀ n : ℂ, n ≠ 0 → ∃ q ∈ axisUnion γ, 0 < ⟪n,q⟫ := by
  intro n hn
  obtain ⟨j,hj⟩ := regular_positive hk ha n hn
  have ht := (tendsto_const_nhds (x := n)).inner (𝕜 := ℝ) (hd j)
  obtain ⟨s,hs,hs',hp⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (show (0:ℝ)<1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds).and
      (ht.eventually (lt_mem_nhds hj)))).exists
  refine ⟨γ j s,mem_axisUnion γ j ⟨le_of_lt hs,hs'.le⟩,?_⟩
  change 0 < ⟪n,unitDirection (γ j s)⟫ at hp
  rw [show unitDirection (γ j s) = ‖γ j s‖⁻¹ • γ j s by
    rw [unitDirection,div_eq_mul_inv,real_smul,ofReal_inv,mul_comm],real_inner_smul_right] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end
end HeunSpectralTrees.LowRadial
