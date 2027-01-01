module

public import HeunSpectralTrees.Spatial.Mixture
public import HeunSpectralTrees.Spatial.ProfileTail
public import HeunSpectralTrees.Spatial.Sector

@[expose] public section

/-! # An antitone sector weight is a mixture of initial segments -/

namespace HeunSpectralTrees.Spatial

open Set MeasureTheory Filter Topology
open HeunSpectralTrees.Finite.High

noncomputable section

variable {k : ℕ}

theorem tail_of_deriv {a q : ℝ → ℝ} {u : ℝ}
    (hd : ∀ t, HasDerivAt a (-q t) t) (hq : ∀ t, 0 ≤ q t)
    (h₁ : Tendsto a atBot (𝓝 u)) (h₂ : Tendsto a atTop (𝓝 0)) :
    IsTail a := by
  have hd' (t : ℝ) : HasDerivAt (fun x => -a x) (q t) t := by
    simpa only [neg_neg] using! (hd t).neg
  have hi := (nonneg_primitive hd' hq h₁.neg h₂.neg).1
  refine ⟨q,hi,hq,fun x => ?_⟩
  rw [integral_Ici_eq_integral_Ioi,integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hd' t) hi.integrableOn h₂.neg]
  simp

namespace Choice

variable (x : Sectors k) (z : Choice k)

theorem factor_bounded : Bounded (z.factor x) := by
  have hc : Continuous (z.factor x) :=
    (continuous_const.mul (x.A_cont z.j)).div_const _
  refine ⟨hc.measurable,z.l/x.m z.j,fun t => ?_⟩
  have h := z.hl
  have hA := x.hA z.j t
  have hm := x.m_pos z.j
  unfold factor
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right h (x.hA' z.j t).le) hm.le

theorem factor_tail : IsTail (z.factor x) := by
  let q := fun t => z.l*((k:ℝ)*(1-x.A z.j t)*x.A z.j t*x.p t/x.u z.j t)/x.m z.j
  have hd (t : ℝ) : HasDerivAt (z.factor x) (-q t) t := by
    convert ((Phase.dA x z.j t).const_mul z.l).div_const (x.m z.j) using 1 <;> try rfl
    unfold q
    ring
  have hq (t : ℝ) : 0 ≤ q t := by
    have h := z.hl
    have ha := x.hA z.j t
    have hu := x.u_pos z.j t
    have hp := x.hp t
    have hm := x.m_pos z.j
    have h' := sub_pos.mpr (x.hA' z.j t)
    unfold q
    positivity
  refine tail_of_deriv hd hq (((x.A_bot z.j).const_mul z.l).div_const (x.m z.j)) ?_
  simpa only [mul_zero, zero_div] using!
    ((x.A_top z.j).const_mul z.l).div_const (x.m z.j)

theorem factor_mixture : Mixture (baseMass x.mass) (z.factor x) := by
  refine ⟨z.factor_bounded x,z.factor_tail x,?_⟩
  have he (t : ℝ) : baseMass x.mass t * z.factor x t =
      z.l * x.weight z.j t / ((k:ℝ)+1) := by
    unfold baseMass factor Sectors.weight
    ring
  simp only [he]
  rw [integral_div,integral_const_mul,x.weight_mass,mul_div_cancel_right₀ _ (by positivity)]
  exact z.hl'

end Choice
end
end HeunSpectralTrees.Spatial
