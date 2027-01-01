module

public import HeunSpectralTrees.Spatial.Loss
public import HeunSpectralTrees.Spatial.Weights
public import HeunSpectralTrees.Spatial.Cutoffs
public import HeunSpectralTrees.Finite.HighWeights
public import HeunSpectralTrees.Finite.HighSectorEnds
public import HeunSpectralTrees.Phase.Cap

@[expose] public section

/-! # The two bounds on the weight of an actual sector -/

namespace HeunSpectralTrees.Spatial

open HeunSpectralTrees.Finite.High
open MeasureTheory

noncomputable section

variable {k : ℕ}

/-- One of the two scaled, normalized sector averages. -/
structure Choice (k : ℕ) where
  j : Fin (k+1)
  l : ℝ
  hl : 0 ≤ l
  hl' : l ≤ 1

namespace Choice

variable (x : Sectors k) (z : Choice k)

def factor (t : ℝ) := z.l * x.A z.j t / x.m z.j
def amount (t : ℝ) := z.l * x.weight z.j t

theorem amount_eq (t : ℝ) : z.amount x t = x.mass.h t * z.factor x t := by
  unfold amount Sectors.weight factor
  ring

theorem amount_weight (t : ℝ) :
    z.amount x t = weight (x.mass.profile t) (x.A z.j t) (x.m z.j) z.l := rfl

theorem amount_nonneg (t : ℝ) : 0 ≤ z.amount x t :=
  weight_nonneg (x.mass.profile t) (x.hA z.j t).le (x.m_pos z.j) z.hl

theorem amount_cap (t : ℝ) :
    z.amount x t ≤ x.p t * (x.mass.profile t).D := by
  rw [z.amount_weight]
  refine weight_cap (x.hA z.j t).le (x.m_pos z.j) z.hl'
    (x.A_lt_u z.j t).le ?_
  change x.u z.j t * (1 - x.mass.R t * (1 / ((k:ℝ)+1))) ≤ _
  simpa only [← mul_div_assoc, mul_one] using x.mass_lower z.j t

theorem amount_small (t : ℝ) : z.amount x t ≤ x.p t*x.A z.j t / x.u z.j t :=
  weight_small (x := x.mass.profile t) (x.hA z.j t).le (x.m_pos z.j) z.hl'
    (x.u_pos z.j t) (x.mass_lower_H z.j t)

theorem amount_cont : Continuous (z.amount x) :=
  continuous_const.mul ((x.density_cont z.j).div_const _)

def loss (t : ℝ) := (z.amount x t)^2*(1-x.u z.j t)/x.p t

theorem loss_nonneg (t : ℝ) : 0 ≤ z.loss x t :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (x.u_lt_one z.j t).le)) (x.hp t).le

theorem loss_bound :
    Integrable (z.loss x) ∧ (∫ t, z.loss x t) ≤ (645/1000)/(k:ℝ)^2 := by
  refine loss_integral x.hkR (x.hA z.j) (x.hA' z.j) x.hp (x.u_pos z.j)
    (fun t => (x.u_lt_one z.j t).le) (z.amount_nonneg x) (z.amount_small x)
    (Phase.cap_inverse x z.j) (Phase.dA x z.j) ?_
  have hu : Continuous (x.u z.j) :=
    continuous_iff_continuousAt.mpr fun t => (x.du z.j t).continuousAt
  have hp : Continuous x.p :=
    continuous_iff_continuousAt.mpr fun t => (x.mass.dp t).continuousAt
  exact (((z.amount_cont x).pow 2).mul (continuous_const.sub hu) |>.div hp
    (fun t => (x.hp t).ne')).aestronglyMeasurable

end Choice

def lossCost (k : ℕ) := 2*Real.pi^2/(3*k*B)

theorem lossCost_nonneg (k : ℕ) : 0 ≤ lossCost k := by
  unfold lossCost B
  positivity

theorem lossCost_shift (hk : 5 ≤ k) :
    lossCost k * ((645/1000)/(k:ℝ)^2+(645/1000)/(k:ℝ)^2) ≤ shift k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 5) hk)
  have hπ : Real.pi^2 ≤ 987/100 := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  unfold shift lossCost B
  field_simp
  linarith

theorem shift_bound (x : Sectors k) (a b : Choice k) :
    Integrable (fun t => lossCost k * (a.loss x t+b.loss x t)) ∧
    (∫ t, lossCost k * (a.loss x t+b.loss x t)) ≤ shift k := by
  obtain ⟨hi,ha⟩ := a.loss_bound x
  obtain ⟨hj,hb⟩ := b.loss_bound x
  refine ⟨(hi.add hj).const_mul _,?_⟩
  rw [integral_const_mul,integral_add hi hj]
  exact (mul_le_mul_of_nonneg_left (add_le_add ha hb) (lossCost_nonneg k)).trans
    (lossCost_shift x.hk)

end
end HeunSpectralTrees.Spatial
