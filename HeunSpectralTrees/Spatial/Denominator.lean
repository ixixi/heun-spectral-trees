module

public import HeunSpectralTrees.Finite.HighProfiles

@[expose] public section

/-! # Replacing the spatial denominator by a function of the tail

Write t = 1 − R/N and T = min(R,Pt). The two branches of T satisfy the
single identity T(R+t−min(R,1)) = Rt. The profile gives h(R+t−G) ≤ Rt.
Subtract after cross multiplication to compare the two quotients.
-/

namespace HeunSpectralTrees.Spatial

open HeunSpectralTrees.Finite.High

noncomputable section

def tailScale (k : ℕ) (R : ℝ) := 1 - R * invN k

def tent (k : ℕ) (R : ℝ) := min R (P k * tailScale k R)

def qStar (k : ℕ) (e R : ℝ) :=
  B + J*R*(R - tent k R/2) + e * min R 1

def density (k : ℕ) (e R : ℝ) := tent k R / qStar k e R

def mass {k : ℕ} (x : Profile k) := x.p * x.H

variable {k : ℕ}

theorem tent_delta (hk : 5 ≤ k) (R : ℝ) :
    P k * tailScale k R - R = P k * (1-R) := by
  obtain ⟨_,_,_,hP⟩ := range_order hk
  change (1-invN k)*P k = 1 at hP
  unfold tailScale
  linear_combination R * hP

theorem tent_left (hk : 5 ≤ k) {R : ℝ} (hr : R ≤ 1) : tent k R = R := by
  have hp : 0 ≤ P k := by unfold P; positivity
  exact min_eq_left (sub_nonneg.mp ((tent_delta hk R).symm ▸
    (mul_nonneg hp (sub_nonneg.mpr hr)) : 0 ≤ P k * tailScale k R - R))

theorem tent_right (hk : 5 ≤ k) {R : ℝ} (hr : 1 ≤ R) :
    tent k R = P k * tailScale k R := by
  have hp : 0 ≤ P k := by unfold P; positivity
  apply min_eq_right
  rw [← sub_nonpos, tent_delta hk]
  exact mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hr)

theorem tent_identity (hk : 5 ≤ k) (R : ℝ) :
    tent k R * (R + tailScale k R - min R 1) = R * tailScale k R := by
  rcases le_total R 1 with hr|hr
  · rw [tent_left hk hr, min_eq_left hr]
    ring
  · rw [tent_right hk hr, min_eq_right hr]
    linear_combination tailScale k R * tent_delta hk R

theorem qStar_lower (k : ℕ) {e R : ℝ} (he : 0 ≤ e) (hr : 0 ≤ R) :
    B ≤ qStar k e R := by
  have ht : tent k R ≤ R := min_le_left _ _
  have hj : 0 ≤ J := by unfold J; norm_num
  have h₁ := mul_nonneg (mul_nonneg hj hr) (show 0 ≤ R - tent k R/2 by linarith)
  have h₂ := mul_nonneg he (le_min hr (by norm_num : (0:ℝ) ≤ 1))
  unfold qStar
  linarith

theorem qStar_pos (k : ℕ) {e R : ℝ} (he : 0 ≤ e) (hr : 0 ≤ R) :
    0 < qStar k e R :=
  lt_of_lt_of_le (by unfold B; norm_num) (qStar_lower k he hr)

theorem mass_le (x : Profile k) : mass x ≤ tent k x.R := by
  refine le_min ((div_le_one x.hR).mp x.hhi) ?_
  have ht : x.H ≤ tailScale k x.R := by unfold tailScale; linarith [x.hD]
  exact mul_le_mul x.hp' ht x.hH.le (x.hp.trans_le x.hp').le

theorem mass_identity (x : Profile k) :
    mass x * (x.R + tailScale k x.R - x.G) ≤ x.R * tailScale k x.R := by
  have ht : x.H ≤ tailScale k x.R := by unfold tailScale; linarith [x.hD]
  have hr := (div_le_one x.hR).mp x.hhi
  have he : mass x * (x.R + tailScale k x.R - x.G) =
      mass x * tailScale k x.R + (x.R - mass x)*x.H := by
    have := x.hp
    unfold mass Profile.G
    field_simp
    ring
  rw [he]
  have h := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hr)
  unfold mass
  linarith

theorem tent_cost (hk : 5 ≤ k) {e R : ℝ} (he : e ≤ 1) (hr : 0 ≤ R)
    (ht : 0 ≤ tent k R) :
    e * (R * tailScale k R) ≤ (B + J*R^2) * tent k R := by
  have hi : 0 ≤ invN k := (range_order hk).1.le
  have hs : tailScale k R ≤ 1 := sub_le_self _ (mul_nonneg hr hi)
  have h0 : 0 ≤ tailScale k R := by
    have hp : 0 < P k := by
      have hk' : (0:ℝ) < k := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 5) hk
      unfold P
      positivity
    exact nonneg_of_mul_nonneg_right (le_trans ht (min_le_right _ _)) hp
  refine le_trans (mul_le_of_le_one_left (mul_nonneg hr h0) he) ?_
  rw [← tent_identity hk, mul_comm (tent k R)]
  apply mul_le_mul_of_nonneg_right _ ht
  unfold B J
  rcases le_total R 1 with h|h
  · rw [min_eq_left h]; nlinarith [sq_nonneg R]
  · rw [min_eq_right h]; nlinarith [sq_nonneg (R-1)]

theorem compare_cost {h T R t G m e A : ℝ} (hh : 0 < h) (hT : h ≤ T)
    (hg : 0 ≤ G) (he : 0 ≤ e) (hl : h * (R + t - G) ≤ R*t)
    (hr : T * (R + t - m) = R*t) (ha : e * (R*t) ≤ A*T) :
    h * (A + e*m) ≤ T * (A + e*G) := by
  have ht := hh.trans_le hT
  have h₁ : h*T*(m-G) ≤ R*t*(T-h) := by
    linear_combination T * hl - h * hr
  have h₂ := mul_le_mul_of_nonneg_left h₁ he
  have h₃ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hT)
  have h₄ : 0 ≤ e*T*G := mul_nonneg (mul_nonneg he ht.le) hg
  apply le_of_mul_le_mul_left _ ht
  have h₅ := mul_le_mul_of_nonneg_left hT h₄
  linear_combination h₂ + h₃ + h₅

/-- The full comparison at the actual values of a profile. -/
theorem density_bound (x : Profile k) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2) :
    mass x / spatialDenom x.R x.ρ d x.G ≤ density k (d/2) x.R := by
  have hm : 0 < mass x := mul_pos x.hp x.hH
  have he : 0 ≤ d/2 := by positivity
  have hQ := qStar_pos k he x.hR.le
  have hS := (spatialDenom_bounds (ν := 1) (ρ := x.ρ) (R := x.R) x.hhi hd x.hG.le le_rfl).1
  have hc := compare_cost hm (mass_le x) x.hG.le he (mass_identity x)
    (tent_identity x.hk x.R) (tent_cost x.hk (by linarith) x.hR.le (hm.le.trans (mass_le x)))
  unfold density
  rw [div_le_div_iff₀ hS hQ]
  have hρ : x.R * x.ρ = mass x := by
    unfold Profile.ρ mass
    exact mul_div_cancel₀ _ x.hR.ne'
  unfold qStar spatialDenom
  linear_combination hc + (J*x.R*tent k x.R/2) * hρ

end
end HeunSpectralTrees.Spatial
