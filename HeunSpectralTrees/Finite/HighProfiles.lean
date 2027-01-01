module

public import HeunSpectralTrees.Finite.BoxPlan
public import HeunSpectralTrees.Finite.HighDerivative
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! # From the integrated profile to the four independent variables

Here H denotes the normalized profile. The differential comparisons for
the tail enter through the bounds on p H / R. No hypothesis is imposed
on the four ratios computed from the profile.
-/

namespace HeunSpectralTrees.Finite.High

structure Profile (k : ℕ) where
  p : ℝ
  b : ℝ
  H : ℝ
  R : ℝ
  hk : 5 ≤ k
  hb : 0 < b
  hbp : b < p
  hp' : p ≤ P k
  hH : 0 < H
  hR : 0 < R
  hD : H+R*invN k ≤ 1
  hlo : 1-b ≤ p*H/R
  hhi : p*H/R ≤ 1

noncomputable section

namespace Profile

variable {k : ℕ} (x : Profile k)

def ρ := x.p*x.H/x.R
def D := x.H+x.R*invN k
def u := (x.p-x.b)/x.p
def F := x.R*x.u
def G := x.H-x.R*(1-x.p)/x.p
def z := x.G/x.R
def v := x.F/x.G

theorem hp : 0 < x.p := x.hb.trans x.hbp

theorem hρ : 0 < x.ρ := div_pos (mul_pos x.hp x.hH) x.hR

theorem hu : 0 < x.u := div_pos (sub_pos.mpr x.hbp) x.hp

theorem hF : 0 < x.F := mul_pos x.hR x.hu

theorem G_identity : x.G = x.R*(x.ρ-(1-x.p))/x.p := by
  have := x.hp
  have := x.hR
  unfold G ρ
  field_simp

theorem F_le_G : x.F ≤ x.G := by
  rw [x.G_identity,F,u,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by unfold ρ; linarith [x.hlo]) x.hR.le) x.hp.le

theorem hG : 0 < x.G := x.hF.trans_le x.F_le_G

theorem G_le_R : x.G ≤ x.R := by
  rw [x.G_identity,div_le_iff₀ x.hp]
  exact mul_le_mul_of_nonneg_left (by unfold ρ; linarith [x.hhi]) x.hR.le

theorem G_le_D : x.G ≤ x.D := by
  obtain ⟨_,hi',_,hP⟩ := range_order x.hk
  have hP' : (1-invN k)*x.p ≤ 1 :=
    (mul_le_mul_of_nonneg_left x.hp' (sub_nonneg.mpr hi')).trans hP.le
  have hy : -(invN k) ≤ (1-x.p)/x.p := by rw [le_div_iff₀ x.hp]; linarith
  have h := mul_le_mul_of_nonneg_left hy x.hR.le
  unfold G D
  rw [mul_div_assoc]
  linarith

theorem ρ_identity : 1-x.p+x.p*x.z = x.ρ := by
  have := x.hp
  have := x.hR
  unfold z G ρ
  field_simp
  ring

theorem u_identity : x.z*x.v = x.u := by
  have := x.hG
  have := x.hR
  unfold z v F
  field_simp

theorem domain : Domain k x.p x.z x.D x.v :=
  ⟨x.hk,x.hp,x.hp',div_pos x.hG x.hR,(div_le_one x.hR).mpr x.G_le_R,
    x.hG.trans_le x.G_le_D,x.hD,div_pos x.hF x.hG,(div_le_one x.hG).mpr x.F_le_G,
    by rw [x.ρ_identity]; exact x.hρ.le⟩

def datum (r : Fin 6) (hr : (constants r).HasOrder k) : Datum :=
  ⟨k,x.p,x.z,x.D,x.v,r,x.domain,hr⟩

variable (r : Fin 6) (hr : (constants r).HasOrder k)

theorem datum_ρ : (x.datum r hr).ρ = x.ρ := x.ρ_identity
theorem datum_u : (x.datum r hr).u = x.u := x.u_identity

theorem datum_R : (x.datum r hr).R = x.R := by
  have ht := (x.datum r hr).bounds.ht
  rw [Datum.R,div_eq_iff ht.ne',Datum.t,x.datum_ρ]
  change x.D*x.p = x.R*(x.ρ+x.p*invN k)
  have := x.hR
  unfold D ρ
  field_simp

theorem datum_H : (x.datum r hr).H = x.H := by
  have ht := (x.datum r hr).bounds.ht
  rw [Datum.H,div_eq_iff ht.ne',Datum.t,x.datum_ρ]
  change x.D*x.ρ = x.H*(x.ρ+x.p*invN k)
  have := x.hR
  unfold D ρ
  field_simp

theorem datum_G : (x.datum r hr).G = x.G := by
  rw [Datum.G,x.datum_R]
  exact mul_div_cancel₀ _ x.hR.ne'

theorem datum_F : (x.datum r hr).F = x.F := by
  rw [Datum.F,x.datum_G]
  exact mul_div_cancel₀ _ x.hG.ne'

theorem datum_b : (x.datum r hr).b = x.b := by
  rw [Datum.b,x.datum_u]
  change x.p*(1-(x.p-x.b)/x.p) = x.b
  have := x.hp
  field_simp
  ring

theorem pb_eq : -x.p*(x.p-x.b) = -x.p^2*x.u := by
  have := x.hp
  unfold u
  field_simp

theorem bound_of_verified (h : Verified r (constants r).initial) :
    (x.datum r hr).Estimate := h (x.datum r hr) rfl (x.datum r hr).in_initial

end Profile

def gProfile (p H R : ℝ → ℝ) (x : ℝ) : ℝ := H x-R x*(1-p x)/p x

theorem gProfile_derivative {p H R : ℝ → ℝ} {x b : ℝ}
    (hp : HasDerivAt p (-(p x)*(p x-b)) x)
    (hH : HasDerivAt H (-(1-p x)*H x) x)
    (hR : HasDerivAt R (-(p x*H x)) x) (h : 0 < p x) :
    HasDerivAt (gProfile p H R) (-(R x*((p x-b)/p x))) x := by
  have e := hH.sub ((hR.fun_mul (hp.const_sub 1)).fun_div hp h.ne')
  convert e using 1
  · rfl
  · field_simp
    ring

end
end HeunSpectralTrees.Finite.High
