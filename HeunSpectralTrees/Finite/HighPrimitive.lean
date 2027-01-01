module

public import HeunSpectralTrees.Finite.HighProfiles

@[expose] public section

/-! # The loss term and the correction as a single derivative

Adding a multiple of p to the polynomial correction accounts for the
tangent estimate and the loss at the same time.
-/

namespace HeunSpectralTrees.Finite.High

noncomputable section

def Coefficients.f₁ (c : Coefficients) :=
  quadratic ((c.a : ℝ)/1000) ((c.b : ℝ)/1000) ((c.c : ℝ)/1000)
def Coefficients.f₂ (c : Coefficients) :=
  quadratic ((c.e : ℝ)/1000) ((c.f : ℝ)/1000) ((c.g : ℝ)/1000)

namespace Datum

theorem cost_nonneg (x : Datum) : 0 ≤ x.cost := by
  have hden : 0 < 4*(x.d-x.r2) := mul_pos (by norm_num) (sub_pos.mpr x.r2_lt)
  exact add_nonneg (div_nonneg (add_nonneg (mul_nonneg x.mixed_nonneg x.V_pos.le)
    (mul_nonneg x.quad_nonneg (sq_nonneg _))) x.bounds.hY.le)
    (div_nonneg (sq_nonneg _) hden.le)

theorem loss (x : Datum) : x.F*x.Lambda =
    4/27*(x.p^2*x.u)-x.p^2*x.u^2*(1-x.u)^2 := by
  have hF : x.F = x.R*x.u := by unfold F G u; ring
  have hR : x.R*(x.p*x.t/x.D) = x.p^2 := by
    have := x.bounds.ht
    have := x.dom.hD
    unfold R
    field_simp
  calc
    _ = (x.R*(x.p*x.t/x.D))*x.u*((x.u-1/3)^2*(4/3-x.u)) := by rw [hF,Lambda]; ring
    _ = _ := by rw [hR,← loss_identity]; ring

theorem differential_bound {x : Datum} (e : x.Estimate) {a : ℝ} (ha : aLo ≤ a) :
    x.F*x.cost+a*(x.p^2*x.u^2*(1-x.u)^2) ≤
      x.F*x.poly+(4/27*a)*(x.p^2*x.u) := by
  have h1 := mul_le_mul_of_nonneg_left
    (e.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha x.lambda_nonneg)))
    x.bounds.hF.le
  have h2 := congrArg (a * ·) x.loss
  linarith only [h1,h2]

end Datum

variable {k : ℕ}

structure Dynamics (s : ℝ → Profile k) : Prop where
  dp : ∀ t, HasDerivAt (fun x => (s x).p) (-(s t).p*((s t).p-(s t).b)) t
  dH : ∀ t, HasDerivAt (fun x => (s x).H) (-(1-(s t).p)*(s t).H) t
  dR : ∀ t, HasDerivAt (fun x => (s x).R) (-((s t).p*(s t).H)) t

def correction (s : ℝ → Profile k) (c : Coefficients) :=
  phi (P k) ((c.i : ℝ)/1000) ((c.j : ℝ)/1000)
    (fun x => (s x).p) (fun x => (s x).G) (fun x => (s x).H) c.f₁ c.f₂

def primitive (s : ℝ → Profile k) (c : Coefficients) (a t : ℝ) :=
  -(correction s c t) - (4/27*a)*(s t).p

namespace Dynamics

variable {s : ℝ → Profile k} (h : Dynamics s) (r : Fin 6)
  (hr : (constants r).HasOrder k)

include h

theorem dG (t : ℝ) : HasDerivAt (fun x => (s x).G) (-(s t).F) t :=
  gProfile_derivative (h.dp t) (h.dH t) (h.dR t) (s t).hp

theorem dCorrection (t : ℝ) : HasDerivAt (correction s (constants r))
    (-((s t).F*((s t).datum r hr).poly)) t := by
  let x := s t
  let c := constants r
  have dp := h.dp t
  rw [(s t).pb_eq] at dp
  have h₁ := quadratic_derivative ((c.a:ℝ)/1000) ((c.b:ℝ)/1000) ((c.c:ℝ)/1000) x.p
  have h₂ := quadratic_derivative ((c.e:ℝ)/1000) ((c.f:ℝ)/1000) ((c.g:ℝ)/1000) x.p
  have hder := phi_derivative (P := P k) (c₆ := (c.i:ℝ)/1000) (c₇ := (c.j:ℝ)/1000)
    dp (h.dG t) (h.dH t) h₁ h₂
  have hH : x.H = x.R*x.ρ/x.p := by
    have := x.hR
    have := x.hp
    unfold Profile.ρ
    field_simp
  have hi := phi_identity (P := P k) (c₆ := (c.i:ℝ)/1000) (c₇ := (c.j:ℝ)/1000)
    (ζ := x.z) dp (h.dG t) (h.dH t) h₁ h₂ x.hR x.hp x.hu rfl rfl hH
  have hpoly : -deriv (correction s c) t/x.F = (x.datum r hr).poly := by
    rw [Datum.poly,x.datum_G,x.datum_H,x.datum_ρ,x.datum_u]
    exact hi
  have hd : HasDerivAt (correction s c) (deriv (correction s c) t) t :=
    hder.differentiableAt.hasDerivAt
  rw [div_eq_iff x.hF.ne'] at hpoly
  rw [show -((s t).F*((s t).datum r hr).poly) = deriv (correction s c) t by
    change -(x.F*(x.datum r hr).poly) = _
    linarith only [hpoly]]
  exact hd

theorem dPrimitive (a t : ℝ) : HasDerivAt (primitive s (constants r) a)
    ((s t).F*((s t).datum r hr).poly+(4/27*a)*((s t).p^2*(s t).u)) t := by
  have dp := h.dp t
  rw [(s t).pb_eq] at dp
  have hd := (h.dCorrection r hr t).neg.sub (dp.const_mul (4/27*a))
  convert hd using 1
  · rfl
  · ring

end Dynamics
end
end HeunSpectralTrees.Finite.High
