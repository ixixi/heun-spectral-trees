module

public import HeunSpectralTrees.Finite.BoxOrder
public import HeunSpectralTrees.Finite.HighReduce
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! # Pointwise statement of the four-variable estimate

A point contains its order, the four independent real variables,
and the matching row. All other quantities are functions of these.
-/

namespace HeunSpectralTrees.Finite.High

structure Datum where
  k : ℕ
  p : ℝ
  z : ℝ
  D : ℝ
  v : ℝ
  row : Fin 6
  dom : Domain k p z D v
  valid : (constants row).HasOrder k

noncomputable section

def hatπ : ℝ := 3141593/1000000
def aLo : ℝ := B*C^2*(46766/100000)

namespace Datum

variable (x : Datum)

def c := constants x.row
def d : ℝ := x.c.d / (1000 : ℝ)
def y := 1-x.p
def r := P x.k-x.p
def ρ := 1-x.p+x.p*x.z
def t := x.ρ+x.p*invN x.k
def R := x.D*x.p/x.t
def G := x.R*x.z
def H := x.D*x.ρ/x.t
def u := x.z*x.v
def F := x.G*x.v
def b := x.p*(1-x.u)
def g := 1-x.ρ/2
def Y := denom x.R x.ρ x.d x.G x.v
def W := 1526/1000*x.p*x.D
def V := min (1450/1000 : ℝ) (max 1 (2*Real.pi/((x.k : ℝ)*x.p)))
def U := if x.p ≤ 1050/1000 ∧ x.c.U = 837 then 823/1000 else (x.c.U : ℝ)/1000
def L := hatπ*x.b*x.U
def M := C*(1-x.u)*x.t
def Lstar := max (x.L+785/1000*x.M) (2/3*x.L+1092/1000*x.M)
def Lambda := x.p*x.t/x.D*(x.u-1/3)^2*(4/3-x.u)
def r2 := r₂ x.R x.ρ x.d x.G x.v x.b x.F
def cost := r₀ x.b x.F x.V x.W x.Y +
  (r₁ x.b x.F x.V x.W x.Y x.R x.Lstar)^2/(4*(x.d-x.r2))

def f₁ := (x.c.a : ℝ)/1000+(x.c.b : ℝ)/1000*x.p+(x.c.c : ℝ)/1000*x.p^2
def f₂ := (x.c.e : ℝ)/1000+(x.c.f : ℝ)/1000*x.p+(x.c.g : ℝ)/1000*x.p^2
def f₁' := (x.c.b : ℝ)/1000+2*((x.c.c : ℝ)/1000)*x.p
def f₂' := (x.c.f : ℝ)/1000+2*((x.c.g : ℝ)/1000)*x.p
def poly := polynomial (P x.k) x.p x.G x.H ((x.c.i : ℝ)/1000) ((x.c.j : ℝ)/1000)
  x.f₁ x.f₂ x.f₁' x.f₂' x.ρ x.z x.u

def Estimate : Prop := x.r2 < x.d ∧ x.cost ≤ x.poly+aLo*x.Lambda

structure Bounds : Prop where
  hd : 33/20 ≤ x.d
  hρ : 0 ≤ x.ρ
  hρ' : x.ρ ≤ 1
  hr : 0 ≤ x.r
  ht : 0 < x.t
  hti : invN x.k ≤ x.t
  hR : 0 < x.R
  hG : 0 < x.G
  hGD : x.G ≤ x.D
  hH : 0 ≤ x.H
  hH' : x.H ≤ 1
  hu : 0 < x.u
  hu' : x.u ≤ 1
  hF : 0 < x.F
  hF' : x.F ≤ 1
  hb : 0 ≤ x.b
  hb' : x.b ≤ 6/5
  hY : 0 < x.Y
  hg : 1/2 ≤ x.g

theorem bounds : Bounds x := by
  have e := x.dom
  obtain ⟨hi,hi',hP,hκ⟩ := range_order e.hk
  obtain ⟨hρ',hti,hR,hG,hGD,hF,hFG,hH,hH',hb,hb'⟩ :=
    recover_bounds hi hi' hP hκ e.hp e.hp' e.hz e.hz' e.hD e.hD' e.hv e.hv' e.hρ
  have hd : 33/20 ≤ x.d := (Coefficients.constants_bounds x.row).1
  exact ⟨hd,e.hρ,hρ',sub_nonneg.mpr e.hp',hi.trans_le hti,hti,hR,hG,hGD,hH,hH',
    mul_pos e.hz e.hv,(mul_le_of_le_one_right e.hz.le e.hv').trans e.hz',hF,
    hFG.trans (hGD.trans e.hD'),hb,hb',denom_pos hρ' (by linarith : 0 ≤ x.d) hG.le e.hv',
    by unfold g ρ; linarith⟩

theorem r2_lt : x.r2 < x.d := by
  have h := x.bounds
  exact r₂_strict h.hρ' h.hd h.hG.le x.dom.hv' h.hb h.hb' h.hF'

theorem lambda_nonneg : 0 ≤ x.Lambda := by
  have h := x.bounds
  exact mul_nonneg
    (mul_nonneg (div_nonneg (mul_nonneg x.dom.hp.le h.ht.le) x.dom.hD.le) (sq_nonneg _))
    (by linarith [h.hu'])

end Datum
end
end HeunSpectralTrees.Finite.High
