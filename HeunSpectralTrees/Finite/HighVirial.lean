module

public import HeunSpectralTrees.Finite.HighFinal

@[expose] public section

/-! # The combined area and weighted-energy correction

The derivative of -d G A + (J/2) R² (|m|² - A) retains both
integrations by parts. Here m₂ = |m|² and q = Re(conj m * m').
-/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {s : ℝ → Profile k} {r : Fin 6}

def multiplier (r : Fin 6) := ((constants r).d:ℝ)/1000

def virial (s : ℝ → Profile k) (r : Fin 6) (A m₂ : ℝ → ℝ) (x : ℝ) :=
  -multiplier r*((s x).G*A x) + J/2*((s x).R^2*(m₂ x-A x))

def dVirial (s : ℝ → Profile k) (r : Fin 6) (A E m₂ q : ℝ → ℝ) (x : ℝ) :=
  multiplier r*((s x).F*A x + 2*(s x).G*E x) +
    J*((s x).R^2*(q x+E x)-(s x).R*((s x).p*(s x).H)*(m₂ x-A x))

theorem virial_derivative (h : Dynamics s) (r : Fin 6) {A m₂ : ℝ → ℝ} (E q : ℝ → ℝ)
    {x : ℝ} (hA : HasDerivAt A (-2*E x) x) (hm : HasDerivAt m₂ (2*q x) x) :
    HasDerivAt (virial s r A m₂) (dVirial s r A E m₂ q x) x := by
  have h1 := ((h.dG x).fun_mul hA).const_mul (-multiplier r)
  have h2 := (((h.dR x).pow 2).fun_mul (hm.sub hA)).const_mul (J/2)
  convert h1.add h2 using 1
  · rfl
  · unfold dVirial
    simp only [Pi.pow_apply,Pi.sub_apply]
    ring

theorem virial_bot (e : Ends s) (r : Fin 6) {A m₂ : ℝ → ℝ}
    (hA : Tendsto A atBot (𝓝 1)) (hm : Tendsto m₂ atBot (𝓝 1)) :
    Tendsto (virial s r A m₂) atBot (𝓝 (-multiplier r)) := by
  unfold virial
  simpa only [mul_one,sub_self,mul_zero,add_zero] using ((e.G_bot.mul hA).const_mul (-multiplier r)).add
    (((e.RBot.pow 2).mul (hm.sub hA)).const_mul (J/2))

theorem virial_top (e : Ends s) (r : Fin 6) {A m₂ : ℝ → ℝ} {u v : ℝ}
    (hA : Tendsto A atTop (𝓝 u)) (hm : Tendsto m₂ atTop (𝓝 v)) :
    Tendsto (virial s r A m₂) atTop (𝓝 0) := by
  unfold virial
  simpa only [zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using ((e.G_top.mul hA).const_mul (-multiplier r)).add
    (((e.RTop.pow 2).mul (hm.sub hA)).const_mul (J/2))

def spatialTerm (s : ℝ → Profile k) (r : Fin 6) (W : ℝ → ℝ) (x : ℝ) :=
  W x^2/(4*spatialDenom (s x).R (s x).ρ (multiplier r) (s x).G)

def size (A E : ℝ → ℝ) (x : ℝ) := Real.sqrt (A x+3/2*E x)

def basic (s : ℝ → Profile k) (r : Fin 6) (hr : (constants r).HasOrder k)
    (A E W : ℝ → ℝ) (x : ℝ) :=
  (s x).F*((s x).datum r hr).Lstar*size A E x +
  (W x+C*(s x).F*(s x).b*((s x).datum r hr).V)*Real.sqrt (E x)

theorem square_profile (y : Profile k) (hr : (constants r).HasOrder k)
    {T W t : ℝ} (hT : 0 ≤ T) (hW : W ≤ (y.datum r hr).W) :
    y.F*((y.datum r hr).Lstar*T-multiplier r*T^2)+
      (W+C*y.F*y.b*((y.datum r hr).V+J*y.R*T))*t-
      denom y.R y.ρ (multiplier r) y.G y.v*t^2 ≤
    W^2/(4*spatialDenom y.R y.ρ (multiplier r) y.G) + y.F*(y.datum r hr).cost := by
  let z := y.datum r hr
  have e := z.bounds
  have h := reduce_integrand (L := z.Lstar) (s := t) hT e.hR.le e.hρ' e.hd e.hG.le
    z.dom.hv' e.hb e.hb' e.hF.le e.hF' z.V_pos.le hW
  change z.F*(z.Lstar*T-z.d*T^2)+(W+C*z.F*z.b*(z.V+J*z.R*T))*t-z.Y*t^2 ≤
      W^2/(4*spatialDenom z.R z.ρ z.d z.G)+z.F*z.cost at h
  unfold Datum.Y z at h
  rw [y.datum_R,y.datum_ρ,y.datum_G,y.datum_F,y.datum_b] at h
  exact h

end
end HeunSpectralTrees.Finite.High
