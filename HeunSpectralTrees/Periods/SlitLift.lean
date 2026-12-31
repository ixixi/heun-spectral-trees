module

public import HeunSpectralTrees.Periods.SlitPeriod
public import HeunSpectralTrees.Periods.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The translated radial integral as a relative period on the cover -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set Complex
open scoped Topology

variable {k : ℕ} {t c : ℂ} {x : ℝ}

def slitZ (k : ℕ) (c t : ℂ) (v : ℝ) := ((1-(v:ℂ)^k)/(t-c))⁻¹+c

def slitY (A : Operator k) (c t : ℂ) (v : ℝ) :=
  ((v:ℂ)/slitFactor k ((A.translate c).Q k).roots (t-c,v)) * ((1-(v:ℂ)^k)/(t-c))

theorem slit_inv_ne (hk : 0 < k) (hx : x ∈ Ioo (0:ℝ) 1) : 1-(x:ℂ)^k ≠ 0 :=
  sub_ne_zero.mpr fun h => (ne_of_lt (norm_parameter_lt hk hx)) (by rw [← h,norm_one])

theorem slit_cover (A : Operator k)
    (h : slitChart ((A.translate c).Q k).roots (t-c))
    (hx : x ∈ Ioo (0:ℝ) 1) :
    t = slitZ k c t x - (A.Q k).eval (slitZ k c t x) * slitY A c t x ^ k := by
  let Q := (A.translate c).Q k
  let G := slitFactor k Q.roots (t-c,x)
  let w := (1-(x:ℂ)^k)/(t-c)
  have hg : G ≠ 0 := (slit_factor_regular k h (Ioo_subset_Icc_self hx)).2
  have hp : G^k = Q.reverse.eval w := by
    rw [show G = radialProduct k Q.roots w from rfl,radialProduct_pow A.pos,
      ← (IsAlgClosed.splits Q).eq_prod_roots_of_monic (A.translate c).monic]
  have he : (t-c)*w = 1-((x:ℂ)/G)^k * Q.reverse.eval w := by
    rw [div_pow,← hp,div_mul_cancel₀ _ (pow_ne_zero _ hg)]
    exact mul_div_cancel₀ _ h.1
  have hf := (band_to_cover (A.translate c).degree_top
    (div_ne_zero (slit_inv_ne A.pos hx) h.1) he).1
  change t-c = w⁻¹ - (taylor c (A.Q k)).eval w⁻¹ * slitY A c t x ^ k at hf
  rw [taylor_eval] at hf
  change t = w⁻¹+c - (A.Q k).eval (w⁻¹+c) * slitY A c t x ^ k
  rw [← sub_add_eq_add_sub,← hf,sub_add_cancel]

theorem slit_path_derivative (hk : 0 < k) (hn : t-c ≠ 0) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (slitZ k c t)
      ((k:ℂ)*(x:ℂ)^(k-1)*(t-c)/(1-(x:ℂ)^k)^2) x := by
  have h := slit_inv_ne hk hx
  have ha := (((((hasDerivAt_id' (x:ℂ)).fun_pow k).const_sub 1).div_const (t-c)).inv
    (div_ne_zero h hn)).add_const c
  apply ha.comp_ofReal.congr_deriv
  field_simp

theorem slit_pullback (A : Operator k)
    (h : slitChart ((A.translate c).Q k).roots (t-c))
    (hx : x ∈ Ioo (0:ℝ) 1) :
    etaDensity k t (slitZ k c t) (slitY A c t) x =
      slitDensity k ((A.translate c).Q k).roots (t-c,x) ∧
    slitY A c t x * deriv (slitZ k c t) x =
      k * (x:ℂ)^k / (1-(x:ℂ)^k) / slitFactor k ((A.translate c).Q k).roots (t-c,x) := by
  have h₀ := h.1
  have hg := (slit_factor_regular k h (Ioo_subset_Icc_self hx)).2
  have hu := slit_inv_ne A.pos hx
  have hk : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.pos.ne'
  have hh := ofReal_ne_zero.mpr hx.1.ne'
  have hxk : (x:ℂ)^(k-1)*x = (x:ℂ)^k := by rw [← pow_succ,Nat.sub_add_cancel A.pos]
  have hz : slitZ k c t x - t = (t-c)*(x:ℂ)^k / (1-(x:ℂ)^k) := by
    rw [slitZ,inv_div]
    field_simp
    ring
  rw [etaDensity,hz,(slit_path_derivative A.pos h₀ hx).deriv,slitY,slitDensity]
  constructor
  · field_simp
    linear_combination hxk
  field_simp
  simpa only [mul_comm] using hxk

end HeunSpectralTrees.Periods
