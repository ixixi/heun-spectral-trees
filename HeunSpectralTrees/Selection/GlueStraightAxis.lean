module

public import HeunSpectralTrees.Selection.GlueRatioLimit
public import HeunSpectralTrees.Selection.GlueRealDrift
public import HeunSpectralTrees.Selection.GlueRadialDrift

@[expose] public section

/-! # A regular axis for the cyclic polynomial runs along a radial segment -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite

variable {X Y : Fin (k+1) → ℂ} {γ δ : Fin (k+1) → ℝ → ℂ}
    {j l : Fin (k+1)}

open HeunSpectralTrees.LowRadial HeunSpectralTrees.LowContact.Motion

variable {d : Cycle γ}

variable {u : ℝ → ℂ} {W : ℂ}

theorem axis_real_ratio (hk : 0 < k)
    (hf : RegularAxis X u (sectorTip k L)) (hc : ContinuousOn u unit)
    (hq : rootPolynomial X = Polynomial.X^(k+1) - C a)
    (hn : (rootPolynomial X).eval 0 ≠ 0) (ht : sectorTip k L ≠ 0)
    (hs : s ∈ core) : (u s / deriv u s).im = 0 := by
  apply polynomial_drift_real (k:=k) (A:=((k:ℝ)+1)/k) (B:=(axisLength k L)^k)
    (axis_ratio_zero hf hc hn ht) (by rw [hf.start,zero_div]) _ hs
  intro t h
  simpa only [tip_power hk L,neg_mul,sub_neg_eq_add,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,Complex.ofReal_pow]
    using axis_ratio_deriv hk hf h hq

theorem axis_direction_constant (hf : RegularAxis X u W)
    (hr : ∀ s ∈ core, (u s / deriv u s).im = 0) :
    ∃ c : ℂ, ∀ s ∈ core, conj (u s) / u s = c := by
  let f := fun t ↦ conj (u t) / u t
  have hd (s) (hs : s ∈ core) : HasDerivAt f 0 s := by
    have hu := (hf.reg s hs).differentiableAt.hasDerivAt
    have hv : HasDerivAt (fun t ↦ conj (u t)) (conj (deriv u s)) s :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hu
    have hh := hv.fun_div hu (hf.ne_zero hs)
    have he := Complex.conj_eq_iff_im.mpr (hr s hs)
    rw [map_div₀,div_eq_div_iff (by simp [hf.nz s hs]) (hf.nz s hs)] at he
    rw [mul_comm (conj (deriv u s)),he,sub_self,zero_div] at hh
    exact hh
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f:=f) (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv)

theorem axis_positive_factor (hf : RegularAxis X u W) (hc : ContinuousOn u unit)
    (hr : ∀ s ∈ core, (u s / deriv u s).im = 0) :
    ∃ r : ℝ → ℝ, ContinuousOn r unit ∧ (∀ s ∈ core, 0 < r s) ∧
      ∀ s ∈ core, u s = u 1 * (r s:ℂ) := by
  have h₁ : u 1 ≠ 0 := fun e ↦ one_ne_zero (hf.inj (by simp [unit]) (by simp [unit])
    (e.trans hf.start.symm))
  obtain ⟨c,he⟩ := axis_direction_constant hf hr
  have hh : ∀ s ∈ unit, conj (u s) = c * u s := by
    have hcl : closure core = unit := closure_Ioo zero_ne_one
    have ht := (show EqOn (fun s ↦ conj (u s)) (fun s ↦ c * u s) core from
      fun s hs ↦ (div_eq_iff (hf.ne_zero hs)).mp (he s hs)).of_subset_closure
      (continuous_star.comp_continuousOn hc) (continuousOn_const.mul hc)
      (show core ⊆ unit from Ioo_subset_Icc_self) (by rw [hcl])
    exact fun _ hs ↦ ht hs
  let r : ℝ → ℝ := fun s ↦ (u s/u 1).re
  have hrc : ContinuousOn r unit :=
    Complex.continuous_re.comp_continuousOn (hc.div_const _)
  have heq (s) (hs : s ∈ unit) : (r s:ℂ) = u s/u 1 := by
    apply Complex.conj_eq_iff_re.mp
    rw [map_div₀,div_eq_div_iff (by simp [h₁]) h₁,hh s hs,hh 1 (by simp [unit])]
    ring
  have hmul (s) (hs : s ∈ unit) : u s = u 1 * (r s:ℂ) := by
    rw [heq s hs,mul_div_cancel₀ _ h₁]
  refine ⟨r,hrc,?_,fun s hs ↦ hmul s (mem_Icc_of_Ioo hs)⟩
  intro s hs
  by_contra! hn
  have hv : r 1 = 1 := by simp [r,div_self h₁]
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hs.2.le
    (hrc.mono (Icc_subset_Icc_left hs.1.le)) ⟨hn,show 0 ≤ r 1 by rw [hv];norm_num⟩
  have hu : t ∈ unit := ⟨hs.1.le.trans ht.1,ht.2⟩
  have hz := hf.inj hu (show (0:ℝ) ∈ unit by simp [unit])
    (show u t = u 0 by rw [hf.start,hmul t hu,ht',Complex.ofReal_zero,mul_zero])
  exact (hs.1.trans_le ht.1).ne hz.symm

end HeunSpectralTrees.Selection
