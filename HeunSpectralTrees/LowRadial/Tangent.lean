module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Quadratic normal displacement near a smooth contact -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section

variable {γ : ℝ → ℂ} {t : ℝ} {c n p : ℂ}

theorem support_tangent (ht : t ∈ Ioo (0:ℝ) 1) (hd : DifferentiableAt ℝ γ t)
    (hm : ∀ s ∈ Icc (0:ℝ) 1, ‖γ s - c‖ ≤ ‖γ t - c‖) :
    ⟪γ t-c,deriv γ t⟫ = 0 := by
  have h : IsLocalMax (fun s => ‖γ s - c‖^2) t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using
      pow_le_pow_left₀ (norm_nonneg _) (hm s hs) 2
  have he := h.hasDerivAt_eq_zero (hd.hasDerivAt.sub_const c).norm_sq
  simpa using he

theorem normal_quadratic (ha : AnalyticAt ℝ γ t) (hd : deriv γ t ≠ 0)
    (ht : ⟪n,deriv γ t⟫ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 t, |⟪n,γ t - γ s⟫| ≤ C * ‖γ t - γ s‖^2 := by
  obtain ⟨p,hp⟩ := ha
  let u := dslope γ t
  let v := dslope u t
  have hu : ContinuousAt u t := hp.has_fpower_series_dslope_fslope.continuousAt
  have hv : ContinuousAt v t :=
    hp.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope.continuousAt
  have hut : u t = deriv γ t := dslope_same γ t
  have hn : ‖u t‖ ≠ 0 := norm_ne_zero_iff.mpr (hut ▸ hd)
  let f (s : ℝ) := |⟪n,v s⟫| / ‖u s‖^2
  have hf : ContinuousAt f t :=
    (continuousAt_const.inner (𝕜 := ℝ) hv).abs.div (hu.norm.pow 2) (pow_ne_zero _ hn)
  refine ⟨f t + 1,by unfold f; positivity,?_⟩
  filter_upwards [hf.eventually (gt_mem_nhds (lt_add_one _)),hu.norm.eventually_ne hn] with s hs hs'
  have he := (div_le_iff₀ (sq_pos_of_ne_zero hs')).mp (show f s ≤ f t + 1 from hs.le)
  have hi : ⟪n,u s⟫ = (s-t)*⟪n,v s⟫ := by
    rw [← real_inner_smul_right,show (s-t) • v s = u s-u t from sub_smul_dslope _ _ _,
      inner_sub_right,hut,ht,sub_zero]
  rw [← neg_sub (γ s) (γ t),inner_neg_right,abs_neg,norm_neg,
    ← sub_smul_dslope γ,real_inner_smul_right,hi,abs_mul,abs_mul,norm_smul,
    Real.norm_eq_abs,mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg |s-t|)]

end
end HeunSpectralTrees.LowRadial
