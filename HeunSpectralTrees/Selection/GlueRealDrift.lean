module

public import HeunSpectralTrees.Selection.GlueRotation

@[expose] public section

/-! # Reality for a polynomial differential equation with initial value zero -/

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

theorem power_imaginary_bound (R : ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → |(z^k).im| ≤ C * |z.im| := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨R^k + A*R,fun z hz ↦ ?_⟩
    rw [pow_succ,Complex.mul_im,add_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ : |(z^k).re| ≤ R^k := (Complex.abs_re_le_norm _).trans
      ((norm_pow z k).trans_le (pow_le_pow_left₀ (norm_nonneg _) hz k))
    have h₂ := (Complex.abs_re_le_norm z).trans hz
    have h₃ := hA z hz
    have h₄ := mul_le_mul h₃ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₃)
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
      (h₄.trans_eq (by ring))

theorem polynomial_drift_real {p : ℝ → ℂ} {A B : ℝ}
    (hp : Tendsto p (𝓝[>] 0) (𝓝 0)) (h₀ : p 0 = 0)
    (hd : ∀ t ∈ core, HasDerivAt p ((A:ℂ) * (1 + (B:ℂ) * (p t)^k)) t)
    (hs : s ∈ core) : (p s).im = 0 := by
  have hc : ContinuousOn p (Icc 0 s) := by
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · subst t
      have hh : ContinuousWithinAt p (Ioi 0) 0 := by rw [ContinuousWithinAt,h₀]; exact hp
      exact (continuousWithinAt_Ioi_iff_Ici.mp hh).mono Icc_subset_Ici_self
    exact (hd t ⟨e,ht.2.trans_lt hs.2⟩).continuousAt.continuousWithinAt
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨C,hC⟩ := power_imaginary_bound R k
  let f (t : ℝ) := (p t).im
  let g (t : ℝ) := ((A:ℂ) * (1 + (B:ℂ) * (p t)^k)).im
  let K := |A| * |B| * C
  have hr : ∀ᶠ a : ℝ in 𝓝[>] 0, ‖f s‖ ≤ ‖f a‖ * Real.exp (K * (s-a)) := by
    filter_upwards [Ioo_mem_nhdsGT hs.1] with a ha
    have hv (t) (ht : t ∈ Ico a s) : HasDerivAt f (g t) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
        (hd _ ⟨ha.1.trans_le ht.1,ht.2.trans hs.2⟩)
    have hb (t) (ht : t ∈ Ico a s) : ‖g t‖ ≤ K * ‖f t‖ + 0 := by
      have hh := hC (p t) (hR t ⟨ha.1.le.trans ht.1,ht.2.le⟩)
      simp only [Real.norm_eq_abs,g,f,K,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.add_im,Complex.one_im,zero_mul,zero_add,add_zero,abs_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
        (abs_nonneg _)).trans_eq (by ring)
    have hf : ContinuousOn f (Icc a s) := Complex.continuous_im.comp_continuousOn
      (hc.mono (Icc_subset_Icc_left ha.1.le))
    simpa only [gronwallBound_ε0] using norm_le_gronwallBound_of_norm_deriv_right_le hf
      (fun t ht ↦ (hv t ht).hasDerivWithinAt) le_rfl hb s (right_mem_Icc.mpr ha.2.le)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := Complex.continuous_im.continuousAt.tendsto.comp hp
  have hl := ht.norm.mul ((tendsto_const_nhds (x:=K)).mul
    ((tendsto_const_nhds (x:=s)).sub (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Ioi 0) tendsto_id))).rexp
  exact norm_le_zero_iff.mp (by simpa only [norm_zero,zero_mul] using ge_of_tendsto hl hr :
    ‖f s‖ ≤ 0)

end HeunSpectralTrees.Selection
