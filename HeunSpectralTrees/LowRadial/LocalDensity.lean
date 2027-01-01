module

public import HeunSpectralTrees.LowRadial.Eta
public import HeunSpectralTrees.LowRadial.PowerKernel
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

/-! # Real power majorants for the finitely many moving factors -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {x y A : ℝ} {m j : Fin (k+1)}

theorem exp_distance (z : ℂ) : |z.re| ≤ Real.exp |z.re| * ‖1-exp z‖ := by
  have h1 := norm_sub_norm_le (1:ℂ) (exp z)
  have h2 := norm_sub_norm_le (exp z) (1:ℂ)
  rw [norm_one,norm_exp] at h1
  rw [norm_one,norm_exp,norm_sub_rev] at h2
  rcases le_total 0 z.re with h|h
  · rw [abs_of_nonneg h]
    exact (show z.re ≤ ‖1-exp z‖ by linarith [Real.add_one_le_exp z.re]).trans
      (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr h))
  · rw [abs_of_nonpos h]
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    rw [mul_sub,mul_one,← Real.exp_add,neg_add_cancel,Real.exp_zero]
    linarith [Real.add_one_le_exp (-z.re)]

def localTerm (k : ℕ) (r x : ℝ) :=
  Real.exp |x-r| ^ ((k:ℝ)⁻¹) * |x-r| ^ (-((k:ℝ)⁻¹))

theorem localTerm_bound (Q : Fin (k+1) → ℂ) (m j : Fin (k+1)) (y : ℝ)
    (he : x ≠ (Q j).re) :
    ‖factor Q m j ((x:ℂ)+(y:ℂ)*I)‖ ≤ localTerm k (Q j).re x := by
  have hd := exp_distance ((x:ℂ)+(y:ℂ)*I-Q j)
  simp only [sub_re,add_re,mul_I_re,ofReal_re,ofReal_im,neg_zero,add_zero] at hd
  have h := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr he)) hd
    (show -((k:ℝ)⁻¹) ≤ 0 by exact neg_nonpos.mpr (by positivity))
  rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _),Real.rpow_neg (Real.exp_pos _).le,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos (Real.exp_pos _) _)] at h
  rwa [factor_norm,localTerm]

theorem integrable_power_kernel {a b r d : ℝ} (ha : -1 < a) (hb : b ≤ r) (hd : r ≤ d) :
    IntegrableOn (powerKernel a r) (Icc b d) := by
  have hl : IntervalIntegrable (fun t => (r-t)^a) volume b r := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' ha (a := r-b) (b := 0)).comp_sub_left r
  have hr : IntervalIntegrable (fun t => (t-r)^a) volume r d := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' ha (a := 0) (b := d-r)).comp_sub_right r
  have hl' : IntervalIntegrable (powerKernel a r) volume b r := by
    apply hl.congr_uIoo
    intro t ht
    rw [uIoo_of_le hb] at ht
    simp only [powerKernel,abs_sub_comm t r,abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
  have hr' : IntervalIntegrable (powerKernel a r) volume r d := by
    apply hr.congr_uIoo
    intro t ht
    rw [uIoo_of_le hd] at ht
    simp only [powerKernel,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (hb.trans hd)).mp (hl'.trans hr')

theorem integrable_localTerm (hk : 1 < k) {b r d : ℝ} (hb : b ≤ r) (hd : r ≤ d) :
    IntegrableOn (localTerm k r) (Icc b d) := by
  have ha : -1 < -((k:ℝ)⁻¹) := neg_lt_neg (inv_lt_one_of_one_lt₀ (by exact_mod_cast hk))
  have hc : Continuous (fun x => Real.exp |x-r| ^ ((k:ℝ)⁻¹)) := by fun_prop (disch := positivity)
  exact IntegrableOn.continuousOn_mul hc.continuousOn (integrable_power_kernel ha hb hd)
    isCompact_Icc

theorem except_one (hQ : Good Q) (m : Fin (k+1)) (z : ℂ) :
    ∃ i, ∀ j, j ≠ i → 1-exp (z-Q j) ≠ 0 := by
  have he (j : Fin (k+1)) (h : 1-exp (z-Q j) = 0) : exp (Q j) = exp z := by
    rw [sub_eq_zero,exp_sub] at h
    simpa using (eq_div_iff (exp_ne_zero _)).mp h
  by_cases h : ∃ i, 1-exp (z-Q i) = 0
  · obtain ⟨i,hi⟩ := h
    exact ⟨i,fun j hj h' => hj (hQ.distinct ((he j h').trans (he _ hi).symm))⟩
  exact ⟨m,fun j _ h' => h ⟨j,h'⟩⟩

theorem local_product (hQ : Good Q) (m : Fin (k+1)) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (-A) A, ∀ y ∈ sector Q m,
      ∃ i, ‖∏ j ∈ Finset.univ.erase i, factor Q m j ((x:ℂ)+(y:ℂ)*I)‖ ≤ C := by
  let F := fun (_ : Unit) (p : ℝ × ℝ) (j : Fin (k+1)) =>
    factor Q m j ((p.1:ℂ)+(p.2:ℂ)*I)
  have hc : IsCompact (Icc (-A) A ×ˢ sector Q m) := isCompact_Icc.prod isCompact_Icc
  have hh : ∀ p ∈ Icc (-A) A ×ˢ sector Q m, ∃ i, ∀ j, j ≠ i →
      ContinuousAt (fun w : Unit × ℝ × ℝ => F w.1 w.2 j) ((),p) := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    obtain ⟨i,hi⟩ := except_one hQ m ((x:ℂ)+(y:ℂ)*I)
    refine ⟨i,fun j hj => ?_⟩
    have he : ((x:ℂ)+(y:ℂ)*I).im ∈ sector Q m := by simpa using hy
    exact (factor_continuous hQ he (hi j hj)).comp_of_eq
      (f := fun w : Unit × ℝ × ℝ => (w.2.1:ℂ)+(w.2.2:ℂ)*I) (by fun_prop) rfl
  obtain ⟨C,hC,h⟩ := single_exception hc F hh
  exact ⟨C,hC,fun x hx y hy => h.self_of_nhds (x,y) ⟨hx,hy⟩⟩

end
end HeunSpectralTrees.LowRadial
