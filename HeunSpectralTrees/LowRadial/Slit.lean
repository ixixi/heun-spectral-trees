module

public import HeunSpectralTrees.LowRadial.Angular
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-! # A holomorphic kernel for the open radial segments -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
open scoped Real
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

theorem tube_open (k : ℕ) : IsOpen (tube k) := by
  change IsOpen {P : Fin (k+1) → ℂ | ∀ i, gap P i ∈ Ioo 0 π}
  rw [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_Ioo.preimage
  unfold gap
  fun_prop

theorem ordered_exp_ne (hQ : Q ∈ tube k) {i j : Fin (k+1)} (h : j ≠ i) (x : ℝ) :
    exp (Q i - Q j) ≠ exp (x:ℂ) := by
  have hb := (tube_good hQ).bounds
  have lt (p q : Fin (k+1)) (hpq : p < q) := strict_step hb (hQ p).1 hpq
  have le (p q : Fin (k+1)) : (Q p).im < (Q q).im + 2*π :=
    (before_end hb (hQ p).1).trans_le (add_le_add_left (lifts_mono hb (Fin.zero_le q)) _)
  rcases lt_or_gt_of_ne h with hh|hh
  · apply Ne.symm
    apply exp_ne_lift <;> rw [sub_im,ofReal_im] <;> linarith [lt _ _ hh,le i j]
  · apply exp_ne_lift <;> rw [sub_im,ofReal_im] <;> linarith [lt _ _ hh,le j i]

theorem cut_slit (hQ : Q ∈ tube k) {i j : Fin (k+1)} (h : j ≠ i) {t : ℝ}
    (ht : 0 ≤ t) : 1 - (t:ℂ)*exp (Q i - Q j) ∈ slitPlane := by
  by_cases hz : t = 0
  · simp [hz,slitPlane]
  let z := exp (Q i-Q j)
  change 0 < (1-(t:ℂ)*z).re ∨ (1-(t:ℂ)*z).im ≠ 0
  simp only [sub_re,sub_im,one_im,one_re,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero,zero_sub,neg_ne_zero]
  by_contra! he
  have hi := (mul_eq_zero.mp he.2).resolve_left hz
  have hr : 0 < z.re := by
    by_contra! e
    linarith [mul_nonpos_of_nonneg_of_nonpos ht e]
  have h1 : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hi]
  apply ordered_exp_ne hQ h (Real.log z.re)
  rw [← ofReal_exp,Real.exp_log hr]
  exact h1

def regularPart (i : Fin (k+1)) (z : (Fin (k+1) → ℂ) × ℂ) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, (1-z.2*exp (z.1 i-z.1 j))^(-((k:ℂ)⁻¹))

theorem regular_analytic (i : Fin (k+1)) (hQ : Q ∈ tube k) {t : ℝ} (ht : 0 ≤ t) :
    AnalyticAt ℂ (regularPart i) (Q,(t:ℂ)) := by
  have hv (j : Fin (k+1)) : AnalyticAt ℂ
      (fun z : (Fin (k+1) → ℂ) × ℂ => z.1 j) (Q,(t:ℂ)) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k+1) => ℂ) j).analyticAt _).comp
      analyticAt_fst
  unfold regularPart
  apply Finset.analyticAt_fun_prod
  intro j hj
  exact (analyticAt_const.sub (analyticAt_snd.mul ((hv i).sub (hv j)).cexp')).cpow
    analyticAt_const (cut_slit hQ (Finset.mem_erase.mp hj).1 ht)

end
end HeunSpectralTrees.LowRadial
