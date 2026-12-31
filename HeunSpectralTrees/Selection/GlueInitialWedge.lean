module

public import HeunSpectralTrees.Selection.GlueRadiusBase

/-!
# The convex image of the initial logarithmic window
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open scoped Real

variable {k : ℕ} {L : ℝ} {z : ℂ}

def initialWedge (k : ℕ) : Set ℂ :=
  {w | 0 < w.im ∧ (phase (-(flatGap k)) * w).im < 0}

theorem flatGap_le_pi (hk : 2 ≤ k) : flatGap k ≤ π := by
  have hn := (show 2 ≤ (k:ℝ) by exact_mod_cast hk)
  rw [flatGap,div_le_iff₀ (by linarith : 0 < (k:ℝ))]
  exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hn Real.pi_pos.le)

theorem initialWedge_open (k : ℕ) : IsOpen (initialWedge k) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (Complex.continuous_im.comp (continuous_const.mul continuous_id))
      continuous_const)

theorem initialWedge_convex (k : ℕ) : Convex ℝ (initialWedge k) := by
  apply (convex_halfSpace_im_gt 0).inter
  intro x hx y hy a b ha hb hab
  change (phase (-flatGap k) * (a • x + b • y)).im < 0
  rw [mul_add,mul_smul_comm,mul_smul_comm]
  exact convex_halfSpace_im_lt 0 hx hy ha hb hab

theorem initialWedge_exp (hk : 2 ≤ k) (hz : z.im ∈ Ioo 0 (flatGap k)) :
    Complex.exp z ∈ initialWedge k := by
  have hb := flatGap_le_pi hk
  constructor
  · rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 (hz.2.trans_le hb))
  · rw [phase,← Complex.exp_add,Complex.exp_im]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re]
    apply Real.sin_neg_of_neg_of_neg_pi_lt <;> linarith [hz.1,hz.2]

theorem initialWedge_log (hk : 2 ≤ k) (hz : z ∈ initialWedge k) :
    (Complex.log z).im ∈ Ioo 0 (flatGap k) := by
  have hn : z ≠ 0 := fun he ↦ hz.1.ne' (congrArg Complex.im he)
  rw [Complex.log_im]
  constructor
  · exact (Complex.arg_nonneg_iff.mpr hz.1.le).lt_of_ne
      (fun he ↦ hz.1.ne' (Complex.arg_eq_zero_iff.mp he.symm).2)
  · by_contra! hh
    have h₁ := hz.2
    rw [phase,← Complex.exp_log hn,← Complex.exp_add,Complex.exp_im] at h₁
    apply h₁.not_ge
    apply mul_nonneg (Real.exp_pos _).le
    simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.log_im]
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;>
      linarith [(flatGap_bounds hk).1,Complex.arg_le_pi z]

theorem initialWedge_closure (hk : 2 ≤ k) : (0:ℂ) ∈ closure (initialWedge k) := by
  let f := onLine (flatGap k/2)
  have ht : Tendsto f atBot leftEnd := tendsto_comap_iff.mpr
    (tendsto_id.congr (fun s ↦ (onLine_parts _ _).1.symm))
  apply mem_closure_of_tendsto (exp_leftEnd.comp ht)
  apply Eventually.of_forall
  intro s
  apply initialWedge_exp hk
  change (onLine _ s).im ∈ Ioo 0 (flatGap k)
  rw [(onLine_parts _ _).2]
  exact ⟨half_pos (flatGap_bounds hk).1,half_lt_self (flatGap_bounds hk).1⟩

end HeunSpectralTrees.Selection
