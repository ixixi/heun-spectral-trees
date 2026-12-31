module
public import HeunSpectralTrees.LowContact.Inset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! # A uniform product estimate for edges with simple endpoint singularities -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set Metric
open scoped Classical

def distances (R : Finset ℂ) (z : ℂ) := ∏ P ∈ R, ‖z-P‖

def vanish (p q P : ℂ) (t : ℝ) :=
  (if p=P then t else 1)*(if q=P then 1-t else 1)

variable {R : Finset ℂ} {s : Set ℂ} {w z p q P : ℂ} {r t : ℝ}

theorem vanish_nonneg (p q P : ℂ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ vanish p q P t := by
  unfold vanish
  exact mul_nonneg (ite_nonneg ht.1 zero_le_one) (ite_nonneg (sub_nonneg.mpr ht.2) zero_le_one)

theorem vanish_product (R : Finset ℂ) (p q : ℂ) (ht : t ∈ Icc (0:ℝ) 1) :
    t*(1-t) ≤ ∏ P ∈ R, vanish p q P t := by
  unfold vanish
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq R p (fun _ => t),
    Finset.prod_ite_eq R q (fun _ => 1-t)]
  exact mul_le_mul (by split <;> linarith [ht.2]) (by split <;> linarith [ht.1])
    (sub_nonneg.mpr ht.2) (ite_nonneg ht.1 zero_le_one)

theorem edge_lower (hpq : p ≠ q) (hP : ∀ t ∈ Ioo (0:ℝ) 1, side p q t ≠ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0:ℝ) 1, δ*vanish p q P t ≤ ‖side p q t-P‖ := by
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  by_cases hp : p=P
  · subst P
    refine ⟨_,h,fun t ht => ?_⟩
    rw [show side p q t-p=t*(q-p) by unfold side;ring,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    simp [vanish,hpq.symm,mul_comm]
  by_cases hq : q=P
  · subst P
    refine ⟨_,h,fun t ht => ?_⟩
    rw [show side p q t-q=(↑(1-t):ℂ)*(p-q) by unfold side;push_cast;ring,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),norm_sub_rev p q]
    simp [vanish,hpq,mul_comm]
  have hc : ContinuousOn (fun t : ℝ => ‖side p q t-P‖) (Icc 0 1) := by
    unfold side
    fun_prop
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  have hn : side p q t ≠ P := by
    rcases ht.1.eq_or_lt with e|h₁
    · rw [← e];simpa [side] using hp
    rcases ht.2.eq_or_lt with e|h₂
    · rw [e];simpa [side] using hq
    exact hP t ⟨h₁,h₂⟩
  refine ⟨_,norm_pos_iff.mpr (sub_ne_zero.mpr hn),fun y hy => ?_⟩
  simpa [vanish,hp,hq] using hm hy

theorem uniform_lower (hs : Convex ℝ s) (hw : w ∈ interior s) (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) (hR : ∀ P ∈ R, P ∉ interior s)
    (hedge : ∀ t ∈ Ioo (0:ℝ) 1, side p q t ∉ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ t ∈ Icc (0:ℝ) 1,
      δ*(t*(1-t)) ≤ distances R (inside w r (side p q t)) := by
  have aux : ∀ P ∈ R, ∃ d : ℝ, 0 < d ∧ ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ t ∈ Icc (0:ℝ) 1,
      d*vanish p q P t ≤ ‖inside w r (side p q t)-P‖ := by
    intro P hP
    obtain ⟨a,ha,ha'⟩ := edge_lower hpq (P := P) (fun t ht e => hedge t ht (e.symm ▸ hP))
    obtain ⟨K,hK,hK'⟩ := distance_ratio hs hw (hR P hP)
    refine ⟨a/K,div_pos ha hK,fun r hr t ht => ?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ hK,mul_comm _ K]
    exact (ha' t ht).trans (hK' _ (side_mem hs hp hq ht) r hr)
  choose! d hd hd' using aux
  refine ⟨∏ P ∈ R, d P,Finset.prod_pos hd,fun r hr t ht => ?_⟩
  apply (mul_le_mul_of_nonneg_left (vanish_product R p q ht) (Finset.prod_pos hd).le).trans
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun P hP => mul_nonneg (hd P hP).le (vanish_nonneg _ _ _ ht))
    (fun P hP => hd' P hP r hr t ht)

end HeunSpectralTrees.LowContact
