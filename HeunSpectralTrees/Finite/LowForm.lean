module

public import HeunSpectralTrees.Finite.LowEnumeration
public import HeunSpectralTrees.Finite.LowSigns
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

/-!
# From ordered coefficients to adjacent periods

No certificate data enter the argument except the output of the
enumeration. The weight variables are arbitrary positive real numbers.
-/

namespace HeunSpectralTrees.Finite.Low

open scoped ComplexConjugate
open Finset

noncomputable section

def phase (k : ℕ) (t : ℤ) : ℂ :=
  Complex.exp (((t : ℝ) * angle k : ℝ) * Complex.I)

def evalTerm (k : ℕ) (x : Term) : ℂ :=
  ((Real.sin ((x.1 : ℝ) * angle k) / Real.sin (angle k) : ℝ) : ℂ) * phase k x.2

def evalColumn (k : ℕ) (v : Column) : ℂ :=
  v.foldr (fun x s => evalTerm k x + s) 0

def period (k : ℕ) (v : Row) (w : ℕ → ℝ) : ℂ :=
  ∑ j ∈ range k, evalColumn k (v j) * w j

theorem eval_atom {k : ℕ} (hk : k = 3 ∨ k = 4) (x y : Term) :
    val (atom k x y) * Real.sin (angle k) =
      -(conj (evalTerm k x) * evalTerm k y).im := by
  unfold atom
  rw [val_mul, mul_assoc, sine_spec hk, val_mul, sine_ratio hk, sine_ratio hk]
  simp only [evalTerm, phase, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Int.cast_natCast, Int.cast_sub, sub_mul, Real.sin_sub]
  ring

theorem eval_cross {k : ℕ} (hk : k = 3 ∨ k = 4) (v w : Column) :
    val (cross k v w) * Real.sin (angle k) =
      -(conj (evalColumn k v) * evalColumn k w).im := by
  have inner (x : Term) (l : Column) (a : RootPair) :
      val (l.foldr (fun y t => add (atom k x y) t) a) * Real.sin (angle k) =
        -(conj (evalTerm k x) * evalColumn k l).im + val a * Real.sin (angle k) := by
    induction l with
    | nil => simp [evalColumn]
    | cons z zs ih =>
      rw [List.foldr_cons, val_add, add_mul, eval_atom hk, ih]
      change _ = -(conj (evalTerm k x) * (evalTerm k z + evalColumn k zs)).im + _
      rw [mul_add, Complex.add_im]
      ring
  induction v with
  | nil => simp [cross, val, evalColumn]
  | cons x xs ih =>
    change val (w.foldr (fun y t => add (atom k x y) t) (cross k xs w)) * _ =
      -(conj (evalTerm k x + evalColumn k xs) * evalColumn k w).im
    rw [inner, ih, map_add, add_mul, Complex.add_im, neg_add]

theorem eval_H {k : ℕ} (hk : k = 3 ∨ k = 4) (v b : Row) (j l : ℕ) :
    val (H k v b j l) * Real.sin (angle k) =
      -(conj (evalColumn k (v j)) * evalColumn k (b l) +
        conj (evalColumn k (v l)) * evalColumn k (b j)).im := by
  rw [H, val_add, add_mul, eval_cross hk, eval_cross hk, Complex.add_im, neg_add]

theorem quadratic_identity {k : ℕ} (hk : k = 3 ∨ k = 4) (v b : Row) (w : ℕ → ℝ) :
    -(conj (period k v w) * period k b w).im =
      (∑ j ∈ range k, ∑ l ∈ range k, val (H k v b j l) * w j * w l) *
        Real.sin (angle k) / 2 := by
  let f (j l : ℕ) := (conj (evalColumn k (v j)) * evalColumn k (b l)).im * w j * w l
  have expand : (conj (period k v w) * period k b w).im =
      ∑ j ∈ range k, ∑ l ∈ range k, f j l := by
    simp only [period, map_sum]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, Complex.im_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    simp only [f, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hx (j l : ℕ) :
      val (H k v b j l) * w j * w l * Real.sin (angle k) = -f j l + -f l j := by
    rw [show val (H k v b j l) * w j * w l * Real.sin (angle k) =
      val (H k v b j l) * Real.sin (angle k) * w j * w l by ring,
      eval_H hk, Complex.add_im]
    unfold f
    ring
  rw [expand]
  simp only [Finset.sum_mul, hx, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [show (∑ j ∈ range k, ∑ l ∈ range k, f l j) =
    ∑ j ∈ range k, ∑ l ∈ range k, f j l from Finset.sum_comm]
  ring

theorem strict_of_coefficients {k : ℕ} (hk : k = 3 ∨ k = 4) (v b : Row)
    (hn : ∀ j < k, ∀ l < k, 0 ≤ val (H k v b j l))
    (hp : ∃ j < k, ∃ l < k, 0 < val (H k v b j l))
    (w : ℕ → ℝ) (hw : ∀ j < k, 0 < w j) :
    (conj (period k v w) * period k b w).im < 0 := by
  rw [← neg_pos, quadratic_identity hk]
  apply div_pos (mul_pos _ (sin_pos hk)) (by norm_num)
  have hnn (j : ℕ) (hj : j ∈ range k) (l : ℕ) (hl : l ∈ range k) :
      0 ≤ val (H k v b j l) * w j * w l := by
    rw [mem_range] at hj hl
    exact mul_nonneg (mul_nonneg (hn j hj l hl) (hw j hj).le) (hw l hl).le
  obtain ⟨j,hj,l,hl,he⟩ := hp
  refine Finset.sum_pos' (fun i hi => Finset.sum_nonneg (hnn i hi)) ⟨j, mem_range.mpr hj, ?_⟩
  refine Finset.sum_pos' (hnn j (mem_range.mpr hj)) ⟨l, mem_range.mpr hl, ?_⟩
  exact mul_pos (mul_pos he (hw j hj)) (hw l hl)

theorem all_coefficients {k : ℕ} (ht : (audit k (orders k)).strict = true)
    {o : Order} (ho : o.Legal k) {op : Move} (hop : op.Legal k)
    {i : ℕ} (hi : i < k+1) :
    let v := act k (radial k o) op
    let M := H k (v i) (v (adjacent k i))
    (∀ j < k, ∀ l < k, 0 ≤ val (M j l)) ∧ (∃ j < k, ∃ l < k, 0 < val (M j l)) := by
  obtain ⟨hn,j,hj,l,hl,he⟩ := form_strict ht ho hop hi
  exact ⟨fun j hj l hl => le_of_not_gt (fun h => hn j hj l hl ((sign_spec _).1.mpr h)),
    j,hj,l,hl,(sign_spec _).2.mp he⟩

theorem sign_zero (x : RootPair) : sign x = .eq ↔ val x = 0 := by
  obtain ⟨h₁,h₂⟩ := sign_spec x
  cases h : sign x <;> rw [h] at h₁ h₂ <;> simp at h₁ h₂ ⊢ <;> linarith

def coefficient (k : ℕ) (v b : Row) (j l : ℕ) : ℝ :=
  -(conj (evalColumn k (v j)) * evalColumn k (b l) +
    conj (evalColumn k (v l)) * evalColumn k (b j)).im / Real.sin (angle k)

theorem val_H {k : ℕ} (hk : k = 3 ∨ k = 4) (v b : Row) (j l : ℕ) :
    val (H k v b j l) = coefficient k v b j l :=
  (eq_div_iff (sin_pos hk).ne').mpr (eval_H hk v b j l)

noncomputable def realSign (x : ℝ) : Ordering :=
  if x < 0 then .lt else if 0 < x then .gt else .eq

theorem real_sign_matrix {k : ℕ} (hk : k = 3 ∨ k = 4) (v b : Row) :
    signs k v b = (List.range k).flatMap fun j =>
      (List.range k).map fun l => realSign (coefficient k v b j l) := by
  have he (j l : ℕ) : realSign (coefficient k v b j l) = sign (H k v b j l) := by
    rw [← val_H hk]
    cases h : sign (H k v b j l) with
    | lt => simp [realSign, (sign_spec _).1.mp h]
    | eq => simp [realSign, (sign_zero _).mp h]
    | gt =>
      have hp := (sign_spec _).2.mp h
      simp [realSign, hp, not_lt.mpr hp.le]
  simp only [signs, he]

end
end HeunSpectralTrees.Finite.Low
