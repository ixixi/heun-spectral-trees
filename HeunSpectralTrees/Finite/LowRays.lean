module

public import HeunSpectralTrees.Finite.LowForm

@[expose] public section

/-!
# Evaluating the two rays

The phase sum here is defined directly from the crossing rule. Its weights
are indexed by intervals in the contour identity, independently of the
integer-pair calculation. The two omitted endpoint weights are recovered
by the two projections of that identity.
-/

namespace HeunSpectralTrees.Finite.Low

open scoped ComplexConjugate
open Finset Real

noncomputable section

theorem phase_add (k : ℕ) (t u : ℤ) :
    phase k (t+u) = phase k t * phase k u := by
  unfold phase
  rw [Int.cast_add, add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_zero (k : ℕ) : phase k 0 = 1 := by simp [phase]

theorem phase_pi {k : ℕ} (hk : 0 < k) : phase k k = -1 := by
  have h : (k : ℝ) * (π / k) = π := mul_div_cancel₀ _ (by positivity)
  simp [phase, angle, h, Complex.exp_pi_mul_I]

theorem phase_opposite {k : ℕ} (hk : 0 < k) (t : ℤ) :
    phase k (k+t) = -phase k t := by
  rw [phase_add, phase_pi hk, neg_one_mul]

theorem phase_rev (k : ℕ) (t : ℤ) : phase k (-t) = (phase k t)⁻¹ := by
  simp only [phase, Int.cast_neg, neg_mul, Complex.ofReal_neg, Complex.exp_neg]

def sineRatio (k j : ℕ) : ℝ := Real.sin (j * angle k) / Real.sin (angle k)

/-- Projection of the positive and negative initial intervals onto the k
interior weights (the input w j is the paper's w_(j+1)). -/
def weight (k : ℕ) (w : ℕ → ℝ) (idx : ℕ) : ℝ :=
  if idx = 0 then ∑ j ∈ range k, sineRatio k j * w j
  else if idx = k+1 then ∑ j ∈ range k, sineRatio k (j+1) * w j
  else w (idx-1)

def evalRay (k target : ℕ) (negative : Bool) (w : ℕ → ℝ) :
    List ℕ → ℕ → ℤ → ℂ
  | [], _, _ => 0
  | z :: zs, r, t =>
    let idx := if negative then k+1-r else r
    phase k t * weight k w idx +
      if z = target then 0 else
        evalRay k target negative w zs (r+1) (if z < target then t+1 else t-1)

def rayPeriods (k : ℕ) (o : Order) (w : ℕ → ℝ) (i : ℕ) : ℂ :=
  if i < o.m then evalRay k i false w o.plus 0 (-(2*i : ℤ))
  else evalRay k (i-o.m) true w o.minus 0 (1-2*(i : ℤ))

def exchange (k : ℕ) (v : ℕ → ℂ) (op : Move) (i : ℕ) : ℂ :=
  let a := phase k 2
  match op with
  | .radial => v i
  | .forward h =>
    let l := adjacent k h
    if i = h then a * v l else if i = l then v h + (1-a)*v l else v i
  | .inverse h =>
    let l := adjacent k h
    if i = h then (1-a⁻¹)*v h + v l else if i = l then a⁻¹ * v h else v i

theorem eval_append (k : ℕ) (x y : Column) :
    evalColumn k (x ++ y) = evalColumn k x + evalColumn k y := by
  induction x with
  | nil => simp [evalColumn]
  | cons a l ih => simp only [List.cons_append, evalColumn, List.foldr_cons] at *
                   rw [ih, add_assoc]

theorem period_add (k : ℕ) (v u : Row) (w : ℕ → ℝ) :
    period k (fun j => v j ++ u j) w = period k v w + period k u w := by
  simp only [period, eval_append, add_mul, sum_add_distrib]

theorem eval_shift (k : ℕ) (v : Row) (t : ℤ) (j : ℕ) :
    evalColumn k (shift v t j) = phase k t * evalColumn k (v j) := by
  unfold shift
  induction v j with
  | nil => simp [evalColumn]
  | cons a l ih =>
    simp only [List.map_cons, evalColumn, List.foldr_cons] at *
    rw [ih]
    unfold evalTerm
    rw [phase_add]
    ring

theorem period_shift (k : ℕ) (v : Row) (t : ℤ) (w : ℕ → ℝ) :
    period k (shift v t) w = phase k t * period k v w := by
  simp only [period, eval_shift, Finset.mul_sum, mul_assoc]

theorem exchange_eval {k : ℕ} (hk : 0 < k) (v : ℕ → Row) (op : Move)
    (w : ℕ → ℝ) (i : ℕ) :
    period k (act k v op i) w = exchange k (fun j => period k (v j) w) op i := by
  cases op with
  | radial => rfl
  | forward h =>
    simp only [act, exchange]
    split_ifs
    · exact period_shift _ _ _ _
    · rw [period_add, period_add, period_shift, phase_opposite hk]; ring
    · rfl
  | inverse h =>
    simp only [act, exchange]
    split_ifs
    · rw [period_add, period_add, period_shift, sub_eq_add_neg, phase_opposite hk,
        phase_rev]; ring
    · rw [period_shift, phase_rev]
    · rfl

def intervalRow (k idx : ℕ) (t : ℤ) : Row := fun j =>
  if idx = 0 then [(j,t)]
  else if idx = k+1 then [(j+1,t)]
  else if idx = j+1 then [(1,t)]
  else []

theorem interval_eval {k : ℕ} (hk : k = 3 ∨ k = 4) {idx : ℕ} (h : idx ≤ k+1)
    (t : ℤ) (w : ℕ → ℝ) :
    period k (intervalRow k idx t) w = phase k t * weight k w idx := by
  by_cases h0 : idx = 0
  · simp only [period, intervalRow, weight, h0, ite_true, evalColumn, List.foldr_cons,
      List.foldr_nil, add_zero, evalTerm, sineRatio, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
    exact sum_congr rfl fun _ _ => by ring
  by_cases he : idx = k+1
  · simp only [period, intervalRow, weight, ite_eq_right h0, ite_eq_left he, evalColumn,
      List.foldr_cons, List.foldr_nil, add_zero, evalTerm, sineRatio, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
    exact sum_congr rfl fun _ _ => by ring
  simp only [period, weight, ite_eq_right h0, ite_eq_right he]
  rw [Finset.sum_eq_single_of_mem (idx-1) (Finset.mem_range.mpr (by omega))]
  · have h1 := (sin_pos hk).ne'
    simp only [intervalRow, ite_eq_right h0, ite_eq_right he, ite_eq_left (show idx = idx-1+1 by omega)]
    simp only [evalColumn, List.foldr_cons, List.foldr_nil, add_zero, evalTerm,
      Nat.cast_one, one_mul, div_self h1, Complex.ofReal_one]
  · intro j _ hj
    simp [intervalRow, h0, he, show idx ≠ j+1 by omega, evalColumn]

theorem collect_eval {k : ℕ} (hk : k = 3 ∨ k = 4) (target : ℕ) (negative : Bool)
    (w : ℕ → ℝ) (zs : List ℕ) (r : ℕ) (t : ℤ) (hlen : r+zs.length ≤ k+1) :
    period k (fun j => collect k target j negative zs r t) w =
      evalRay k target negative w zs r t := by
  induction zs generalizing r t with
  | nil => simp [period, collect, evalRay, evalColumn]
  | cons z zs ih =>
    let idx := if negative then k+1-r else r
    let t' := if z < target then t+1 else t-1
    let rest : Row := if z = target then fun _ => []
      else fun j => collect k target j negative zs (r+1) t'
    have hrow : (fun j => collect k target j negative (z::zs) r t) =
        fun j => intervalRow k idx t j ++ rest j := by
      funext j
      simp only [collect, intervalRow, idx, rest, t']
      split_ifs <;> rfl
    rw [hrow, period_add, interval_eval hk (show idx ≤ k+1 by unfold idx; split <;> omega)]
    rw [evalRay]
    congr 1
    by_cases hz : z = target
    · simp [hz, rest, period, evalColumn]
    · simp only [rest, hz, ite_false]
      exact ih _ _ (by simp only [List.length_cons] at hlen; omega)

theorem radial_eval {k : ℕ} (hk : k = 3 ∨ k = 4) {o : Order} (ho : o.Legal k)
    (i : ℕ) (w : ℕ → ℝ) :
    period k (radial k o i) w = rayPeriods k o w i := by
  obtain ⟨h1,h2,hp,hq⟩ := ho
  have h3 := hp.length_eq
  have h4 := hq.length_eq
  rw [List.length_range] at h3 h4
  unfold radial rayPeriods
  by_cases hi : i < o.m
  · simp only [ite_eq_left hi]; exact collect_eval hk _ _ _ _ _ _ (by omega)
  · simp only [ite_eq_right hi]; exact collect_eval hk _ _ _ _ _ _ (by omega)

end
end HeunSpectralTrees.Finite.Low
