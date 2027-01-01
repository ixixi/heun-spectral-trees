module

public import HeunSpectralTrees.LowRadial.Intervals

@[expose] public section

/-! # Projecting the contour relation and evaluating the actual radial lengths -/

namespace HeunSpectralTrees.LowRadial
open HeunSpectralTrees.Finite.Low
noncomputable section

variable {k m : ℕ} {p q : ℕ → ℝ}

theorem recover_weights (hk : k = 3 ∨ k = 4) (hm : 1 ≤ m) (hm' : m ≤ k)
    (h : RayIdentity k m p q) {i : ℕ} (hi : i ≤ k+1) :
    weight k (middle k m p q) i = joined k m p q i := by
  have hc := project_contour hk _ _ _ (contour_of_rays hm hm' h)
  by_cases hz : i = 0
  · rw [hz,hc.1,join_zero hm hm']
  by_cases ht : i = k+1
  · rw [ht,hc.2,join_last hm']
  rw [weight,ite_eq_right hz,ite_eq_right ht,middle,Nat.sub_add_cancel (by omega)]

theorem initial_plus (hk : k = 3 ∨ k = 4) (hm : 1 ≤ m) (hm' : m ≤ k)
    (h : RayIdentity k m p q) {i : ℕ} (hi : i < m) :
    weight k (middle k m p q) i = p i := by
  rw [recover_weights hk hm hm' h (by omega),joined,ite_eq_left hi.le,
    ite_eq_right (by omega),add_zero]

theorem initial_minus (hk : k = 3 ∨ k = 4) (hm : 1 ≤ m) (hm' : m ≤ k)
    (h : RayIdentity k m p q) {i : ℕ} (hi : i < k+1-m) :
    weight k (middle k m p q) (k+1-i) = q i := by
  rw [recover_weights hk hm hm' h (by omega),joined,ite_eq_right (by omega),
    show k+1-(k+1-i) = i by omega,ite_eq_left hi.le,zero_add]

def actualRay (k target : ℕ) (u : ℕ → ℝ) : List ℕ → ℕ → ℤ → ℂ
  | [], _, _ => 0
  | z :: zs, r, t =>
    phase k t * u r +
      if z = target then 0 else
        actualRay k target u zs (r+1) (if z < target then t+1 else t-1)

def actualPeriods (k : ℕ) (o : Order) (p q : ℕ → ℝ) (i : ℕ) : ℂ :=
  if i < o.m then actualRay k i p o.plus 0 (-(2*i : ℤ))
  else actualRay k (i-o.m) q o.minus 0 (1-2*(i : ℤ))

theorem evalRay_actual (target : ℕ) (neg : Bool) (w u : ℕ → ℝ)
    (hu : ∀ i < m, weight k w (if neg then k+1-i else i) = u i)
    (zs : List ℕ) (r : ℕ) (t : ℤ) (hl : r + zs.length ≤ m) :
    evalRay k target neg w zs r t = actualRay k target u zs r t := by
  induction zs generalizing r t with
  | nil => rfl
  | cons z zs ih =>
    rw [List.length_cons] at hl
    rw [evalRay,actualRay]
    simp only [hu r (by omega)]
    rw [ih (r+1) _ (by omega)]

theorem periods_actual (hk : k = 3 ∨ k = 4) {o : Order} (ho : o.Legal k)
    (h : RayIdentity k o.m p q) :
    rayPeriods k o (middle k o.m p q) = actualPeriods k o p q := by
  funext i
  obtain ⟨hm,hm',hp,hq⟩ := ho
  rw [rayPeriods,actualPeriods]
  split
  · refine evalRay_actual (m := o.m) i false (middle k o.m p q) p (fun _ hi => initial_plus hk hm hm' h hi) _ _ _ ?_
    rw [hp.length_eq,List.length_range,zero_add]
  · refine evalRay_actual (m := k+1-o.m) (i-o.m) true (middle k o.m p q) q (fun _ hi => initial_minus hk hm hm' h hi) _ _ _ ?_
    rw [hq.length_eq,List.length_range,zero_add]

end
end HeunSpectralTrees.LowRadial
