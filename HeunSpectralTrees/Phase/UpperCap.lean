module

public import HeunSpectralTrees.Phase.Cap

@[expose] public section

/-! Rational majorants for the two elementary functions in the mass cap. -/

namespace HeunSpectralTrees.Phase
open Real Set

noncomputable section

def major (x : ℝ) := 2*x/(2-x)+x^3/(6*(2-x)*(1-x))

theorem major_log {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) : -log (1-u) ≤ major u := by
  let f := fun x : ℝ => major x + log (1-x)
  have hd : ∀ x ∈ Icc (0:ℝ) u, HasDerivAt f (x^4/(6*(2-x)^2*(1-x)^2)) x := by
    intro x hx
    have h₁ : 0 < 1-x := by linarith [hx.2]
    have h₂ : 0 < 2-x := by linarith [hx.2]
    have h := hasDerivAt_id' x
    have hp := (h.const_mul (2:ℝ)).fun_div (h.const_sub 2) h₂.ne'
    have hq := (h.fun_pow 3).fun_div (((h.const_sub 2).const_mul 6).fun_mul (h.const_sub 1))
      (by positivity)
    convert (hp.fun_add hq).fun_add ((h.const_sub 1).log h₁.ne') using 1
    · rfl
    norm_num
    field_simp
    ring
  have hm : MonotoneOn f (Icc (0:ℝ) u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x^4/(6*(2-x)^2*(1-x)^2))
      (convex_Icc ..) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun _ _ => by positivity)
  have hh := hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  have hz : f 0 = 0 := by norm_num [f,major]
  rw [hz] at hh
  unfold f at hh
  linarith

def exp6 (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720

theorem exp6_le {x : ℝ} (hx : 0 ≤ x) : exp6 x ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h

theorem capV_order {k m : ℕ} (h : k ≤ m) {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    capV m w ≤ capV k w := by
  rw [capV,capV,exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h)
    (sub_nonneg.mpr ((one_lt_div hw).mpr hw').le)

theorem capT_major {k m : ℕ} {w v t : ℝ} (hk : 0 < k) (h : k ≤ m)
    (hw : 0 < w) (hw' : w < 1) (hv : 0 < v) (hv' : v < 1)
    (hp : 1 ≤ v*exp6 ((k:ℝ)*(1/w-1))) (ht : v/w + major v/k/((k:ℝ)+1) ≤ t) :
    capT m w ≤ t := by
  have he := exp6_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
    (sub_nonneg.mpr ((one_lt_div hw).mpr hw').le))
  have hv₀ : capV k w ≤ v := by
    rw [capV,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    exact hp.trans (mul_le_mul_of_nonneg_left he hv.le)
  have hmv := (capV_order h hw hw').trans hv₀
  have hl₀ : 0 ≤ -log (1-capV m w) := neg_nonneg.mpr (log_nonpos
    (sub_nonneg.mpr (hmv.trans hv'.le)) (sub_le_self _ (exp_pos _).le))
  have hl : -log (1-capV m w) ≤ major v :=
    (neg_le_neg (log_le_log (sub_pos.mpr hv') (sub_le_sub_left hmv 1))).trans (major_log hv.le hv')
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast h
  rw [capT,ite_eq_left hw',capL]
  refine (min_le_right ..).trans (le_trans ?_ ht)
  exact add_le_add (div_le_div_of_nonneg_right hmv hw.le)
    (div_le_div₀ (div_nonneg (hl₀.trans hl) hk'.le)
      (div_le_div₀ (hl₀.trans hl) hl hk' hkm) (by positivity) (by linarith))

end
end HeunSpectralTrees.Phase
