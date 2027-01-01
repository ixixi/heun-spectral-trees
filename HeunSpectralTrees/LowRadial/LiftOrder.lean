module

public import HeunSpectralTrees.LowRadial.Reindex
public import HeunSpectralTrees.LowRadial.HalfAngle

@[expose] public section

/-! # Starting a new turn at an arbitrary marked ray -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
open scoped Real
noncomputable section

variable {k m : ℕ} {Q : Fin (k+1) → ℂ} {s r p : Fin (k+1)}

def wrap (s r : Fin (k+1)) : Prop := k+1 ≤ s.val + r.val

instance decWrap (s r : Fin (k+1)) : Decidable (wrap s r) := by unfold wrap; infer_instance

def lifted (Q : Fin (k+1) → ℂ) (s r : Fin (k+1)) :=
  (Q (s+r)).im + if wrap s r then 2*π else 0

theorem no_wrap (h : ¬ wrap s r) : (s+r).val = s.val + r.val :=
  (Fin.val_add _ _).trans (Nat.mod_eq_of_lt (not_le.mp h))

theorem do_wrap (h : wrap s r) : (s+r).val = s.val+r.val-(k+1) := by
  rw [Fin.val_add,Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]

theorem lift_bounds (hQ : Good Q) (s r : Fin (k+1)) :
    lifted Q s r ∈ Icc (Q s).im ((Q s).im + 2*π) := by
  have h (p q : Fin (k+1)) : (Q p).im ≤ (Q q).im + 2*π :=
    ((lifts_mono hQ.bounds p.le_last).trans (full_turn hQ.bounds)).trans
      (add_le_add_left (lifts_mono hQ.bounds (Fin.zero_le q)) _)
  unfold lifted
  split_ifs with e
  · exact ⟨h _ _,add_le_add_left (lifts_mono hQ.bounds (show s+r ≤ s by
      rw [Fin.le_def,do_wrap e];omega)) _⟩
  · rw [add_zero]
    exact ⟨lifts_mono hQ.bounds (show s ≤ s+r by rw [Fin.le_def,no_wrap e];omega),h _ _⟩

theorem lift_mono (hQ : Good Q) (s : Fin (k+1)) : Monotone (lifted Q s) := by
  intro p r h
  unfold lifted
  split_ifs with e f f
  · exact add_le_add_left (lifts_mono hQ.bounds (show s+p ≤ s+r by
      rw [Fin.le_def,do_wrap e,do_wrap f];omega)) _
  · unfold wrap at *
    omega
  · rw [add_zero]
    exact ((lifts_mono hQ.bounds (s+p).le_last).trans (full_turn hQ.bounds)).trans
      (add_le_add_left (lifts_mono hQ.bounds (Fin.zero_le _)) _)
  · rw [add_zero,add_zero]
    exact lifts_mono hQ.bounds (show s+p ≤ s+r by rw [Fin.le_def,no_wrap e,no_wrap f];omega)

theorem lift_exp (Q : Fin (k+1) → ℂ) (s r : Fin (k+1)) :
    exp ((lifted Q s r:ℂ)*I) = exp ((Q (s+r)).im*I) := by
  unfold lifted
  split_ifs
  · rw [ofReal_add,ofReal_mul,ofReal_ofNat,add_mul,exp_periodic]
  · rw [add_zero]

theorem rays_lift {b : ℂ} (hr : Rays Q s m b) (r : Fin (k+1)) :
    exp ((lifted Q s r:ℂ)*I) = b * (if r.val < m then 1 else -1) := by
  rw [lift_exp]
  apply mul_left_cancel₀ (show (Real.exp (Q (s+r)).re : ℂ) ≠ 0 by
    exact_mod_cast (Real.exp_pos _).ne')
  rw [ofReal_exp,← exp_add,re_add_im,hr,ofReal_exp]
  ring

theorem angle_eq {x y : ℝ} (h : exp ((x:ℂ)*I) = exp ((y:ℂ)*I))
    (h1 : x < y+2*π) (h2 : y < x+2*π) : x = y := by
  rcases lt_trichotomy x y with e|e|e
  · exact (exp_ne_lift (by simpa using e) (by simpa using h2) h).elim
  · exact e
  · exact (exp_ne_lift (by simpa using e) (by simpa using h1) h.symm).elim

theorem rays_angles {b : ℂ} (hQ : Good Q) (hm : 1 ≤ m) (hm' : m ≤ k)
    (hr : Rays Q s m b) (r : Fin (k+1)) :
    lifted Q s r = (Q s).im + if r.val < m then 0 else π := by
  have h0 : exp ((Q s).im*I) = b := by
    have he := rays_lift hr 0
    rw [lift_exp,add_zero,Fin.val_zero,ite_eq_left (show 0 < m by omega),mul_one] at he
    exact he
  have hn (j : Fin (k+1)) (hj : ¬ j.val < m) : lifted Q s j = (Q s).im + π := by
    obtain ⟨hl,hu⟩ := lift_bounds hQ s j
    apply angle_eq
    · rw [rays_lift hr,ite_eq_right hj,ofReal_add,add_mul,exp_add_pi_mul_I,h0,mul_neg_one]
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  split_ifs with e
  · rw [add_zero]
    have hl := (lift_bounds hQ s r).1
    have hu := lift_mono hQ s r.le_last
    rw [hn (Fin.last k) (by rw [Fin.val_last];omega)] at hu
    apply angle_eq
    · rw [rays_lift hr,ite_eq_left e,mul_one,h0]
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  exact hn r e

end
end HeunSpectralTrees.LowRadial
