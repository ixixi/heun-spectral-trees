module
public import HeunSpectralTrees.LowContact.Mean
public import HeunSpectralTrees.LowContact.Rays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The joint estimate at a second alignment -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

variable {B Y p : ℂ} {x γ d : ℝ}

theorem delta_phase {z : ℂ} (hz : 1-z ≠ 0) : Phase (1-z) (-delta z) := by
  simpa only [delta,neg_div,neg_neg] using phase_arg hz

theorem chord_endpoint (h : Phase (B-p) (-γ) ∨ B = p) (hy : Phase Y (-x))
    (h₀ : 1-B/Y ≠ 0) (h₁ : -1 < -δ Y B) 
    (h₃ : 0 ≤ δ Y B) (h₄ : -1 < x-γ) (h₅ : x-γ < 1)
    (h₆ : x-γ+δ Y B < 1) :
    δ Y p ≤ max (δ Y B) (γ-x) := by
  rcases h with h|rfl
  · have hp : Phase ((B-p)/Y) (x-γ) := by
      rw [show x-γ = -γ- -x by ring]
      exact h.div hy
    have hu : max (-δ Y B) (x-γ) - min (-δ Y B) (x-γ) < 1 := by
      rcases le_total (-δ Y B) (x-γ) with ht|ht
      · rw [max_eq_right ht,min_eq_left ht]; linarith
      · rw [max_eq_left ht,min_eq_right ht]; linarith
    have hd : Phase (1-B/Y) (-δ Y B) := delta_phase h₀
    obtain ⟨a,ha,hl,hr⟩ := hd.add hp (min_le_left _ _) (le_max_left _ _)
      (min_le_right _ _) (le_max_right _ _) hu
    rw [show 1-B/Y+(B-p)/Y=1-p/Y by ring] at ha
    have hl' : -1 < a := lt_of_lt_of_le (lt_min h₁ h₄) hl
    have hr' : a ≤ 1 := le_trans hr (max_le (by linarith) h₅.le)
    have he : δ Y p = -a := by
      rw [δ,delta,ha.arg_eq hl' hr',neg_div,mul_div_cancel_left₀ _ pi_pos.ne']
    rw [he,neg_le]
    apply le_trans _ hl
    apply le_min
    · exact neg_le_neg (le_max_left _ _)
    · linarith [le_max_right (δ Y B) (γ-x)]
  · exact le_max_left _ _

theorem joint (hb : Phase B (-d)) (hy : Phase Y (-x))
    (hp : Phase (B-p) (-γ) ∨ B = p) (hd : 0 ≤ d) (hx : d < x) (hx' : x < 1)
    (hg : d ≤ γ) (hg' : γ ≤ 1/2) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    δ Y p - δ B (s*Y) ≤ 1-x+d+max (γ-x) 0 := by
  have hr : Phase (B/Y) (x-d) := by
    rw [show x-d = -d- -x by ring]
    exact hb.div hy
  have h₁ : 0 < x-d := by linarith
  have h₂ : x-d < 1 := by linarith
  obtain ⟨ht,ht'⟩ := hr.delta_pos h₁ h₂
  have h₀ : 1-B/Y ≠ 0 := by
    have hi := hr.im_pos h₁ h₂
    intro h
    rw [← sub_eq_zero.mp h] at hi
    simp at hi
  change 0 < δ Y B at ht
  change δ Y B < 1-(x-d) at ht'
  have he := chord_endpoint hp hy h₀ (by linarith)
    ht.le (by linarith) (by linarith) (by linarith)
  have hm := reciprocal h₁ h₂ (hr.arg_eq (by linarith) h₂.le) hs hs'
    (show (0:ℝ) ≤ 1 by norm_num) le_rfl
  rw [Complex.ofReal_one,one_mul] at hm
  have hq : δ Y B - δ B (s*Y) ≤ 1-(x-d) :=
    le_trans (by rw [sub_eq_add_neg]; exact add_le_add (le_abs_self _) (neg_le_abs _)) hm
  have hh : max (δ Y B) (γ-x) ≤ δ Y B + max (γ-x) 0 :=
    max_le (by linarith [le_max_right (γ-x) 0]) (by linarith [le_max_left (γ-x) 0])
  linarith

end HeunSpectralTrees.LowContact
