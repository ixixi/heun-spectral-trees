module
public import HeunSpectralTrees.LowContact.Bounds
import Mathlib.Tactic.Linarith

/-! # A phase jump between a prefix and the whole ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact

/-- Data of the two nonzero averages and their sum in a common semicircle. -/
structure Jump (k a e : ℝ) (s t : ℝ → Prop) where
  z : ℂ
  w : ℂ
  b : ℝ
  l : ℝ
  u : ℝ
  initial : Phase z (a/k)
  tail : Phase w (b/k)
  total : Phase (z+w) (e/k)
  first : Bounds s a
  last : Bounds t b
  hs : ∀ x, s x → l ≤ x ∧ x ≤ u
  ht : ∀ x, t x → l ≤ x ∧ x ≤ u
  he : l ≤ e ∧ e ≤ u
  width : u-l < k

theorem Jump.witness {k a e : ℝ} {s t : ℝ → Prop} (h : Jump k a e s t)
    (hk : 0 < k) (he : a < e) :
    ∃ x, t x ∧ ∃ y, s y ∧ e-a < x-y := by
  by_contra! hn
  have hm := prefix_lt hk h.initial h.tail h.total h.first h.last h.hs h.ht
    h.he h.width (sub_pos.mpr he) hn
  exact lt_irrefl _ hm

theorem Jump.witness_neg {k a e : ℝ} {s t : ℝ → Prop} (h : Jump k a e s t)
    (hk : 0 < k) (he : e < a) :
    ∃ x, t x ∧ ∃ y, s y ∧ e-a > x-y := by
  by_contra! hn
  have h₀ : e-a ≤ h.b-a := by
    have hq : a-h.b ≤ a-e := h.first.compare h.last fun y hy x hx => by
      linarith [hn x hx y hy]
    linarith
  have hs := h.first.lower fun _ i => (h.hs _ i).1
  have hs' := h.first.upper fun _ i => (h.hs _ i).2
  have ht := h.last.lower fun _ i => (h.ht _ i).1
  have ht' := h.last.upper fun _ i => (h.ht _ i).2
  have hw := h.width
  have hu := h.he
  have hp := (h.initial.sign (b := e/k)
    (by rw [← sub_div,lt_div_iff₀ hk];linarith)
    (by rw [← sub_div,div_lt_one hk];linarith)).2.mpr ((div_lt_div_iff_of_pos_right hk).mpr he)
  have hq := (h.tail.sign (b := e/k)
    (by rw [← sub_div,lt_div_iff₀ hk];linarith)
    (by rw [← sub_div,div_lt_one hk];linarith)).1.mpr
      ((div_le_div_iff_of_pos_right hk).mpr (by linarith))
  have hh := h.total.rotate_im (e/k)
  rw [add_mul,Complex.add_im,sub_self,mul_zero,Real.sin_zero,mul_zero] at hh
  linarith

end HeunSpectralTrees.LowContact
