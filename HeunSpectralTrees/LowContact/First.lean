module
public import HeunSpectralTrees.LowContact.Tail
import Mathlib.Tactic.Linarith

/-! # The first contact in orders three and four -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact

variable {X Y Z p q : ℂ} {x y u : ℝ}

/-- The two roots on opposite sides of the contacting line. -/
def pair (X Z p : ℂ) := δ X p + δ Z p

theorem pair_increase (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (hp : Phase p 0) (hq : Phase q 0) (h : ‖p‖ ≤ ‖q‖) :
    pair X Z q - pair X Z p ≤ 1-x ∧ pair X Z p - pair X Z q ≤ 1-u := by
  have h₁ := hp.growing hq h hx (by linarith) (by linarith)
  have h₂ := hp.falling hq h hz (by linarith) (by linarith)
  have h₃ := ((hq.div hx).delta_pos (by linarith) (by linarith)).2
  have h₄ := ((hp.div hx).delta_pos (by linarith) (by linarith)).1
  have h₅ := ((hp.div hz).delta_neg (by linarith) (by linarith)).2
  have h₆ := ((hq.div hz).delta_neg (by linarith) (by linarith)).1
  unfold pair δ at *
  constructor <;> linarith

theorem pair_diff (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (hp : Phase p 0) (hq : Phase q 0) :
    pair X Z q - pair X Z p ≤ max (1-x) (1-u) := by
  rcases le_total ‖p‖ ‖q‖ with h|h
  · exact (pair_increase hx hz hx₀ hx₁ hu₀ hu₁ hp hq h).1.trans (le_max_left _ _)
  · exact (pair_increase hx hz hx₀ hx₁ hu₀ hu₁ hq hp h).2.trans (le_max_right _ _)

theorem no_order_three {a b c l r : ℝ} (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (hc : |c| ≤ 1) (hd : 2 ≤ |b-a|)
    (h : Jump 3 a b (Cut 0 0 l (pair X Z)) (Cut 0 l r (fun q => pair X Z q+c))) : False := by
  rw [abs_le] at hc
  rw [le_abs] at hd
  rcases hd with he|he
  · obtain ⟨_,⟨q,hq,_,_,rfl⟩,_,⟨p,hp,_,_,rfl⟩,hgap⟩ :=
      h.witness (by norm_num) (by linarith)
    have hm := pair_diff hx hz hx₀ hx₁ hu₀ hu₁ hp hq
    have hm' : max (1-x) (1-u) < 1 := max_lt (by linarith) (by linarith)
    linarith
  · obtain ⟨_,⟨q,hq,_,_,rfl⟩,_,⟨p,hp,_,_,rfl⟩,hgap⟩ :=
      h.witness_neg (by norm_num) (by linarith)
    have hm := pair_diff hx hz hx₀ hx₁ hu₀ hu₁ hq hp
    have hm' : max (1-x) (1-u) < 1 := max_lt (by linarith) (by linarith)
    linarith

def entryValue (X Y Z p : ℂ) := pair X Z p + δ Y p

theorem entry {a l r : ℝ} (hx : Phase X (-x)) (hy : Phase Y (-y)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (hxy : x ≤ y) (hy₂ : y < 2)
    (h : Jump 4 a (a+2) (Cut 0 0 l (entryValue X Y Z))
      (Cut 0 l r (fun q => entryValue X Y Z q+1))) :
    y < 1 ∧ x+y < 1 := by
  obtain ⟨_,⟨q,hq,h₁,_,rfl⟩,_,⟨p,hp,_,h₂,rfl⟩,hgap⟩ :=
    h.witness (by norm_num) (by linarith)
  have hm := (pair_increase hx hz hx₀ hx₁ hu₀ hu₁ hp hq (h₂.trans h₁)).1
  unfold entryValue at hgap
  have h₃ : y < 1 := by
    by_contra! he
    have hY := hp.falling hq (h₂.trans h₁) hy.plus_two (by linarith) (by linarith)
    linarith
  have h₄ := ((hq.div hy).delta_pos (by linarith) (by linarith)).2
  have h₅ := ((hp.div hy).delta_pos (by linarith) (by linarith)).1
  unfold δ at *
  exact ⟨h₃,by linarith⟩

end HeunSpectralTrees.LowContact
