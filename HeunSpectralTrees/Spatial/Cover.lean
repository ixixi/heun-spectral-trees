module

public import HeunSpectralTrees.Spatial.Cells

@[expose] public section

/-! # No gaps in the piecewise bounds

Induction runs from the right endpoint towards zero. Its first output
passes the common knot value to the preceding polynomial. Its second
output allows an arbitrary real cutoff strictly before the last knot.
-/

namespace HeunSpectralTrees.Spatial

open Set

noncomputable section

variable {k : ℕ} {p : Parameters} {t : Knot} {zs : List Piece} {w : ℝ}

theorem checkFrom_first (h : checkFrom k p t zs) : t.ok k p.s := by
  cases zs with
  | nil => simp only [checkFrom, Bool.and_eq_true] at h; exact h.1
  | cons z zl => simp only [checkFrom, Bool.and_eq_true] at h; exact h.1.1

theorem checkFrom_bound (hk : 5 ≤ k) (hp : p.ok) (h : checkFrom k p t zs) :
    p.height k (t.pt p.s) ≤ t.a/(p.s:ℝ) ∧
    ∀ w ∈ Ico (t.pt p.s) ((k:ℝ)+1), p.cap k w (p.height k w) := by
  have hs := (Parameters.props hp).1
  induction zs generalizing t with
  | nil =>
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    have he : t.pt p.s = (k:ℝ)+1 := by
      unfold Knot.pt
      rw [div_eq_iff hs.ne']
      exact_mod_cast h.2.1
    rw [he,h.2.2]
    simp [Parameters.height,tail_end]
  | cons z zl ih =>
    simp only [checkFrom, Bool.and_eq_true] at h
    obtain ⟨⟨ht,hz⟩,h⟩ := h
    have hn := checkFrom_first h
    obtain ⟨hend,hrest⟩ := ih h
    have hxy : (t.x:ℝ) < z.next.x := by
      have h' := hz
      simp only [Piece.ok, Bool.and_eq_true, decide_eq_true_eq] at h'
      exact_mod_cast h'.1.1.1
    have hpt : t.pt p.s ≤ z.next.pt p.s := div_le_div_of_nonneg_right hxy.le hs.le
    constructor
    · have h₁ := (Piece.cell_bound hk hp ht hn hz ⟨le_rfl,hpt⟩ hend).1
      unfold Piece.value Knot.pt at h₁
      rw [cubic_left hs] at h₁
      exact h₁
    · intro w hw
      rcases le_total w (z.next.pt p.s) with hw'|hw'
      · exact (Piece.cell_bound hk hp ht hn hz ⟨hw.1,hw'⟩ hend).2
      · exact hrest w ⟨hw',hw.2⟩

theorem Certificate.bound {z : Certificate} (hk : 5 ≤ k) (hz : z.ok k)
    (hw : w ∈ Ico 0 ((k:ℝ)+1)) :
    z.params.cap k w (z.params.height k w) := by
  simp only [Certificate.ok, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨hp,hx⟩,h⟩ := hz
  apply (checkFrom_bound hk hp h).2
  simpa only [Knot.pt,hx,Int.cast_zero,zero_div] using hw

end
end HeunSpectralTrees.Spatial
