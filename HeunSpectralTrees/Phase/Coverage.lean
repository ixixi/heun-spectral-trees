module
public import HeunSpectralTrees.Phase.Forms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Matching the thirteen geometric tests to the two finite lists. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase.Grid

theorem tests_cover {a b W : ℝ}
    (hl : a+2*b ≤ 1 → ∀ p ∈ tests false, ‖p.value a b‖ ≤ W)
    (hu : 1 ≤ a+2*b → ∀ p ∈ tests true, ‖p.value a b‖ ≤ W) :
    TestedNorm a b W := by
  have both : ∀ p ∈ tests false, p ∈ tests true → ‖p.value a b‖ ≤ W := by
    intro p h₁ h₂
    rcases le_total (a+2*b) 1 with h|h
    · exact hl h p h₁
    · exact hu h p h₂
  intro x y z h
  cases h with
  | A =>
    have hh' := both ⟨⟨1,0,0⟩,⟨-1,0,0⟩,⟨-1,0,0⟩⟩ (by simp [tests]) (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3
  | C =>
    have hh' := both ⟨⟨1,0,0⟩,⟨1,-2,0⟩,⟨-1,0,0⟩⟩ (by simp [tests]) (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3
  | D =>
    have hh' := both ⟨⟨1,0,0⟩,⟨1,-2,0⟩,⟨1,-4,-2⟩⟩ (by simp [tests]) (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3
  | F =>
    have hh' := both ⟨⟨1,-2,0⟩,⟨1,0,0⟩,⟨-1,0,0⟩⟩ (by simp [tests]) (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3
  | G =>
    have hh' := both ⟨⟨-1,0,2⟩,⟨1,0,0⟩,⟨-1,0,0⟩⟩ (by simp [tests]) (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3; ring
  | H =>
    have hh' := both ⟨⟨1,-2,-2⟩,⟨1,0,0⟩,⟨1,0,0⟩⟩ (by simp [tests]) (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3; ring
  | I =>
    have hh' := both ⟨⟨1,-2,0⟩,⟨1,0,0⟩,⟨1,-2,-2⟩⟩ (by simp [tests]) (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3; ring
  | J =>
    have hh' := both ⟨⟨-3,2,4⟩,⟨1,0,0⟩,⟨1,-2,-2⟩⟩ (by simp [tests]) (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3 <;> ring
  | K =>
    have hh' := both ⟨⟨-3,4,2⟩,⟨1,-2,-2⟩,⟨1,0,0⟩⟩ (by simp [tests]) (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3 <;> ring
  | L =>
    have hh' := both ⟨⟨1,0,-2⟩,⟨1,-2,-2⟩,⟨1,0,0⟩⟩ (by simp [tests]) (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3; ring
  | M hh =>
    have hh' := hu hh ⟨⟨1,0,0⟩,⟨-1,0,0⟩,⟨3,-2,-6⟩⟩ (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3
  | B hh =>
    have hh' := hl hh ⟨⟨1,0,0⟩,⟨-1,0,0⟩,⟨1,0,-2⟩⟩ (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3
  | E hh =>
    have hh' := hl hh ⟨⟨1,0,0⟩,⟨1,-2,-4⟩,⟨1,0,-2⟩⟩ (by simp [tests])
    unfold Entry.value Form.val at hh'
    norm_num at hh'
    convert hh' using 3

end HeunSpectralTrees.Phase.Grid
