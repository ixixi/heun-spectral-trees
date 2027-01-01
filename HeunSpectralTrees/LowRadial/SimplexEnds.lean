module

public import HeunSpectralTrees.LowRadial.PrescribedLengths

@[expose] public section

/-! # Physical realizations with all (k+1) widths prescribed -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry Selection HeunSpectralTrees.Finite Real
open WidthClosure LowContact.Motion LowContact.Hull
noncomputable section

def widthSimplex (k : ℕ) : Set (Fin (k+1) → ℝ) :=
  {w | (∀ i, 0 < w i) ∧ ∑ i, w i = 2*π}

variable {k : ℕ}

def widthEnds (w : widthSimplex k) := assignedEnd w.val

theorem ends_continuous (k : ℕ) : Continuous (widthEnds (k := k)) := by
  apply continuous_pi
  intro i
  unfold widthEnds assignedEnd beforeAngle
  exact continuous_phase.comp (continuous_finsetSum _ fun j _ =>
    (continuous_apply j).comp continuous_subtype_val)

theorem ends_sorted (w : widthSimplex k) : SortedEnds (widthEnds w) :=
  assigned_sorted w.property.1 w.property.2

theorem path_of_widths (hk : 2 ≤ k) (w : widthSimplex k) :
    pathWidth w.val 1 = w.val := by
  have hS : heightSum w.val 1 = (2*π)*sin (π/k) := by
    simp only [heightSum,sub_self,zero_add,one_mul,← Finset.sum_mul,w.property.2]
  ext i
  have h₀ := tip_sine hk
  simp only [pathWidth,lengthScale,hS,sub_self,zero_add,one_mul]
  field_simp

theorem simplex_realization (hk : 2 ≤ k) (w : widthSimplex k) :
    ∃ X, Realizes widthEnds w X := by
  obtain ⟨X,hX⟩ := prescribed_ends hk w.val w.property.1 1 (by simp [unit])
  have hW := path_of_widths hk w
  refine ⟨X,hX.1,fun i => ?_⟩
  have h := hX.2 i
  rwa [pathEnd,hW] at h

theorem widths_match {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ} {w : widthSimplex k}
    (h : Fan X Γ) (he : ∀ i, terminalCoefficient (Γ i) = widthEnds w i) :
    widths Γ = w.val := by
  ext i
  have hi : w.val i < 2*π := by
    have hh := pathWidth_small h.order w.property.1 (show (1:ℝ) ∈ unit by simp [unit]) i
    rwa [path_of_widths h.order w] at hh
  have h₁ := h.adjacent i
  apply phase_inj_of_Ioo h₁.width.1 ⟨w.property.1 i,hi⟩
  have hn : terminalCoefficient (Γ i) ≠ 0 :=
    ((h.ray i).terminal_limit h.pos (natDegree_rootPolynomial X) (monic_rootPolynomial X) h.mult).1
  apply mul_right_cancel₀ hn
  have h₂ : phase (seamWidth (pairAt Γ i)) * terminalCoefficient (Γ i) = terminalCoefficient (Γ (i+1)) :=
    h₁.width.2.2
  rw [h₂,he,he,widthEnds,assigned_next w.property.2]

end
end HeunSpectralTrees.LowRadial
