module

public import HeunSpectralTrees.Finite.Fan

@[expose] public section

/-! # Adjacent pairs and the total circumference -/

namespace HeunSpectralTrees.Finite.Fan

open Geometry Selection Real Set Filter Topology
open scoped Classical

noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}
variable (h : Fan X Γ)

include h

theorem adjacent (i : Fin (k+1)) : AdjacentPair X 0 (pairAt Γ i) := by
  have hd := natDegree_rootPolynomial X
  have hQ := monic_rootPolynomial X
  have hr (j : Bool) : IsShortestRay k (rootPolynomial X) 0 (pairAt Γ i j) := by
    cases j <;> exact h.ray _
  obtain ⟨a,b,hh⟩ := h.lifts
  have hg : a i+step k-a i ∈ Ioo (0:ℝ) (2*π) := by rw [add_sub_cancel_left]; exact h.arc
  have hn : Γ (i+1) ≠ Γ i := by
    intro e
    have hp := (hh i).2
    rw [e] at hp
    have he := hp.order (hh i).1 (h.ray i) (h.ray i) h.pos hd hQ h.mult hg
    exact phase_gap_ne he ((hp.terminal (h.ray i) h.pos hd hQ h.mult).trans
      ((hh i).1.terminal (h.ray i) h.pos hd hQ h.mult).symm)
  have hi : Function.Injective (pairAt Γ i) := by
    intro j l
    cases j <;> cases l <;> simp [pairAt,hn,hn.symm]
  have hcount := sector_pair_count (i := true) (j := false) hr hi h.pos h.mult h.mark
    (hh i).2 (hh i).1 hg
  rw [add_sub_cancel_left,step] at hcount
  refine ⟨h.order,h.mult,h.mark,hr,?_⟩
  apply Nat.cast_injective (R := ℝ)
  rw [crossedRoots,hcount,Nat.cast_one]
  have := Real.pi_pos
  field_simp

theorem widths_pos (i : Fin (k+1)) : 0 < widths Γ i := (h.adjacent i).width.1.1

theorem total_widths : ∑ i, widths Γ i = 2*π := by
  have hd := natDegree_rootPolynomial X
  have hQ := monic_rootPolynomial X
  obtain ⟨a,b,hh⟩ := h.lifts
  have he (i) : widths Γ i = b (i+1)+detour i-b i := by
    have ha := h.adjacent i
    have hg : a i+step k-a i ∈ Ioo (0:ℝ) (2*π) := by rw [add_sub_cancel_left]; exact h.arc
    have hm := (hh i).2.order (hh i).1 (h.ray (i+1)) (h.ray i) h.pos hd hQ h.mult hg
    apply phase_inj_of_Ioo ha.width.1 hm
    rw [phase_sub,(hh i).1.terminal (h.ray i) h.pos hd hQ h.mult,
      (hh i).2.terminal (h.ray (i+1)) h.pos hd hQ h.mult]
    have hn := (hh i).1.terminal (h.ray i) h.pos hd hQ h.mult
    exact (eq_div_iff (hn ▸ phase_ne (b i) : terminalDirection (Γ i) ≠ 0)).mpr ha.width.2.1
  have hb : ∑ i, b (i+1) = ∑ i, b i := Equiv.sum_comp (Equiv.addRight 1) b
  rw [Finset.sum_congr rfl (fun i _ => he i),Finset.sum_sub_distrib,Finset.sum_add_distrib,
    hb,add_sub_cancel_left]
  simp [detour]

end
end HeunSpectralTrees.Finite.Fan
