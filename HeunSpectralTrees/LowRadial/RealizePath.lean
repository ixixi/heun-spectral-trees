module

public import HeunSpectralTrees.LowRadial.EndSpacing
public import HeunSpectralTrees.Finite.PhysicalRealization

@[expose] public section

/-! # Realizing the entire width path while retaining the given last chart -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry Selection HeunSpectralTrees.Finite
open LowContact.Motion WidthClosure
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}
    {d : Cycle Γ}

theorem realizations_from_fan (h : Fan X Γ) (t : ℝ) (ht : t ∈ unit) :
    ∃ Y, Realizes (pathEnd (lengths Γ)) t Y := by
  let A := unit.domRestrict (pathEnd (lengths Γ))
  have hs (y : unit) : SortedEnds (A y) :=
    pathEnd_sorted h.order h.lengths_pos y.property
  let u : unit := ⟨1,by simp [unit]⟩
  obtain ⟨hf,hx,he⟩ := normalize_fan h (hs u) (end_ne h) (final_ends h)
  have hy : Realizes A u ((terminalCoefficient (Γ 0))⁻¹ • X) :=
    ⟨hx,fun i => ⟨_,hf.ray i,he i⟩⟩
  exact all_ends h.order (pathEnd_continuous h.order h.lengths_pos).domRestrict
    (fun y => (hs y).injective) (fun y => (hs y).one) (fun y => (hs y).unit_norm) hy ⟨t,ht⟩

theorem choose_path (h : Fan X Γ) (hd : PhysicalEquation X d) (t : ℝ) :
    ∃ (Y : Fin (k+1) → ℂ) (Δ : Fin (k+1) → ℝ → ℂ) (e : Cycle Δ),
      Fan Y Δ ∧ PhysicalEquation Y e ∧
      (t ∈ unit → ∀ i, terminalCoefficient (Δ i) =
        terminalCoefficient (Γ 0) * pathEnd (lengths Γ) t i) ∧
      (t = 1 → e.axis = d.axis) := by
  by_cases ht : t ∈ unit ∧ t ≠ 1
  · obtain ⟨Z,hZ⟩ := realizations_from_fan h t ht.1
    obtain ⟨η,hη,he⟩ := sorted_realization h.order hZ
      (pathEnd_sorted h.order h.lengths_pos ht.1)
    have hf := rescale_fan hη hZ.1.1 (end_ne h)
    obtain ⟨e,he'⟩ := hf.physical
    refine ⟨_,_,e,hf,he',?_,fun h => (ht.2 h).elim⟩
    intro _ i
    rw [Pi.smul_apply,(scale_shortest h.order hZ.1.1 (hη.ray i) (end_ne h)).2,he]
  · refine ⟨X,Γ,d,h,hd,?_,fun _ => rfl⟩
    intro h'
    have he : t = 1 := Classical.byContradiction fun e => ht ⟨h',e⟩
    rw [he]
    exact final_ends h

end
end HeunSpectralTrees.LowRadial
