module

public import HeunSpectralTrees.Finite.PhysicalCycle

@[expose] public section

/-! # Analytically matched pairs on each closed half-sector -/

namespace HeunSpectralTrees.Finite.Cycle

open High.Strip Set LowContact.Hull Selection Complex
open scoped ComplexConjugate Real

noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ} {w : ℂ}
    (d : Cycle Γ)

theorem near_A (h : Fan X Γ) (i : Fin (k+1)) (hw : w ∈ closure (H k (radii Γ i))) :
    d.near i w = (d i).A w := by
  obtain ⟨hy,_,ho⟩ := closure_constraints hw
  refine splice_upper ?_ hy
  intro he
  have hm : 0 ≤ w.re := by
    rw [oblique,he,zero_mul,sub_zero] at ho
    exact nonneg_of_mul_nonneg_left ho (tip_sine h.order)
  have hz : (w.re:ℂ) = w := by simpa [he] using re_add_im w
  exact (congrArg _ hz.symm).trans ((d.junction i w.re hm).trans (congrArg _ hz))

theorem near_B (i : Fin (k+1)) (hw : w ∈ closure (conj '' H k (radii Γ i))) :
    d.near (i+1) w = (d i).B w := by
  rw [closure_conj] at hw
  obtain ⟨w,hw,rfl⟩ := hw
  rw [near,add_sub_cancel_right]
  exact splice_lower (by rw [conj_im]; exact neg_nonpos.mpr (closure_constraints hw).1)

theorem pairs (h : Fan X Γ) (i : Fin (k+1)) :
    Pair k (radii Γ i) (d.near i) (d.near (i+1)) := by
  have hB : conj '' land k (radii Γ i) ⊆ closure (conj '' H k (radii Γ i)) := by
    rw [closure_conj]
    exact image_mono sdiff_subset
  refine ⟨((d i).first.closed.mono sdiff_subset).congr (fun _ hw => d.near_A h i hw.1),
    ((d i).second.closed.mono hB).congr (fun _ hw => d.near_B i (hB hw)),
    (d i).first.reg.congr (fun _ hw => d.near_A h i (subset_closure hw)),
    (d i).second.reg.congr (fun _ hw => d.near_B i (subset_closure hw)),
    d.near_analytic h _,d.near_analytic h _,?_⟩
  intro w hw
  rw [d.near_A h i hw.1.1,d.near_B i (hB (mem_image_of_mem _ hw.1))]
  exact (d i).agree h.order (h.widths_pos i) hw

theorem avoid (h : Fan X Γ) (i : Fin (k+1)) (hw : w ∈ land k (radii Γ i)) :
    d.near i w ≠ 0 ∧ d.near (i+1) (conj w) ≠ 0 := by
  have hh : conj w ∈ closure (conj '' H k (radii Γ i)) := by
    rw [closure_conj]; exact mem_image_of_mem _ hw.1
  have h₀ : (0:ℂ) ∈ closure (H k (radii Γ i)) := by
    rw [radii,← sector_shape h.order (h.widths_pos i)]
    simpa using W_real (sector_angle h.order (h.widths_pos i)).ne' (le_refl 0)
  have h₁ : (0:ℂ) ∈ closure (conj '' H k (radii Γ i)) := by
    rw [closure_conj]; simpa using mem_image_of_mem (conj : ℂ → ℂ) h₀
  rw [d.near_A h i hw.1,d.near_B i hh]
  have he := (d i).zero (h.adjacent i)
  exact ⟨fun e => hw.2 ((d i).first.inj hw.1 h₀ (e.trans he.1.symm)),
    fun e => hw.2 (by simpa using (d i).second.inj hh h₁ (e.trans he.2.symm))⟩

end
end HeunSpectralTrees.Finite.Cycle
