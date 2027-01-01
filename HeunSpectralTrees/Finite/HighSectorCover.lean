module

public import HeunSpectralTrees.Finite.HighMotion

@[expose] public section

/-! # Every angle outside finitely many seams is an interior point of a sector -/

namespace HeunSpectralTrees.Finite.High

open Velocity Real Set

noncomputable section

variable {k : ℕ} (x : Sectors k) (e : Equiv.Perm (Fin (k+1)))

theorem inside_angle (t : ℝ) (i : Fin (k+1)) {y : ℝ}
    (hy : y ∈ Ioo (cut (lengths x e t) i) (cut (lengths x e t) i+lengths x e t i)) :
    ∃ φ ∈ Ioo (0:ℝ) (2*π/k), theta x e i φ t = y := by
  let z := (y-cut (lengths x e t) i)/lengths x e t i
  have hz : 0 < z := div_pos (sub_pos.mpr hy.1) (lengths_pos x e t i)
  have hu : z < 1 := (div_lt_one (lengths_pos x e t i)).mpr (by linarith [hy.2])
  have hk := x.hkR
  have ha : 0 < 2*π/k := by positivity
  refine ⟨(2*π/k)*z,⟨mul_pos ha hz,mul_lt_of_lt_one_right ha hu⟩,?_⟩
  have he : (k:ℝ)*(2*π/k*z)/(2*π) = z := by field_simp
  rw [theta,he,position]
  dsimp [z]
  rw [mul_div_cancel₀ _ (lengths_pos x e t i).ne',add_sub_cancel]

theorem sector_cover (t : ℝ) :
    ∃ C : Finset ℝ, ∀ y ∈ Ioo 0 (2*π), y ∉ C →
      ∃ i : Fin (k+1), ∃ φ ∈ Ioo (0:ℝ) (2*π/k), theta x e i φ t = y := by
  classical
  refine ⟨Finset.univ.image (cut (lengths x e t)),?_⟩
  intro y hy hC
  obtain ⟨i,hi⟩ := cover (w := lengths x e t) (z := y)
    (by rw [lengths_sum]; exact ⟨hy.1.le,hy.2⟩)
  have hn : cut (lengths x e t) i ≠ y := fun h => hC
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
  exact ⟨i,inside_angle x e t i ⟨lt_of_le_of_ne hi.1 hn,hi.2⟩⟩

theorem theta_start (t : ℝ) : theta x e 0 0 t = 0 := by
  simp [theta,position,cut_zero]

theorem theta_end (t : ℝ) (i : Fin (k+1)) :
    theta x e i (2*π/k) t = cut (lengths x e t) i+lengths x e t i := by
  have he : (k:ℝ)*(2*π/k)/(2*π) = 1 := by have := x.hkR; field_simp
  rw [theta,he,position,mul_one]

theorem theta_final (t : ℝ) :
    theta x e (Fin.last k) 0 t = 2*π-lengths x e t (Fin.last k) := by
  simp only [theta,position,mul_zero,zero_div,add_zero]
  exact eq_sub_of_add_eq ((cut_last _).trans (lengths_sum _ _ _))

end
end HeunSpectralTrees.Finite.High
