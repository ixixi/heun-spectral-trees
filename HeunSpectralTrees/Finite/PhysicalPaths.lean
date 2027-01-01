module

public import HeunSpectralTrees.Finite.PhysicalSides
public import HeunSpectralTrees.Finite.PhysicalRay

@[expose] public section

/-! # Reciprocal integrability along both axes and both rays -/

namespace HeunSpectralTrees.Finite

open High.Strip LowContact.Hull Selection Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {k : ℕ} {Γ : Bool → ℝ → ℂ} {X : Fin (k+1) → ℂ}

theorem OpenHalf.paths {T : ℂ} {A : ℂ → ℂ} {V Ω : Set ℂ}
    (hk : 0 < k) (h : OpenHalf k T V A Ω) (ha : A 0 = 0)
    (he : W T = V) (ht : T.im ≠ 0) :
    IntegrableOn (fun s : ℝ => 1/A s) (Ioi 0) ∧
    IntegrableOn (fun s : ℝ => 1/A ((s:ℂ)*T)) (Ioo 0 1) := by
  subst V
  refine ⟨h.ray hk ha ?_,(h.segment hk ha one_pos ?_ ?_).mono_set Ioo_subset_Ioc_self⟩
  · intro s hs
    simpa [grid] using grid_closed ht hs (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
  · exact fun he => ht (by rw [he,Complex.zero_im])
  intro t h'
  simpa [grid] using grid_closed ht (le_refl 0) h'

theorem OneSector.paths (d : OneSector k (seamWidth Γ) Γ) (h : AdjacentPair X 0 Γ) :
    let T := sectorTip k (seamWidth Γ)
    (IntegrableOn (fun s : ℝ => 1/d.A s) (Ioi 0) ∧
      IntegrableOn (fun s : ℝ => 1/d.A ((s:ℂ)*T)) (Ioo 0 1)) ∧
    (IntegrableOn (fun s : ℝ => 1/d.B s) (Ioi 0) ∧
      IntegrableOn (fun s : ℝ => 1/d.B ((s:ℂ)*conj T)) (Ioo 0 1)) := by
  have hu := sector_shape h.order h.width.1.1
  have ht := sector_angle h.order h.width.1.1
  exact ⟨d.first.paths h.pos (d.zero h).1 hu ht.ne',
    d.second.paths h.pos (d.zero h).2 ((W_lower _).trans (by rw [hu]))
      (by rw [Complex.conj_im]; exact neg_ne_zero.mpr ht.ne')⟩

end
end HeunSpectralTrees.Finite
