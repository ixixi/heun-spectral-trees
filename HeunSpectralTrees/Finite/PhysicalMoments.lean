module

public import HeunSpectralTrees.LowContact.Seam
public import HeunSpectralTrees.Finite.HighAssembly

@[expose] public section

/-! # Ray moments and the actual axis integrals of the physical cycle -/

namespace HeunSpectralTrees.Finite.Cycle

open High Geometry Selection LowContact.Hull Set MeasureTheory Real

noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}
    (d : Cycle Γ)

def axisIntegral (i : Fin (k+1)) : ℂ :=
  ↑(lengths Γ i) * ∫ t in Ioo (0:ℝ) 1, 1/d.axis i t

theorem moments (h : Fan X Γ) (i : Fin (k+1)) :
    rayMoment (Γ (i+1)) 0 - rayMoment (Γ i) 0 =
      -2*Complex.I*(↑(sin (π/k)):ℂ)*d.axisIntegral i := by
  simp only [rayMoment,sub_zero]
  exact seam (d i) (h.adjacent i)

theorem arclength (h : Fan X Γ) (i : Fin (k+1)) :
    d.axisIntegral i = ∫ s in Ioo (0:ℝ) (lengths Γ i),
      1/(d i).A ((s:ℂ)*Complex.exp ((↑(π/k:ℝ):ℂ)*Complex.I)) :=
  axis_length_integral _ _ (h.lengths_pos i)

theorem high (h : Fan X Γ) (hk : 5 ≤ k) {q : Fin 6} (hq : (constants q).HasOrder k)
    (hv : Verified q (constants q).initial) :
    Clockwise d.axisIntegral ∧ (∀ j, 1/100/((k:ℝ)+1) < turns d.axisIntegral j) ∧
      (∑ i, turns d.axisIntegral i = 2*π) ∧ StrictPolygon (fun i => rayMoment (Γ i) 0) := by
  let g := d.develop h hk
  have hc := h.cylinder hk
  have hm : g.LocalModels := d.models h
  obtain ⟨_,ha⟩ := g.ray_atlas h.ray (natDegree_rootPolynomial X) (monic_rootPolynomial X)
    h.mult h.mark h.starts hc (g.relative_bot hm) (g.relative_top hm hc)
  rw [← stripSeams_eq_moments g.starts]
  apply high_of_atlas hq hv ha
  rw [stripSeams_eq_moments g.starts]
  exact d.moments h

end
end HeunSpectralTrees.Finite.Cycle
