module

public import HeunSpectralTrees.Finite.PhysicalSides

@[expose] public section

/-! # Matching along the oblique and the upper horizontal edge -/

namespace HeunSpectralTrees.Finite

open High.Strip LowContact.Hull Set Real
open scoped ComplexConjugate

noncomputable section

variable {k : ℕ} {L r : ℝ} {Γ : Bool → ℝ → ℂ} {w : ℂ}

theorem closure_constraints (h : w ∈ closure (H k r)) :
    0 ≤ w.im ∧ w.im ≤ r*π/k ∧ 0 ≤ oblique k w := by
  let S := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ r*π/k ∧ 0 ≤ oblique k z}
  have hs : IsClosed S := (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (show Continuous (oblique k) by unfold oblique;fun_prop)))
  exact closure_minimal (s := H k r) (t := S)
    (fun z hz => ⟨hz.1.le,hz.2.1.le,sub_nonneg.mpr hz.2.2.le⟩) hs h

theorem closure_conj (V : Set ℂ) :
    closure (conj '' V) = conj '' closure V :=
  (Complex.conjCLE.toHomeomorph.image_closure V).symm

theorem OneSector.agree (d : OneSector k L Γ) (hk : 1 < k) (hl : 0 < L)
    (hw : w ∈ top k (sectorRadius k L)) : d.A w = d.B (conj w) := by
  have hs := tip_sine hk
  have ht := sector_angle hk hl
  have him : (sectorTip k L).im = sectorRadius k L * π/k :=
    (apexTip_im _ _).trans (sector_height hk _).symm
  have hT : oblique k (sectorTip k L) = 0 := by
    change oblique k (apexTip k (axisLength k L)) = 0
    rw [oblique,apexTip_im,apexTip_re]
    ring
  obtain ⟨ha,hb,hc⟩ := closure_constraints hw.1.1
  rw [← him] at hb
  rcases hw.2 with h | h
  · have hy := h.trans him.symm
    have hu : 0 ≤ w.re - (sectorTip k L).re := by
      rw [sub_nonneg,← mul_le_mul_iff_left₀ hs]
      unfold oblique at hT hc
      rw [hy] at hc
      linarith
    have he : w = sectorTip k L + ↑(w.re - (sectorTip k L).re) := by
      apply Complex.ext <;> simp [hy]
    convert d.roof _ hu using 1
    · exact congrArg _ he
    rw [← Complex.conj_ofReal (w.re - (sectorTip k L).re),← map_add,← he]
  let t := w.im / (sectorTip k L).im
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ha ht.le,(div_le_one ht).mpr hb⟩
  have hy : t*(sectorTip k L).im = w.im := div_mul_cancel₀ _ ht.ne'
  have hx : t*(sectorTip k L).re = w.re := by
    apply mul_right_cancel₀ hs.ne'
    rw [mul_assoc,sub_eq_zero.mp hT,← mul_assoc,hy,sub_eq_zero.mp h]
  have he : w = (t:ℂ)*sectorTip k L := by
    apply Complex.ext <;> simp [hx,hy]
  rw [he,map_mul,Complex.conj_ofReal]
  exact d.axis _ ht'

end
end HeunSpectralTrees.Finite
