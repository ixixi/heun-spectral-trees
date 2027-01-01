module

public import HeunSpectralTrees.Finite.FullOrientation
public import HeunSpectralTrees.LowRadial.PrescribedLengths
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! # Flat arclength in a uniformization with any prescribed positive lengths -/

namespace HeunSpectralTrees.Finite

open Selection LowRadial MeasureTheory Set Complex
open scoped Real

noncomputable section

variable {k : ℕ}

/-- A physical representative of the flat surface.  The physical arclength
is the prescribed flat arclength multiplied by the same constant on all
sectors.  The uniformizing coordinate retains its complex scale freedom. -/
structure Surface (ℓ : Fin (k+1) → ℝ) where
  X : Fin (k+1) → ℂ
  Γ : Fin (k+1) → ℝ → ℂ
  d : Cycle Γ
  fan : Fan X Γ
  equation : PhysicalEquation X d
  ratio : ℝ
  ratio_pos : 0 < ratio
  lengths_eq : ∀ j, lengths Γ j = ratio * ℓ j

theorem surface_exists (hk : 2 ≤ k) (ℓ : Fin (k+1) → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    Nonempty (Surface ℓ) := by
  obtain ⟨X,Γ,d,hf,he,r,hr,hm⟩ := prescribed_lengths hk ℓ hℓ
  exact ⟨X,Γ,d,hf,he,r,hr,hm⟩

namespace Surface

variable {ℓ : Fin (k+1) → ℝ} (u : Surface ℓ)

def axis (a : ℂ) (j : Fin (k+1)) (s : ℝ) :=
  a * (u.d j).A ((u.ratio:ℂ)*((s:ℂ)*Complex.exp ((↑(π/k:ℝ):ℂ)*I)))

def seam (a : ℂ) (j : Fin (k+1)) (s : ℝ) :=
  a * u.Γ j (u.ratio*s)

def axisValue (a : ℂ) (j : Fin (k+1)) :=
  ∫ s in Ioo (0:ℝ) (ℓ j), 1 / u.axis a j s

def seamValue (a : ℂ) (j : Fin (k+1)) :=
  ∫ s in Ioi (0:ℝ), 1 / u.seam a j s

def common (a : ℂ) := a⁻¹ * (u.ratio:ℂ)⁻¹

theorem common_ne {a : ℂ} (ha : a ≠ 0) : u.common a ≠ 0 :=
  mul_ne_zero (inv_ne_zero ha) (inv_ne_zero (ofReal_ne_zero.mpr u.ratio_pos.ne'))

include u in
theorem positive (j : Fin (k+1)) : 0 < ℓ j := by
  have h := u.fan.lengths_pos j
  rw [u.lengths_eq] at h
  exact pos_of_mul_pos_right h u.ratio_pos.le

theorem axis_eq (a : ℂ) (j : Fin (k+1)) :
    u.axisValue a j = u.common a * u.d.axisIntegral j := by
  let B := fun z => a * (u.d j).A ((u.ratio:ℂ)*z)
  let E := Complex.exp ((↑(π/k:ℝ):ℂ)*I)
  change (∫ s in Ioo (0:ℝ) (ℓ j), 1 / B ((s:ℂ)*E)) = _
  rw [← LowContact.Hull.axis_length_integral B E (u.positive j)]
  have he : (↑u.ratio:ℂ) * (↑(ℓ j) * E) = sectorTip k (widths u.Γ j) := by
    rw [← mul_assoc,← ofReal_mul,← u.lengths_eq]
    rfl
  have hb (t : ℝ) : 1 / B ((t:ℂ)*(↑(ℓ j)*E)) = a⁻¹ * (1/u.d.axis j t) := by
    rw [show B ((t:ℂ)*(↑(ℓ j)*E)) =
        a * (u.d j).A ((t:ℂ) * sectorTip k (widths u.Γ j)) from by
      unfold B
      rw [mul_left_comm (u.ratio:ℂ),he]]
    simp only [Cycle.axis,one_div,mul_inv]
  simp_rw [hb]
  rw [integral_const_mul,Cycle.axisIntegral,u.lengths_eq,ofReal_mul,common]
  field_simp [ofReal_ne_zero.mpr u.ratio_pos.ne']

theorem seam_eq (a : ℂ) (j : Fin (k+1)) :
    u.seamValue a j = u.common a * rayMoment (u.Γ j) 0 := by
  have he := integral_comp_mul_left_Ioi (fun s => 1/u.Γ j s) 0 u.ratio_pos
  rw [mul_zero,Complex.real_smul,ofReal_inv] at he
  simp only [seamValue,seam,one_div,mul_inv,integral_const_mul,common,rayMoment,sub_zero]
  simp only [one_div] at he
  rw [he,mul_assoc]

end Surface
end
end HeunSpectralTrees.Finite
