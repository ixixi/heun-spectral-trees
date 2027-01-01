module

public import HeunSpectralTrees.Selection.GlueStraightAxis
public import HeunSpectralTrees.Selection.GlueRegularTips
public import HeunSpectralTrees.LowRadial.Rotation

@[expose] public section

/-! # Equal lengths force a regular star and a common radial parameter -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite

variable {X Y : Fin (k+1) → ℂ} {γ δ : Fin (k+1) → ℝ → ℂ}
    {j l : Fin (k+1)}

open HeunSpectralTrees.LowRadial HeunSpectralTrees.LowContact.Motion

variable {d : Cycle γ}

theorem regular_axes (h : Fan X γ) (d : Cycle γ) (hd : PhysicalEquation X d)
    (hl : ∀ i j, lengths γ i = lengths γ j) :
    (∀ j, d.tips j / d.tips 0 = Complex.exp (regular k j)) ∧
    ∃ r : ℝ → ℝ, ContinuousOn r unit ∧ (∀ s ∈ core, 0 < r s) ∧
      ∀ j, ∀ s ∈ core, d.axis j s = d.tips j * (r s:ℂ) := by
  have hr := rotate_axes h d hl (equal_length_rotation h hd hl)
  have he (j) : d.tips j = phase (j.val * step k) * d.tips 0 :=
    hr j 1 (by simp [unit])
  have hu := regular_polynomial (d.distinct h) he
  constructor
  · intro j
    rw [he j,mul_div_cancel_right₀ _ (d.nonzero h 0),phase]
    congr 1
    apply Complex.ext
    · rw [Complex.mul_re,Complex.ofReal_im,Complex.I_re,mul_zero,zero_mul,sub_zero];rfl
    · rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,mul_one,zero_mul,add_zero];rfl
  have hc : ContinuousOn (d.axis 0) unit := by
    have hdir := chartDir_positive h.order
    exact ((rescaled_closed (d:=d) h 0).comp (f:=fun t : ℝ ↦ (t:ℂ)*chartDir k)
      (by fun_prop) (fun _ ht ↦ chart_axis hdir.ne' (chartDir_norm k) ht)).congr
        (fun t _ ↦ (rescaled_axis d 0 t).symm)
  have hn : (rootPolynomial d.tips).eval 0 ≠ 0 := by
    rw [polynomial_tips h hd.tips]
    exact h.mark
  have ht : sectorTip k (widths γ 0) ≠ 0 := fun e ↦
    (sector_angle h.order (h.widths_pos 0)).ne' (by rw [e,Complex.zero_im])
  have hf := physical_axis h hd 0
  obtain ⟨r,hrc,hrp,hreq⟩ := axis_positive_factor hf hc
    (fun _ hs ↦ axis_real_ratio h.pos hf hc hu hn ht hs)
  refine ⟨r,hrc,hrp,fun j s hs ↦ ?_⟩
  rw [hr j s (mem_Icc_of_Ioo hs),hreq s hs,he j,mul_assoc]
  rfl

end HeunSpectralTrees.Selection
