module

public import HeunSpectralTrees.LowRadial.PhysicalAxis
public import HeunSpectralTrees.LowRadial.JointChartPower

@[expose] public section

/-! # A common domain for the changing physical wedges -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry HeunSpectralTrees.Finite HeunSpectralTrees.Finite.High.Strip
open LowContact.Hull
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}
    {d : Cycle Γ}

def chartDir (k : ℕ) := Complex.exp ((↑(Real.pi/k:ℝ):ℂ)*Complex.I)

theorem chartDir_norm (k : ℕ) : ‖chartDir k‖ = 1 := by rw [chartDir,Complex.norm_exp];simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,mul_zero,zero_mul,sub_zero,Real.exp_zero]

theorem chartDir_positive (hk : 2 ≤ k) : 0 < (chartDir k).im := by
  rw [show chartDir k = apexTip k 1 by simp [chartDir,apexTip],apexTip_im,one_mul]
  exact tip_sine hk

theorem wedge_scale {l : ℝ} (hl : 0 < l) {T : ℂ} :
    MapsTo (fun z => (l:ℂ)*z) (W T) (W ((l:ℂ)*T)) := by
  intro z hz
  have he : ht ((l:ℂ)*T) ((l:ℂ)*z) = ht T z := by
    simpa only [ht,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using
      mul_div_mul_left z.im T.im hl.ne'
  have hp : pos ((l:ℂ)*T) ((l:ℂ)*z) = l * pos T z := by
    simp [pos,he]
    ring
  exact ⟨by rw [he];exact hz.1,by rw [he];exact hz.2.1,by rw [hp];exact mul_pos hl hz.2.2⟩

theorem chart_maps (h : Fan X Γ) (i : Fin (k+1)) :
    MapsTo (fun z => (lengths Γ i:ℂ)*z) (chartRegion (chartDir k)) (H k (radii Γ i)) := by
  rw [show H k (radii Γ i) = W (sectorTip k (widths Γ i)) from
    (sector_shape h.order (h.widths_pos i)).symm]
  exact (wedge_scale (T := chartDir k) (h.lengths_pos i)).mono_left inter_subset_left

def rescaledChart (d : Cycle Γ) (i : Fin (k+1)) (z : ℂ) :=
  (d i).A ((lengths Γ i:ℂ)*z)

theorem rescaled_closed (h : Fan X Γ) (i : Fin (k+1)) :
    ContinuousOn (rescaledChart d i) (closure (chartRegion (chartDir k))) :=
  (d i).first.closed.comp (f := fun z => (lengths Γ i:ℂ)*z) (by fun_prop)
    ((chart_maps h i).closure (by fun_prop))

theorem rescaled_seam (h : Fan X Γ) (i : Fin (k+1)) {x : ℝ} (hx : 0 ≤ x) :
    rescaledChart d i x = Γ i (lengths Γ i * x) := by
  rw [rescaledChart,← Complex.ofReal_mul,(d i).lower _ (mul_nonneg (h.lengths_pos i).le hx)]
  rfl

theorem rescaled_axis (d : Cycle Γ) (i : Fin (k+1)) (s : ℝ) :
    rescaledChart d i ((s:ℂ)*chartDir k) = d.axis i s := by
  unfold rescaledChart Cycle.axis
  rw [mul_left_comm]
  rfl

theorem rescaled_deriv (h : Fan X Γ) (i : Fin (k+1)) {z : ℂ} (hz : z ∈ chartRegion (chartDir k)) :
    HasDerivAt (rescaledChart d i) (deriv (d i).A ((lengths Γ i:ℂ)*z) * lengths Γ i) z := by
  have ho : IsOpen (H k (radii Γ i)) := (sector_shape h.order (h.widths_pos i)) ▸ open_W _
  have hd := (d i).first.reg.differentiableAt (ho.mem_nhds (chart_maps h i hz))
  simpa only [Function.comp_def,mul_one] using!
    hd.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul (lengths Γ i:ℂ))

end
end HeunSpectralTrees.LowRadial
