module

public import HeunSpectralTrees.LowRadial.Ordered
public import HeunSpectralTrees.LowRadial.LiftOrder

@[expose] public section

/-! # Crossing an inner point changes the phase by one step -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low
open scoped Real
noncomputable section

variable {k m : ℕ} {Q : Fin (k+1) → ℂ} {i j s p q : Fin (k+1)} {t x : ℝ}

theorem tilt_order (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) {p q : Fin (k+1)}
    (h : lifted Q s p = lifted Q s q) :
    tilt Q (s+p) (s+q) = if p < q then π/2 else -(π/2) := by
  unfold tilt
  unfold lifted at h
  have hv : ∀ r : Fin (k+1), (s+r).val =
      if wrap s r then s.val+r.val-(k+1) else s.val+r.val := by
    intro r
    split_ifs with e
    · exact do_wrap e
    exact no_wrap e
  have hp := hv p
  have hq := hv q
  split_ifs at h hp hq ⊢ <;> unfold wrap at * <;> first | omega | linarith only [h]

theorem tilt_same {b : ℂ} (hQ : Good Q) (hm : 1 ≤ m) (hm' : m ≤ k) (hr : Rays Q s m b)
    (h : (p.val < m) ↔ (q.val < m)) :
    tilt Q (s+p) (s+q) = if p < q then π/2 else -(π/2) := by
  apply tilt_order
  rw [rays_angles hQ hm hm' hr,rays_angles hQ hm hm' hr,if_congr h rfl rfl]

theorem sheet_as_log (e : side Q i j t = (x:ℂ)) (hx : x ≠ 0)
    (b : ℝ) (h : tilt Q i j + (turned Q i j t).arg = b) :
    sheet Q i j t = exp ((-(b/(k:ℝ)):ℝ)*I) * (↑(|x|^(-((k:ℝ)⁻¹))):ℂ) := by
  have hn : side Q i j t ≠ 0 := by rw [e]; exact_mod_cast hx
  have hh : ‖turned Q i j t‖ = |x| := by
    rw [turned,e,norm_mul,norm_exp];simp
  rw [sheet,cpow_def_of_ne_zero (turned_ne hn),Complex.log,hh,← exp_add,
    Real.rpow_def_of_pos (abs_pos.mpr hx),ofReal_exp,← exp_add]
  rw [← h]
  congr 1
  push_cast
  ring

theorem sheet_positive (hQ : Good Q) (e : side Q i j t = (x:ℂ))
    (hx : 0 < x) : sheet Q i j t = (↑(|x|^(-((k:ℝ)⁻¹))):ℂ) := by
  have h : (turned Q i j t).arg = -(tilt Q i j) := by
    rw [turned,e,arg_mul_real hx,show -((tilt Q i j:ℂ)*I) =
      ((-tilt Q i j:ℝ):ℂ)*I by simp]
    obtain ⟨hl,hu⟩ := abs_le.mp (tilt_bound hQ i j)
    rw [← log_im,log_exp] <;> simp only [mul_I_im,ofReal_re] <;> linarith [Real.pi_pos]
  rw [sheet_as_log e hx.ne' 0 (by rw [h,add_neg_cancel])]
  simp

theorem sheet_upper (e : side Q i j t = (x:ℂ)) (hx : x < 0)
    (h : tilt Q i j = -(π/2)) :
    sheet Q i j t = phase k 1 * (↑(|x|^(-((k:ℝ)⁻¹))):ℂ) := by
  have hw : turned Q i j t = I*(x:ℂ) := by
    rw [turned,e,h,ofReal_neg,neg_mul,neg_neg,ofReal_div,ofReal_ofNat]
    rw [exp_pi_div_two_mul_I]
  have ha : (turned Q i j t).arg = -(π/2) := by
    rw [hw,arg_eq_neg_pi_div_two_iff]; simp [hx]
  rw [sheet_as_log e hx.ne (-π) (by rw [ha,h];ring)]
  simp [phase,angle,neg_div]

theorem sheet_lower (e : side Q i j t = (x:ℂ)) (hx : x < 0)
    (h : tilt Q i j = π/2) :
    sheet Q i j t = phase k (-1) * (↑(|x|^(-((k:ℝ)⁻¹))):ℂ) := by
  have hw : turned Q i j t = -I*(x:ℂ) := by
    rw [turned,e,h,ofReal_div,ofReal_ofNat,exp_neg,
      exp_pi_div_two_mul_I,inv_I]
  have ha : (turned Q i j t).arg = π/2 := by
    rw [hw,arg_eq_pi_div_two_iff]; simp [hx]
  rw [sheet_as_log e hx.ne π (by rw [ha,h];ring)]
  simp [phase,angle]

end
end HeunSpectralTrees.LowRadial
