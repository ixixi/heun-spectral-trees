module

public import HeunSpectralTrees.LowContact.Wedge
public import HeunSpectralTrees.Finite.HighSplice
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! # A fixed bounded wedge and uniqueness from the lower side -/

namespace HeunSpectralTrees.LowRadial
open Set Metric Filter Topology Complex LowContact.Hull HeunSpectralTrees.Finite.High.Strip
noncomputable section

variable {T : ℂ} {f g : ℂ → ℂ}

def chartRegion (T : ℂ) := W T ∩ ball (0:ℂ) 2

def crossed (T : ℂ) :=
  {z : ℂ | ht T z < 1 ∧ 0 < pos T z} ∩ ball (0:ℂ) 2

theorem crossed_open (T : ℂ) : IsOpen (crossed T) := by
  have hc : Continuous (ht T) := by unfold ht;fun_prop
  have hp : Continuous (pos T) := by unfold pos;fun_prop
  exact ((isOpen_lt hc continuous_const).inter (isOpen_lt continuous_const hp)).inter isOpen_ball

theorem crossed_convex (T : ℂ) : Convex ℝ (crossed T) := by
  refine Convex.inter ?_ (convex_ball _ _)
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb he
  have h (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with e|e
    · rw [← e,zero_mul,zero_add]
      exact mul_pos (by linarith) hv
    exact add_pos_of_pos_of_nonneg (mul_pos e hu) (mul_nonneg hb hv.le)
  have eq₁ : ht T (a • x + b • y) = a*ht T x+b*ht T y := by
    simp [ht,Complex.real_smul];ring
  have eq₂ : pos T (a • x + b • y) = a*pos T x+b*pos T y := by
    unfold pos;rw [eq₁];simp [Complex.real_smul];ring
  change ht _ _ < 1 ∧ 0 < pos _ _
  rw [eq₁,eq₂]
  exact ⟨by linarith [h _ _ (sub_pos.mpr hx) (sub_pos.mpr hy)],h _ _ hx' hy'⟩

theorem crossed_closed (h : 0 < T.im) {z : ℂ} (hz : z ∈ crossed T) (hi : 0 ≤ z.im) :
    z ∈ closure (chartRegion T) := by
  apply isOpen_ball.closure_inter
  refine ⟨?_,hz.2⟩
  rcases hi.eq_or_lt with hi|hi
  · have he : grid T z.re 0 = z := by apply Complex.ext <;> simp [grid,← hi]
    have hp := hz.1.2
    simp [pos,ht,← hi] at hp
    exact he ▸ grid_closed h.ne' hp.le (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
  exact subset_closure ⟨div_pos hi h,hz.1⟩

theorem chart_axis (h : T.im ≠ 0) (ht : ‖T‖ = 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (s:ℂ)*T ∈ closure (chartRegion T) := by
  apply isOpen_ball.closure_inter
  refine ⟨by simpa [grid] using grid_closed h (le_refl 0) hs,mem_ball_zero_iff.mpr ?_⟩
  rw [norm_mul,ht,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact hs.2.trans_lt one_lt_two

end
end HeunSpectralTrees.LowRadial
