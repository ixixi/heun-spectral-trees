module
public import HeunSpectralTrees.LowContact.BranchLog
public import HeunSpectralTrees.LowContact.WedgeRim
import Mathlib.Tactic.Linarith

/-! # The two logarithm branches give the signed pole contribution -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology


def orientation (T : ℂ) : ℂ := if 0 < T.im then 1 else -1

variable {T a : ℂ} {R : ℝ}

theorem switch_above {z : ℂ} (h : 0 < z.im) :
    Complex.log (-z) = Complex.log z - π*Complex.I := by
  apply Complex.ext <;> simp [Complex.log_re,Complex.log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]

theorem switch_below {z : ℂ} (h : z.im < 0) :
    Complex.log (-z) = Complex.log z + π*Complex.I := by
  apply Complex.ext <;> simp [Complex.log_re,Complex.log_im,Complex.arg_neg_eq_arg_add_pi_of_im_neg h]

theorem pole_branch (h : T.im ≠ 0) (ha : a ∈ W T) :
    Complex.log (T-a) - Complex.log (0-a) -
      (Complex.log (-1*(T-a))-Complex.log (-1*(0-a))) =
    orientation T * (2*π*Complex.I) := by
  simp only [neg_one_mul]
  rcases lt_or_gt_of_ne h with e|e
  · have hl : a.im < 0 := by simpa using (lt_div_iff_of_neg e).mp ha.1
    have hu := (div_lt_iff_of_neg e).mp ha.2.1
    have h₀ : 0 < ((0:ℂ)-a).im := by simp [hl]
    have h₁ : (T-a).im < 0 := by simp only [Complex.sub_im];linarith
    rw [orientation,ite_eq_right e.not_gt,switch_below h₁,switch_above h₀];ring
  · have hl := (div_pos_iff_of_pos_right e).mp ha.1
    have hu := (div_lt_iff₀ e).mp ha.2.1
    have h₀ : ((0:ℂ)-a).im < 0 := by simp [hl]
    have h₁ : 0 < (T-a).im := by simp only [Complex.sub_im];linarith
    rw [orientation,ite_eq_left e,switch_above h₁,switch_below h₀];ring

theorem rim_kernel (h : T.im ≠ 0) (ha : a ∈ W T) (hr : pos T a < R) :
    rim (kernel a) T R = orientation T * (2*π*Complex.I) := by
  have gr (u v : ℝ) (he : (grid T u v).im=a.im) :
      v=ht T a ∧ (grid T u v).re - a.re=u-pos T a := by
    have hh : ht T (grid T u v)=ht T a := by rw [ht,ht,he]
    obtain ⟨h₁,h₂⟩ := grid_coord h u v
    refine ⟨h₁.symm.trans hh,?_⟩
    unfold pos at h₂ ⊢
    rw [hh] at h₂
    linarith
  have slit (u v : ℝ) (hv : v ≠ ht T a ∨ pos T a < u) :
      1*(grid T u v-a) ∈ Complex.slitPlane := by
    rw [one_mul]
    by_cases he : (grid T u v).im=a.im
    · exact Or.inl (by
        rw [Complex.sub_re,(gr u v he).2]
        exact sub_pos.mpr (hv.resolve_left fun f => f (gr u v he).1))
    exact Or.inr (by rw [Complex.sub_im];exact sub_ne_zero.mpr he)
  have h₀ : ∀ t ∈ time, 1*(side 0 R t-a) ∈ Complex.slitPlane :=
    fun t _ => by rw [side_ground T];exact slit _ _ (Or.inl ha.1.ne)
  have h₁ : ∀ t ∈ time, 1*(side R (T+R) t-a) ∈ Complex.slitPlane :=
    fun t _ => by rw [side_end];exact slit _ _ (Or.inr hr)
  have h₂ : ∀ t ∈ time, 1*(side T (T+R) t-a) ∈ Complex.slitPlane :=
    fun t _ => by rw [side_roof];exact slit _ _ (Or.inl ha.2.1.ne')
  have h₃ : ∀ t ∈ time, -1*(side 0 T t-a) ∈ Complex.slitPlane := by
    intro t _
    rw [side_axis,neg_one_mul]
    by_cases he : (grid T 0 t).im=a.im
    · exact Or.inl (by rw [Complex.neg_re,Complex.sub_re,(gr _ _ he).2,zero_sub,neg_neg];exact ha.2.2)
    exact Or.inr (by rw [Complex.neg_im,Complex.sub_im];exact neg_ne_zero.mpr (sub_ne_zero.mpr he))
  rw [rim,edge_log one_ne_zero h₀,edge_log one_ne_zero h₁,edge_log one_ne_zero h₂,
    edge_log (neg_ne_zero.mpr one_ne_zero) h₃,← pole_branch h ha]
  simp only [one_mul];ring

end HeunSpectralTrees.LowContact.Hull
