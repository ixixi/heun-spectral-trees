module

public import HeunSpectralTrees.Finite.LowReturn
public import HeunSpectralTrees.LowContact.Exchanged

@[expose] public section

/-! # Rotation, reflection and scale on the exchanged side -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion.Broken Set
open scoped Real ComplexConjugate

noncomputable section

def view (b : Bool) : ℂ ≃+* ℂ := if b then RingEquiv.refl _ else starRingAut

def site (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) : ℂ :=
  view b (tips q (index b i j) / tips q (index b i 3))

theorem view_true (z : ℂ) : view true z = z := rfl
theorem view_false (z : ℂ) : view false z = conj z := rfl

theorem view_real (b : Bool) (r : ℝ) : view b (r:ℂ) = r := by
  cases b <;> simp [view_false,view_true]

theorem step_site (b : Bool) (i j : Label) :
    if b then index b i (j+1) = edge b i j + 1 else index b i j = edge b i j + 1 := by
  revert b i j
  decide +kernel

theorem site_ne (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) : site b i q j ≠ 0 :=
  (map_ne_zero (view b)).mpr (div_ne_zero (tips_ne q _) (tips_ne q _))

theorem anchor (b : Bool) (i : Label) (q : ListOfLogs) :
    site b i q 3 = 1 := by rw [site,div_self (tips_ne q _),map_one]

theorem site_injective (b : Bool) (i : Label) {q : ListOfLogs} (hg : Good q) :
    Function.Injective (site b i q) := by
  intro j l he
  have hidx : ∀ (b : Bool) (i j l : Label), index b i j = index b i l → j = l := by
    decide +kernel
  exact hidx b i j l (hg.distinct ((div_left_inj' (tips_ne q _)).mp ((view b).injective he)))

theorem site_project (b : Bool) (i : Label) (q : ListOfLogs) :
    (site b i q 2).re = project b i q := by
  cases b <;> rfl

theorem exp_phase (z : ℂ) : Phase (Complex.exp z) (z.im/π) := by
  refine ⟨Complex.exp_ne_zero _,?_⟩
  rw [Complex.norm_exp,Complex.ofReal_exp,LowContact.turn,mul_div_cancel₀ _ Real.pi_pos.ne',
    ← Complex.exp_add,Complex.re_add_im]

theorem conjugate_phase {z : ℂ} {a : ℝ} (h : Phase z a) : Phase (conj z) (-a) := by
  refine ⟨by simpa using h.1,?_⟩
  rw [Complex.norm_conj,turn_neg]
  exact by simpa only [map_mul,Complex.conj_ofReal] using congrArg conj h.2

theorem gap_phase (q : ListOfLogs) (i : Label) :
    Phase (tips q (i+1)/tips q i) (LowRadial.gap q i/π) := by
  have h := exp_phase (q (i+1)+jump i-q i)
  rw [Complex.exp_sub,Complex.exp_add,jump_exp,mul_one,
    Complex.sub_im,Complex.add_im,jump_im,add_sub_right_comm] at h
  exact h

theorem site_step (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) :
    Phase (site b i q (j+1)/site b i q j) (width b i q j) := by
  rw [site,site,← map_div₀,div_div_div_cancel_right₀ (tips_ne q _),width]
  have hp := gap_phase q (edge b i j)
  have he := step_site b i j
  cases b
  · rw [view_false,show index false i j = edge false i j + 1 from he]
    have h := conjugate_phase hp.inv
    rw [neg_neg,inv_div] at h
    exact h
  rw [view_true,show index true i (j+1) = edge true i j + 1 from he]
  exact hp

end
end HeunSpectralTrees.Finite.Low.Five
