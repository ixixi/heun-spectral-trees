module

public import HeunSpectralTrees.Finite.HighSectorMap

@[expose] public section

/-! # Choosing a representative of the derivative at the seams -/

namespace HeunSpectralTrees.Finite.High

open Real Set Filter Topology MeasureTheory Velocity

noncomputable section

structure Exceptional where
  points : ℝ → Finset ℝ
  stable : ∀ t y, y ∉ points t → ∀ᶠ s in 𝓝 t, y ∉ points s

theorem Exceptional.ae (E : Exceptional) (t : ℝ) :
    ∀ᵐ w ∂Velocity.turn, 2*π*w ∉ E.points t := by
  have hn := ((E.points t).finite_toSet.countable.image (fun y => y/(2*π))).ae_notMem Velocity.turn
  filter_upwards [hn] with w hw h
  exact hw ⟨2*π*w,h,mul_div_cancel_left₀ _ (by positivity)⟩

namespace Transported

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}
    (u : Transported v) (E : Exceptional)

open scoped Classical in
def representative (t y : ℝ) : ℂ :=
  if y ∈ E.points t then -Complex.I*u.G t y else u.d t y

theorem off_seam {t y : ℝ} (h : y ∉ E.points t) :
    u.representative E t y = u.d t y := ite_eq_right h

theorem on_seam {t y : ℝ} (h : y ∈ E.points t) :
    u.representative E t y = -Complex.I*u.G t y := ite_eq_left h

theorem adjust_regular (B : ℂ →L[ℝ] ℝ) (hB : ∀ z, |B z| ≤ ‖z‖)
    (hv : Velocity.Regular (fun t y => B (u.G t y)) (fun t y => B (u.d t y))
      (fun t y => B (evolve v u.G u.d t y))) :
    Velocity.Regular (fun t y => B (u.G t y)) (fun t y => B (u.representative E t y))
      (fun t y => B (evolve v u.G (u.representative E) t y)) := by
  refine ⟨hv.period,hv.lipschitz,?_,?_⟩
  · intro t
    filter_upwards [hv.ae t,E.ae t] with w hw he
    rw [evolve,u.off_seam E he]
    refine ⟨hw.1,hw.2.1,hw.2.2.congr ?_⟩
    filter_upwards [E.stable t _ he] with s hs
    rw [u.off_seam E hs]
  · intro t
    obtain ⟨L,hL,hl⟩ := hv.loc t
    refine ⟨max u.M L,hL.trans (le_max_right _ _),?_⟩
    filter_upwards [hl] with s hs w hw
    refine ⟨?_,(hs w hw).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
    by_cases he : 2*π*w ∈ E.points s
    · rw [u.on_seam E he]
      apply (hB _).trans
      rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
      exact (u.bounded _ _).trans (le_max_left _ _)
    rw [u.off_seam E he]
    exact (hs w hw).1.trans (le_max_right _ _)

def adjusted : Transported v where
  G := u.G
  d := u.representative E
  M := u.M
  continuous := u.continuous
  bounded := u.bounded
  re := u.adjust_regular E Complex.reCLM Complex.abs_re_le_norm u.re
  im := u.adjust_regular E Complex.imCLM Complex.abs_im_le_norm u.im
  pieces t := by
    classical
    obtain ⟨C,hC⟩ := u.pieces t
    refine ⟨C ∪ E.points t,?_⟩
    intro y hy he
    have hn : y ∉ E.points t := fun h => he (Finset.mem_union_right _ h)
    rw [u.off_seam E hn]
    exact hC _ hy fun h => he (Finset.mem_union_left _ h)

end Transported

end
end HeunSpectralTrees.Finite.High
