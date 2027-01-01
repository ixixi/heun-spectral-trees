module

public import HeunSpectralTrees.Finite.HighHalfClosure
public import HeunSpectralTrees.Finite.HighInverse

@[expose] public section

/-! # Inverting the physical coordinate on both halves -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {r : ℝ} {t : ℂ} {A B : ℂ → ℂ}

theorem real_land (hk : 2 < k) (hr : 0 < r) {s : ℝ} (hs : 0 < s) : (s:ℂ) ∈ land k r := by
  let x := chi (by omega : 0 < k) hr (Real.log s)
  have hz : (x:ℂ) ∈ enclosed k := by simpa [enclosed] using (show (0:ℝ) ≤ π/k by positivity)
  have he : U k r x = s := by dsimp [x]; rw [U_real,length_chi,Real.exp_log hs]
  exact he ▸ U_land hk hr hz

theorem H_land (k : ℕ) (r : ℝ) : H k r ⊆ land k r := by
  intro w hw
  exact ⟨subset_closure hw,fun he => hw.1.ne' (by rw [show w = 0 from he,zero_im])⟩

def inverseAt (t : ℂ) (A : ℂ → ℂ) (w : ℂ) := 1/(A w-t)

theorem Pair.reciprocal (hk : 2 < k) (hr : 0 < r) (h : Pair k r A B)
    (hn : ∀ w ∈ land k r, A w ≠ t ∧ B (conj w) ≠ t) :
    Halves k r (inverseAt t A) (inverseAt t B) := by
  have ha : ∀ w ∈ land k r, A w-t ≠ 0 := fun w hw => sub_ne_zero.mpr (hn _ hw).1
  have hb : ∀ w ∈ conj '' land k r, B w-t ≠ 0 := by
    rintro _ ⟨w,hw,rfl⟩
    exact sub_ne_zero.mpr (hn _ hw).2
  have hb' (s : ℝ) (hs : 0 < s) : B s-t ≠ 0 := hb _ ⟨_,real_land hk hr hs,conj_ofReal _⟩
  refine ⟨⟨continuousOn_const.div (h.left.sub continuousOn_const) ha,
    continuousOn_const.div (h.right.sub continuousOn_const) hb,
    ?_,?_,?_,?_,?_⟩,?_⟩
  · exact (differentiableOn_const _).div (h.left_inner.sub (differentiableOn_const _))
      (fun _ hw => ha _ (H_land _ _ hw))
  · exact (differentiableOn_const _).div (h.right_inner.sub (differentiableOn_const _))
      (fun _ hw => hb _ (image_mono (H_land _ _) hw))
  · exact fun s hs => analyticAt_const.div ((h.left_seam s hs).sub analyticAt_const)
      (ha _ (real_land hk hr hs))
  · exact fun s hs => analyticAt_const.div ((h.right_seam s hs).sub analyticAt_const) (hb' s hs)
  · intro w hw
    rw [inverseAt,inverseAt,h.agree _ hw]
  exact fun w hw => ⟨div_ne_zero one_ne_zero (ha _ hw), div_ne_zero one_ne_zero
    (hb _ (mem_image_of_mem _ hw))⟩

end
end HeunSpectralTrees.Finite.High.Strip
