module

public import HeunSpectralTrees.Geometry.FiniteDistance
import Mathlib.Tactic.Linarith

/-! # Concatenation of comparison arcs -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Set MeasureTheory Polynomial
open scoped Interval

section

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {s t : ℝ} {f g : ℝ → A}

/-- The value at the breakpoint is taken from the incoming arc. -/
def splice (s : ℝ) (f g : ℝ → A) (x : ℝ) := if x ≤ s then f x else g (x-s)

theorem splice_initial (s : ℝ) (f g : ℝ → A) (x : ℝ) (hx : x ∈ Icc 0 s) :
    (∫ u in (0 : ℝ)..x, splice s f g u) = ∫ u in (0 : ℝ)..x, f u := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  intro y hy
  exact ite_eq_left (hy.2.trans hx.2)

omit [NormedSpace ℝ A] in
theorem splice_parts (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 s) (hg : IntervalIntegrable g volume 0 t) :
    IntervalIntegrable (splice s f g) volume 0 s ∧
    IntervalIntegrable (splice s f g) volume s (s+t) := by
  constructor
  · apply hf.congr
    rw [uIoc_of_le hs]
    exact fun _ hx => (ite_eq_left hx.2).symm
  · have hi := hg.comp_sub_right s
    rw [zero_add, add_comm t] at hi
    apply hi.congr
    rw [uIoc_of_le (le_add_of_nonneg_right ht)]
    exact fun _ hx => (ite_eq_right hx.1.not_ge).symm

theorem splice_terminal (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 s) (hg : IntervalIntegrable g volume 0 t)
    (x : ℝ) (hx : x ∈ Icc s (s+t)) :
    (∫ u in (0 : ℝ)..x, splice s f g u) =
      (∫ u in (0 : ℝ)..s, f u) + ∫ u in (0 : ℝ)..(x-s), g u := by
  obtain ⟨h₁,h₂⟩ := splice_parts hs ht hf hg
  have h₃ : IntervalIntegrable (splice s f g) volume s x := by
    apply h₂.mono_set
    rw [uIcc_of_le hx.1, uIcc_of_le (le_add_of_nonneg_right ht)]
    exact Icc_subset_Icc le_rfl hx.2
  have he : (∫ u in s..x, splice s f g u) = ∫ u in s..x, g (u-s) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hx.1]
    exact Filter.Eventually.of_forall fun _ hu => ite_eq_right hu.1.not_ge
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₃,
    splice_initial s f g s ⟨hs,le_rfl⟩, he, intervalIntegral.integral_comp_sub_right g s,
    sub_self]

end

variable {k : ℕ} {Q : Polynomial ℂ} {t z y w : ℂ}

theorem concat_cost {r u : ℝ}
    (hzy : r ∈ pathCosts k Q t z {y}) (hyw : u ∈ pathCosts k Q t y {w}) :
    r + u ∈ pathCosts k Q t z {w} := by
  obtain ⟨a, f, ha, hf, hy, hF, hr⟩ := hzy
  obtain ⟨b, g, hb, hg, hw, hG, hu⟩ := hyw
  let F := fun x => density k Q t (z + ∫ v in (0 : ℝ)..x, f v) * ‖f x‖
  let G := fun x => density k Q t (y + ∫ v in (0 : ℝ)..x, g v) * ‖g x‖
  let H := fun x => density k Q t (z + ∫ v in (0 : ℝ)..x, splice a f g v) *
    ‖splice a f g x‖
  change IntervalIntegrable F volume 0 a at hF
  change IntervalIntegrable G volume 0 b at hG
  have hfin := mem_singleton_iff.mp hy
  have hpos (x : ℝ) (hx : x ∈ Icc a (a+b)) :
      z + (∫ v in (0 : ℝ)..x, splice a f g v) = y + ∫ v in (0 : ℝ)..(x-a), g v := by
    rw [splice_terminal ha hb hf hg x hx, ← add_assoc, hfin]
  have heq : EqOn H (splice a F G) [[(0 : ℝ),a+b]] := by
    rw [uIcc_of_le (add_nonneg ha hb)]
    intro x hx
    unfold H
    by_cases hxa : x ≤ a
    · rw [splice_initial a f g x ⟨hx.1,hxa⟩]
      simp only [splice, hxa, ite_true, F]
    · rw [hpos x ⟨le_of_not_ge hxa,hx.2⟩]
      simp only [splice, hxa, ite_false, G]
  obtain ⟨h₁,h₂⟩ := splice_parts ha hb hf hg
  obtain ⟨h₃,h₄⟩ := splice_parts ha hb hF hG
  have hlast : a+b ∈ Icc a (a+b) := ⟨le_add_of_nonneg_right hb, le_rfl⟩
  refine ⟨a+b, splice a f g, add_nonneg ha hb, h₁.trans h₂, ?_, ?_, ?_⟩
  · rw [hpos (a+b) hlast, add_sub_cancel_left]
    exact hw
  · exact (h₃.trans h₄).congr (heq.symm.mono uIoc_subset_uIcc)
  · change r + u = ∫ v in (0 : ℝ)..(a+b), H v
    rw [intervalIntegral.integral_congr heq, splice_terminal ha hb hF hG _ hlast,
      add_sub_cancel_left, hr, hu]

theorem distanceTo_triangle (hk : 0 < k) (hd : Q.natDegree = k + 1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t z y w : ℂ) :
    distanceTo k Q t z {w} ≤ distanceTo k Q t z {y} + distanceTo k Q t y {w} := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (pathCosts_nonempty hk hd hm t z y)
  intro r hr
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  apply le_csInf (pathCosts_nonempty hk hd hm t y w)
  intro u hu
  rw [sub_le_iff_le_add, add_comm]
  exact distanceTo_le k Q t (concat_cost hr hu)

end HeunSpectralTrees.Geometry
