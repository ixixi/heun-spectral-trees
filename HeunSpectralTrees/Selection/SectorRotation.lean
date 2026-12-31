module

public import HeunSpectralTrees.Selection.SectorWinding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rotating one exterior direction to another within the same angular sector
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {ι : Type*} {B : ι → ℂ} {v v' : ℂ} {i j : ι}

theorem cutAngle_rotate {b : ℂ} (hb : ‖b‖ = 1)
    (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) (hne : v ≠ b) (hne' : v' ≠ b) :
    phase (cutAngle b v - cutAngle b v') * v = v' := by
  have hn : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  have hn' : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  rw [phase_sub,(cutAngle_spec hb hv hne).2.2,(cutAngle_spec hb hv' hne').2.2,
    div_div_div_cancel_left' _ _ hn,neg_div_neg_eq,div_mul_cancel₀ _ hn']

theorem cutAngle_skip {b : ℂ} (hb : ‖b‖ = 1) (hv : ‖v‖ = 1) (hne : v ≠ b)
    {s : ℝ} (hs : cutAngle b v - s ∈ Ioo (-π) π) : phase s * v ≠ b := by
  intro h
  have h₀ : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have he : phase (cutAngle b v - s) = phase π := by
    rw [phase_sub,(cutAngle_spec hb hv hne).2.2,← h,div_neg,mul_div_cancel_right₀ _ h₀,
      neg_div,div_self (phase_ne _),phase_pi]
  exact phase_gap_ne (show π - (cutAngle b v - s) ∈ Ioo 0 (2*π) by
    constructor <;> linarith [hs.1,hs.2]) he.symm

theorem sector_rotation (hB : ∀ l, ‖B l‖ = 1)
    (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1)
    (hne : ∀ l, v ≠ B l) (hne' : ∀ l, v' ≠ B l)
    (hmin : ∀ l, cutAngle (B i) v ≤ cutAngle (B l) v)
    (hmax : ∀ l, cutAngle (B l) v ≤ cutAngle (B j) v)
    (he : cutAngle (B i) v - cutAngle (B j) v =
      cutAngle (B i) v' - cutAngle (B j) v') :
    ∃ d : ℝ, phase d * v = v' ∧
      ∀ u ∈ Icc (0:ℝ) 1, ∀ l, phase (u*d) * v ≠ B l := by
  let d := cutAngle (B i) v - cutAngle (B i) v'
  refine ⟨d,cutAngle_rotate (hB i) hv hv' (hne i) (hne' i),?_⟩
  intro u hu l
  have h (l) := (cutAngle_spec (hB l) hv' (hne' l)).2.1
  have hh : cutAngle (B l) v - d ∈ Ioo (-π) π := by
    unfold d
    constructor
    · linarith [(h i).1,hmin l]
    · linarith [(h j).2,hmax l]
  apply cutAngle_skip (hB l) hv (hne l)
  have hc := convex_Ioo (𝕜 := ℝ) (-π) π ((cutAngle_spec (hB l) hv (hne l)).2.1)
    hh (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hc
  rwa [show cutAngle (B l) v - u*d =
    (1-u)*cutAngle (B l) v + u*(cutAngle (B l) v - d) by ring]

end HeunSpectralTrees.Selection
