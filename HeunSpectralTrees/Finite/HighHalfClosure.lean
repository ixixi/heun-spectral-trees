module

public import HeunSpectralTrees.Finite.HighSchwarzOnto
public import HeunSpectralTrees.Finite.HighTipDirection

@[expose] public section

/-! # The finite boundary of the half-sector, excluding the apex -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {r : ℝ} {z : ℂ}

def land (k : ℕ) (r : ℝ) := closure (H k r) \ {0}

def top (k : ℕ) (r : ℝ) :=
  {w ∈ land k r | w.im = r*π/k ∨ oblique k w = 0}

structure Pair (k : ℕ) (r : ℝ) (A B : ℂ → ℂ) : Prop where
  left : ContinuousOn A (land k r)
  right : ContinuousOn B (conj '' land k r)
  left_inner : DifferentiableOn ℂ A (H k r)
  right_inner : DifferentiableOn ℂ B (conj '' H k r)
  left_seam : ∀ s : ℝ, 0 < s → AnalyticAt ℂ A s
  right_seam : ∀ s : ℝ, 0 < s → AnalyticAt ℂ B s
  agree : ∀ w ∈ top k r, A w = B (conj w)

structure Halves (k : ℕ) (r : ℝ) (A B : ℂ → ℂ) : Prop extends Pair k r A B where
  nonzero : ∀ w ∈ land k r, A w ≠ 0 ∧ B (conj w) ≠ 0

theorem U_nonzero (hk : 2 < k) (hr : 0 < r) (hz : z ∈ enclosed k) : U k r z ≠ 0 := by
  rw [← re_add_im z]
  rcases hz.1.eq_or_lt with he|he
  · rw [← he,ofReal_zero,zero_mul,add_zero,U_real]
    exact ofReal_ne_zero.mpr (arclength_pos (by omega) hr _).ne'
  have hh := increasing_height hk hr z.re (left_mem_Icc.mpr (he.le.trans hz.2)) hz he
  simp only [ofReal_zero,zero_mul,add_zero,U_real,ofReal_im] at hh
  exact fun h => hh.ne' (by rw [h,zero_im])

theorem U_land (hk : 2 < k) (hr : 0 < r) : MapsTo (U k r) (enclosed k) (land k r) := by
  intro z hz
  refine ⟨?_,U_nonzero hk hr hz⟩
  have hu : MapsTo (fun y : ℝ => U k r (z.re+y*I)) (Ioo 0 (π/k)) (H k r) :=
    fun y hy => U_maps hk hr (by simpa [slit])
  have h := hu.closure_of_continuousOn (by
    rw [closure_Ioo (show (0:ℝ) < π/k by positivity).ne]
    exact U_along (by omega) hr z.re)
  rw [closure_Ioo (show (0:ℝ) < π/k by positivity).ne] at h
  simpa only [re_add_im] using (h (show z.im ∈ Icc _ _ from hz))

theorem U_boundary (hk : 2 < k) (hr : 0 < r) (hz : z.im = π/k) :
    U k r z ∈ top k r := by
  have hh : 1 < k := by omega
  have hz' : z ∈ enclosed k := by simpa [enclosed,hz] using (show (0:ℝ) ≤ π/k by positivity)
  refine ⟨U_land hk hr hz',?_⟩
  have h : (z.re:ℂ)+(π/k:ℝ)*I = z := by rw [← hz,re_add_im]
  rcases le_total 0 z.re with hx | hx
  · exact Or.inl (by rw [← h,U_horizontal_im hh hr hx,tip_height hh hr])
  exact Or.inr (by rw [← h,U_slant hh hr hx])

end
end HeunSpectralTrees.Finite.High.Strip
