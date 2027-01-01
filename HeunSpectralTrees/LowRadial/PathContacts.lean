module

public import HeunSpectralTrees.LowRadial.PathGerms
public import HeunSpectralTrees.Finite.LowForm

@[expose] public section

/-! # Real-analytic extension through both endpoints and finiteness of contacts -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low
noncomputable section

variable {k : ℕ}

namespace StarPath

variable {p : StarPath k} (b : p.Lengths)
include b

theorem Lengths.extension :
    ∃ Y : Fin (k+1) → ℝ → ℂ, (∀ j, AnalyticOnNhd ℝ (Y j) (Icc 0 1)) ∧
      ∀ j, ∀ t ∈ Icc (0:ℝ) 1, Y j t = p.X t j := by
  choose Y ha he using fun j => patch_interval
    (Y := fun u => p.X u j) (fun _ ht => b.germ ht j)
  exact ⟨Y,ha,fun j _ ht => he j ht⟩

theorem Lengths.finite (h : ∀ j l, j ≠ l → ¬ SameDirection (p.X 0 j) (p.X 0 l)) :
    {t ∈ Icc (0:ℝ) 1 | ∃ j l, j ≠ l ∧ SameDirection (p.X t j) (p.X t l)}.Finite := by
  obtain ⟨Y,ha,he⟩ := b.extension
  have hn : ∀ j, ∀ t ∈ Icc (0:ℝ) 1, Y j t ≠ 0 := by
    intro j t ht
    rw [he j t ht]
    exact p.nonzero t ht j
  have hi : ∀ j l, j ≠ l → ¬ SameDirection (Y j 0) (Y l 0) := by
    intro j l hjl
    simpa only [he j 0 (by simp),he l 0 (by simp)] using h j l hjl
  refine (finite_contacts Y ha hn hi).subset ?_
  rintro t ⟨ht,j,l,hjl,hu⟩
  exact ⟨ht,j,l,hjl,by rwa [he j t ht,he l t ht]⟩

omit b in
def lengths (p : StarPath k) (ℓ : Fin (k+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∃ c : ℂ, c ≠ 0 ∧ ∀ j,
      (p.arms t j).moment 0 = c * phase k (2*(j.val:ℤ)) * ↑((1-t)+t*ℓ j)) :
    p.Lengths where
  ℓ := ℓ
  ω j := phase k (2*(j.val:ℤ))
  positive := hℓ
  root := by simp [phase]
  periods := by simpa [blend] using h

omit b in
theorem contacts (p : StarPath k) (ℓ : Fin (k+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∃ c : ℂ, c ≠ 0 ∧ ∀ j,
      (p.arms t j).moment 0 = c * phase k (2*(j.val:ℤ)) * ↑((1-t)+t*ℓ j))
    (hu : ∀ j, ‖p.X 0 j‖ = 1) :
    {t ∈ Icc (0:ℝ) 1 | ∃ j l, j ≠ l ∧ SameDirection (p.X t j) (p.X t l)}.Finite := by
  refine (p.lengths ℓ hℓ h).finite ?_
  intro j l hjl hd
  obtain ⟨r,hr,he⟩ := (direction_iff (p.nonzero 0 (by simp) l)).mp hd
  have hn := congrArg norm he
  rw [norm_mul,hu,hu,norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_one] at hn
  rw [← hn,ofReal_one,one_mul] at he
  exact hjl (p.distinct 0 (by simp) he)

end StarPath
end
end HeunSpectralTrees.LowRadial
