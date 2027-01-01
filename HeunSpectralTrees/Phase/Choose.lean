module

public import HeunSpectralTrees.Phase.Cap16
public import HeunSpectralTrees.Phase.Cap21
public import HeunSpectralTrees.Phase.Cap24
public import HeunSpectralTrees.Phase.Cap28
public import HeunSpectralTrees.Phase.Cap32
public import HeunSpectralTrees.Phase.Cap36
public import HeunSpectralTrees.Phase.Cap40
public import HeunSpectralTrees.Phase.Cap44
public import HeunSpectralTrees.Phase.Cap48
public import HeunSpectralTrees.Finite.HighProfiles

@[expose] public section

/-! The caps required by the six rows of the four-variable estimate. -/

namespace HeunSpectralTrees.Phase
open HeunSpectralTrees.Finite.High Cells

theorem choose_bound {k : ℕ} (s : Profile k) (i : Fin 6) (hi : (constants i).HasOrder k)
    {Y : ℝ} (h : Y ≤ 1050/1000)
    (small : ∀ {m K U : ℕ} {half : Bool}, Certified m K U half → 0 < m → m ≤ k → 0 < K →
      (k:ℝ)*s.p ≤ (K:ℝ)/4 → (half = true → 4 ≤ (k:ℝ)*s.p) → Y ≤ (U:ℝ)/1000) :
    Y ≤ (s.datum i hi).U := by
  change Y ≤ if s.p ≤ 1050/1000 ∧ (constants i).U = 837 then 823/1000
    else ((constants i).U:ℝ)/1000
  have hk := s.hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkp : (k:ℝ)*s.p ≤ (k:ℝ)+1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hk').mp s.hp'
  rcases le_total ((k:ℝ)*s.p) 4 with h₀|h₀
  · have hy := small check16 (by decide) hk (by decide) (by norm_num; exact h₀)
      (by intro h; contradiction)
    have h₁ : (823:ℝ) ≤ (constants i).U :=
      by exact_mod_cast (Coefficients.constants_bounds i).2.1
    norm_num at hy
    split <;> linarith
  obtain ⟨i,hi'⟩ := i
  interval_cases i <;> norm_num [Coefficients.HasOrder,constants] at hi ⊢
  · have e : k = 5 := by omega
    subst k
    norm_num at h₀ hkp
    split
    · rename_i h₁
      exact small check21 (by decide) le_rfl (by decide) (by norm_num; linarith)
        (by intro; norm_num; linarith)
    · exact small check24 (by decide) le_rfl (by decide) (by norm_num; linarith)
        (by intro; norm_num; linarith)
  · rcases (show k=6 ∨ k=7 by omega) with h₆|h₇
    · have hy := small check28 (by decide) h₆.ge (by decide)
        (by have he : (k:ℝ) = 6 := by exact_mod_cast h₆
            rw [he] at hkp ⊢; norm_num at hkp ⊢; linarith) (fun _ => h₀)
      norm_num at hy
      linarith
    · have hy := small check32 (by decide) h₇.ge (by decide)
        (by have he : (k:ℝ) = 7 := by exact_mod_cast h₇
            rw [he] at hkp ⊢; norm_num at hkp ⊢; linarith) (fun _ => h₀)
      norm_num at hy
      linarith
  · rcases (show k=8 ∨ k=9 ∨ k=10 by omega) with h₈|h₉|h₁₀
    · have hy := small check36 (by decide) h₈.ge (by decide)
        (by have he : (k:ℝ) = 8 := by exact_mod_cast h₈
            rw [he] at hkp ⊢; norm_num at hkp ⊢; linarith) (fun _ => h₀)
      norm_num at hy
      linarith
    · have hy := small check40 (by decide) h₉.ge (by decide)
        (by have he : (k:ℝ) = 9 := by exact_mod_cast h₉
            rw [he] at hkp ⊢; norm_num at hkp ⊢; linarith) (fun _ => h₀)
      norm_num at hy
      linarith
    · have hy := small check44 (by decide) h₁₀.ge (by decide)
        (by have he : (k:ℝ) = 10 := by exact_mod_cast h₁₀
            rw [he] at hkp ⊢; norm_num at hkp ⊢; linarith) (fun _ => h₀)
      norm_num at hy
      linarith
  · linarith
  · linarith
  · linarith

end HeunSpectralTrees.Phase
