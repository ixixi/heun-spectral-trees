module

public import HeunSpectralTrees.Periods.PFExtension
public import HeunSpectralTrees.Periods.OpenSide

/-! # Left and right Cauchy branches at a nonroot on a segment -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Selection Set Metric Complex
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t b x y : ℂ} {μ : Measure ℂ} [IsFiniteMeasure μ]

theorem line_branches (hk : 2 ≤ k) (ht : Q.eval t ≠ 0)
    (hs : μ.support ⊆ segment ℝ x y) (he : solvesExterior k Q μ)
    (h : t ∈ segment ℝ x y) (hb : b ≠ 0) (hv : y-x = I*b) :
    ∃ r > 0, ∃ L R : ℂ → ℂ,
      AnalyticOnNhd ℂ L (ball t r) ∧ AnalyticOnNhd ℂ R (ball t r) ∧
      (∀ z ∈ ball t r, pfOperator k Q L z = -1/((k:ℂ)-1) ∧
        pfOperator k Q R z = -1/((k:ℂ)-1) ∧ pfOperator k Q (L-R) z = 0) ∧
      (∀ z ∈ ball t r, ((z-t)/b).re < 0 → cauchy μ z = L z) ∧
      (∀ z ∈ ball t r, 0 < ((z-t)/b).re → cauchy μ z = R z) := by
  obtain ⟨r,hr,he'⟩ := pf_continuation hk ht
  obtain ⟨h₀,h₁,_⟩ := segment_geometry x y
  have h₂ := pf_off hs h₀ h₁ he
  have h₃ := segment_line h hb hv
  have aux (d : ℂ) (hd : d ≠ 0) (hh : ∀ z ∈ segment ℝ x y, ((z-t)/d).re = 0) :
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball t r) ∧ EqOn G (cauchy μ) (rightSide t d r) ∧
        ∀ z ∈ ball t r, pfOperator k Q G z = -1/((k:ℂ)-1) := by
    have hsub : rightSide t d r ⊆ (segment ℝ x y)ᶜ :=
      fun z hz hz' => (ne_of_lt hz.2) (hh z hz').symm
    exact he' _ _ (rightSide_open t d r) (rightSide_nonempty hd hr) (rightSide_convex t d r)
      inter_subset_left ((cauchy_analytic hs).mono hsub) (fun z hz => h₂ z (hsub hz))
  obtain ⟨L,hL,hl,hl'⟩ := aux (-b) (neg_ne_zero.mpr hb)
    (fun z hz => by rw [div_neg,neg_re,h₃ z hz,neg_zero])
  obtain ⟨R,hR,hr₁,hr'⟩ := aux b hb h₃
  refine ⟨r,hr,L,R,hL,hR,?_,?_,fun z hz hz' => (hr₁ ⟨hz,hz'⟩).symm⟩
  · intro z hz
    exact ⟨hl' _ hz,hr' _ hz,by rw [pf_sub k Q (hL z hz) (hR z hz),hl' z hz,hr' z hz,sub_self]⟩
  intro z hz hz'
  exact (hl ⟨hz,show 0 < ((z-t)/(-b)).re by rw [div_neg,neg_re]; exact neg_pos.mpr hz'⟩).symm

end HeunSpectralTrees.Periods
