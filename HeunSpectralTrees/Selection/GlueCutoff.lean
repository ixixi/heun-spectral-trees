module

public import HeunSpectralTrees.Selection.GlueCauchy
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Compact extensions of a holomorphic function near a compact set
-/

@[expose] public section

open Complex Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {K U : Set ℂ} {f : ℂ → ℂ}

theorem compact_cutoff (hu : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ χ : ℂ → ℝ, HasCompactSupport χ ∧ ContDiff ℝ 1 χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  refine hk.induction_on (p := fun T ↦ ∃ χ : ℂ → ℝ, HasCompactSupport χ ∧ ContDiff ℝ 1 χ ∧
    tsupport χ ⊆ U ∧ ∀ x ∈ T, ∀ᶠ y in 𝓝 x, χ y = 1) ?_ ?_ ?_ ?_
  · exact ⟨0,by simp [HasCompactSupport],contDiff_const,by simp,by simp⟩
  · rintro S T h ⟨χ,hc,hd,hu',he⟩
    exact ⟨χ,hc,hd,hu',fun x hx ↦ he x (h hx)⟩
  · rintro S T ⟨χ,hc,hd,hu',he⟩ ⟨ψ,hc',hd',hu'',he'⟩
    let g := fun x y : ℝ ↦ x+y-x*y
    have h₀ : g 0 0 = 0 := by simp [g]
    refine ⟨fun x ↦ g (χ x) (ψ x),hc.comp₂_left hc' h₀,(hd.add hd').sub (hd.mul hd'),
      (tsupport_binop_subset g h₀ χ ψ).trans (union_subset hu' hu''),?_⟩
    rintro x (hx|hx)
    · filter_upwards [he x hx] with y hy
      simp [g,hy]
    · filter_upwards [he' x hx] with y hy
      simp [g,hy]
  · intro x hx
    obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (hs hx))
    let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    refine ⟨ball x (r/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),
      b,b.hasCompactSupport,b.contDiff,?_,?_⟩
    · rw [b.tsupport_eq]
      exact h
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact b.one_of_mem_closedBall (ball_subset_closedBall hy)

theorem compact_extension (hu : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hk : IsCompact K)
    (hs : K ⊆ U) : ∃ p : ℂ → ℂ, HasCompactSupport p ∧ ContDiff ℝ 1 p ∧
      ∀ x ∈ K, p =ᶠ[𝓝 x] f := by
  obtain ⟨χ,hc,hd,hu',he⟩ := compact_cutoff hu hk hs
  let p := fun z ↦ (χ z:ℂ) * f z
  have hs' : Function.support p ⊆ tsupport χ := by
    intro z hz
    exact subset_tsupport χ (by intro h; exact hz (by simp [p,h]))
  refine ⟨p,HasCompactSupport.of_support_subset_isCompact hc.isCompact hs',?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport χ
    · exact (contDiff_ofReal_test hd).contDiffAt.mul
        ((hf z (hu' hz)).contDiffAt.restrict_scalars ℝ)
    · have heq : p =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
        simp [p,hw]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  · intro z hz
    filter_upwards [he z hz] with y hy
    simp [p,hy]

end HeunSpectralTrees.Selection
