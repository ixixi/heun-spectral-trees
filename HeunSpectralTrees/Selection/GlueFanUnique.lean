module

public import HeunSpectralTrees.Selection.GlueEntire
public import HeunSpectralTrees.Selection.GlueAffine

@[expose] public section

/-! # The terminal coefficients determine the full marked configuration -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite

variable {X Y : Fin (k+1) → ℂ} {γ δ : Fin (k+1) → ℝ → ℂ}
    {j l : Fin (k+1)}

theorem MatchedFans.plane_id (h : MatchedFans X Y γ δ) : h.plane = id := by
  obtain ⟨a,ha⟩ := entire_linear h.plane_entire h.swap.plane_entire h.plane_left
    h.swap.plane_left h.plane_zero
  obtain ⟨hn,ht,_⟩ := (h.source.ray 0).terminal_limit h.source.pos
    (natDegree_rootPolynomial X) (monic_rootPolynomial X) h.source.mult
  have hu := ((h.target.ray 0).terminal_limit h.target.pos
    (natDegree_rootPolynomial Y) (monic_rootPolynomial Y) h.target.mult).2.1
  rw [← h.equal] at hu
  have he : Tendsto (fun s : ℝ ↦ δ 0 s / (Real.exp s:ℂ)) atTop
      (𝓝 (a * terminalCoefficient (γ 0))) := by
    apply ((tendsto_const_nhds (x:=a)).mul ht).congr'
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [← mul_div_assoc,← ha,h.plane_on_ray 0 hs]
  have ha' : a = 1 := mul_right_cancel₀ hn
    ((tendsto_nhds_unique he hu).trans (one_mul _).symm)
  funext z
  rw [ha,ha',one_mul]
  rfl

theorem MatchedFans.ray_eq (h : MatchedFans X Y γ δ) : γ = δ := by
  funext i s
  rcases le_total s 0 with hs|hs
  · rw [(h.source.ray i).1 _ hs,(h.target.ray i).1 _ hs]
  simpa only [h.plane_id,id_eq] using h.plane_on_ray i hs

theorem matched_fans_unique (h : Fan X γ) (g : Fan Y δ)
    (he : ∀ i, terminalCoefficient (γ i) = terminalCoefficient (δ i)) :
    rootPolynomial X = rootPolynomial Y := by
  have hh : MatchedFans X Y γ δ := ⟨h,g,he⟩
  have hγ := hh.ray_eq
  subst δ
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.Ioi_infinite (0:ℝ)).image ((h.ray 0).injOn.mono Ioi_subset_Ici_self)).mono
  rintro _ ⟨s,hs,rfl⟩
  exact ((h.ray 0).arclength h.pos (natDegree_rootPolynomial X)
    (monic_rootPolynomial X) h.mult hs).symm.trans
    ((g.ray 0).arclength g.pos (natDegree_rootPolynomial Y)
      (monic_rootPolynomial Y) g.mult hs)

end HeunSpectralTrees.Selection
