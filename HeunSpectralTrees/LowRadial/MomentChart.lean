module

public import HeunSpectralTrees.LowRadial.ArmVariation
public import HeunSpectralTrees.LowRadial.Safety
public import HeunSpectralTrees.LowRadial.ArmTaylor
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Holomorphic tests under a small motion of the star -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory Metric
open scoped NNReal
noncomputable section

variable {k d : ℕ} {X : Fin (k+1) → ℂ} {c : Fin (d+1) → ℂ} {z : ℂ}

def integrand (X : Fin (k+1) → ℂ) (n : ℕ) (p : (Fin (d+1) → ℂ) × ℂ) :=
  densityChange X p.1 p.2 * move p.1 p.2 ^ n

theorem integrand_analytic (n : ℕ) (h : Safe X c z) :
    AnalyticAt ℂ (integrand X n) (c,z) :=
  (change_analytic h).mul ((move_analytic c z).pow n)

theorem moment_response (X : Fin (k+1) → ℂ) (a : Arm) (d n : ℕ) :
    ContDiffAt ℂ 1 (fun c : Fin (d+1) → ℂ => transported X a c n) 0 ∧
    ∀ v : Fin (d+1) → ℂ, fderiv ℂ (fun c => transported X a c n) 0 v =
      a.eval (fun z => armDerivative (integrand X n) 0 z v) := by
  have he := eventually_safe X d (isCompact_Icc.image_of_continuousOn a.continuous)
  obtain ⟨K,hK,h0,hsub⟩ := exists_compact_subset (isOpen_interior)
    (mem_interior_iff_mem_nhds.mpr he)
  exact Arm.variation (G := integrand X n) hK (mem_interior_iff_mem_nhds.mp h0)
    (fun x hx s hs => integrand_analytic n
      (interior_subset (hsub hx) (a.curve s) ⟨s,hs,rfl⟩))

theorem arm_radius (A : Fin (k+1) → Arm) :
    ∃ r : ℝ≥0, ∀ j, MapsTo (A j).curve (Icc 0 1) (ball 0 r) := by
  choose C hC using fun j => isCompact_Icc.exists_bound_of_continuousOn (A j).continuous
  refine ⟨⟨(∑ j, |C j|)+1,by positivity⟩,?_⟩
  intro j s hs
  rw [mem_ball_zero_iff]
  have he := Finset.single_le_sum (f := fun l => |C l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)
  exact (hC j s hs).trans_lt (((le_abs_self _).trans he).trans_lt
    (lt_add_one _))

theorem vanishes_transport {A : Fin (k+1) → Arm} {L : (Fin (k+1) → ℂ) →L[ℂ] ℂ}
    (hL : Vanishes A L) (X : Fin (k+1) → ℂ) (d : ℕ) :
    ∀ᶠ c : Fin (d+1) → ℂ in 𝓝 0, ∀ n, L (fun j => transported X (A j) c n) = 0 := by
  obtain ⟨r,hr⟩ := arm_radius A
  let R := r+1
  have hR : r < R := by dsimp [R]; simp
  filter_upwards [eventually_safe X d (isCompact_closedBall 0 (R:ℝ))] with c hc
  intro n
  refine holomorphic_tests (G := fun z => integrand X n (c,z)) hL hR hr ?_
  intro z hz
  exact ((integrand_analytic n (hc z hz)).differentiableAt.comp z
    (show DifferentiableAt ℂ (fun w => (c,w)) z by fun_prop)).differentiableWithinAt

end
end HeunSpectralTrees.LowRadial
