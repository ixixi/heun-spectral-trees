module

public import HeunSpectralTrees.LowRadial.Motion
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Polynomial coordinates for nearby configurations -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ}

def displacement (X : Fin (k+1) → ℂ) :
    (Fin (k+1) → ℂ) →ₗ[ℂ] (Fin (k+1) → ℂ) where
  toFun c j := X j * ∑ i, c i * X j ^ i.val
  map_add' a b := by ext j; simp [add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' a b := by
    ext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← Finset.mul_sum]
    ring

theorem move_displacement (X c : Fin (k+1) → ℂ) (j : Fin (k+1)) :
    move c (X j) = X j + displacement X c j := by
  simp [move,factorAtZero,mul_add,displacement]

theorem displace_injective (hi : Function.Injective X) (hn : ∀ j, X j ≠ 0) :
    Function.Injective (displacement X) := by
  refine (injective_iff_map_eq_zero (displacement X)).mpr ?_
  intro c h
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hi
  intro j
  exact (mul_eq_zero.mp (congrFun h j)).resolve_left (hn j)

def motion_chart (hi : Function.Injective X) (hn : ∀ j, X j ≠ 0) :
    (Fin (k+1) → ℂ) ≃L[ℂ] (Fin (k+1) → ℂ) :=
  (LinearEquiv.ofBijective (displacement X) ⟨displace_injective hi hn,
    LinearMap.injective_iff_surjective.mp (displace_injective hi hn)⟩).toContinuousLinearEquiv

theorem chart_apply (hi : Function.Injective X) (hn : ∀ j, X j ≠ 0)
    (Y : Fin (k+1) → ℂ) (j : Fin (k+1)) :
    move ((motion_chart hi hn).symm (Y-X)) (X j) = Y j := by
  rw [move_displacement]
  change X j + (motion_chart hi hn) ((motion_chart hi hn).symm (Y-X)) j = _
  simp

theorem nearby_motion {x : ℝ → Fin (k+1) → ℂ} {arms : ℝ → Fin (k+1) → Arm}
    (hs : StarTransport x arms) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (htc : ContinuousWithinAt x (Icc 0 1) t) (hi : Function.Injective (x t))
    (hn : ∀ j, x t j ≠ 0) :
    ∃ c : ℝ → Fin (k+1) → ℂ, Tendsto c (𝓝[Icc (0:ℝ) 1] t) (𝓝 0) ∧
      (∀ u j, move (c u) (x t j) = x u j) ∧
      ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] t, ∀ j n,
        (arms u j).moment n = transported (x t) (arms t j) (c u) n := by
  let c (u : ℝ) := (motion_chart hi hn).symm (x u - x t)
  have h : Tendsto c (𝓝[Icc (0:ℝ) 1] t) (𝓝 0) := by
    have he := (motion_chart hi hn).symm.continuous.continuousAt.tendsto.comp
      (htc.tendsto.sub_const (x t))
    simpa only [sub_self,map_zero] using! he
  refine ⟨c,h,fun u => chart_apply hi hn (x u),?_⟩
  filter_upwards [(tendsto_id.prodMk h).eventually (hs t ht k)] with u hu
  exact hu (chart_apply hi hn (x u))

end
end HeunSpectralTrees.LowRadial
