module

public import HeunSpectralTrees.LowRadial.Ratio
public import HeunSpectralTrees.LowRadial.Interpolation
public import HeunSpectralTrees.LowRadial.InitialRank
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # Infinitesimal rigidity of the normalized periods -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k : ℕ}

structure StarPath (k : ℕ) where
  X : ℝ → Fin (k+1) → ℂ
  arms : ℝ → Fin (k+1) → Arm
  positive : 0 < k
  cont : ContinuousOn X (Icc 0 1)
  distinct : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (X t)
  nonzero : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, X t j ≠ 0
  normalized : ∀ t ∈ Icc (0:ℝ) 1, X t 0 = 1
  motion : StarTransport X arms
  initial : RadialStart (X 0) (arms 0)

namespace StarPath

variable (p : StarPath k) {t : ℝ}

theorem period_rank (ht : t ∈ Icc (0:ℝ) 1)
    (L : (Fin (k+1) → ℂ) →L[ℂ] ℂ)
    (h0 : L (fun j => (p.arms t j).moment 0) = 0)
    (hL : ∀ v, L (fderiv ℂ (periodMap (p.X t) (p.arms t) k) 0 v) = 0) : L = 0 := by
  have hm := interpolate_modes p.motion ht (p.distinct t ht) (p.nonzero t ht) L hL
  have hall := lift_moments p.positive (p.X t) (p.arms t) L h0 hm
  have he := relation_at_zero p.motion p.cont p.distinct p.nonzero ht hall
  exact initial_rank (p.distinct 0 (by simp)) p.initial L he

theorem coordinate_rank (ht : t ∈ Icc (0:ℝ) 1) (h0 : (p.arms t 0).moment 0 ≠ 0) :
    Function.Injective (fderiv ℂ (coordinates (p.X t) (p.arms t)) 0) := by
  let D := fderiv ℂ (coordinates (p.X t) (p.arms t)) 0
  change Function.Injective D.toLinearMap
  rw [LinearMap.injective_iff_surjective,← LinearMap.range_eq_top]
  by_contra hn
  obtain ⟨f,hf,h⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn) inferInstance
  let L := f.toContinuousLinearMap
  have hl (v) : L (D v) = 0 := by
    have hmem : f (D v) ∈ D.toLinearMap.range.map f := ⟨D v,⟨v,rfl⟩,rfl⟩
    rw [h,Submodule.mem_bot] at hmem
    exact hmem
  obtain ⟨ha,hb⟩ := annihilate_periods p.positive (p.X t) h0 L hl
  have hz := p.period_rank ht L ha hb
  apply hf
  refine LinearMap.ext fun v => ?_
  exact DFunLike.congr_fun hz v

end StarPath
end
end HeunSpectralTrees.LowRadial
