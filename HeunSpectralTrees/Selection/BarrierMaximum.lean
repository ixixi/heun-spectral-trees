module

public import HeunSpectralTrees.Selection.BarrierClosure

/-!
# Maximization over the closure of a component of the one-ray locus
-/

@[expose] public noncomputable section

open Filter Topology Set Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {X Y : Fin (k+1) → ℂ}

theorem scaled_representative (hk : 2 ≤ k)
    (hy : Y ∈ closure (connectedComponentIn (oneRayRoots k) X))
    (h : divisorProduct Y ≠ 0) :
    ∃ Z ∈ sphere (0 : Fin (k+1) → ℂ) 1 ∩ closure (connectedComponentIn (oneRayRoots k) X),
      barrierValue Z = barrierValue Y := by
  have hn : ‖Y‖ ≠ 0 := norm_ne_zero_iff.mpr fun e ↦
    (divisor_ne_zero.mp h).1 0 (congrFun e 0)
  have hb : (‖Y‖:ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn)
  refine ⟨_,⟨?_,closure_scale hk hy hb⟩,barrier_scaling hk hb Y⟩
  rw [mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]

theorem barrier_maximum (hk : 2 ≤ k) (hx : X ∈ oneRayRoots k) :
    ∃ Y ∈ closure (connectedComponentIn (oneRayRoots k) X), divisorProduct Y ≠ 0 ∧
      IsMaxOn barrierValue (closure (connectedComponentIn (oneRayRoots k) X)) Y := by
  obtain ⟨Z,hz,he⟩ := scaled_representative hk (subset_closure (mem_connectedComponentIn hx)) hx.1
  obtain ⟨Y,hy,hm⟩ := ((isCompact_sphere (0 : Fin (k+1) → ℂ) 1).inter_right isClosed_closure).exists_isMaxOn
    ⟨Z,hz⟩ ((barrier_continuous hk).mono inter_subset_left)
  have hp : 0 < barrierValue Y :=
    ((barrier_positive.mpr hx.1).trans_eq he.symm).trans_le (hm hz)
  refine ⟨Y,hy.2,barrier_positive.mp hp,?_⟩
  intro T ht
  by_cases h : divisorProduct T = 0
  · exact (barrier_zero h).trans_le hp.le
  obtain ⟨U,hu,he'⟩ := scaled_representative hk ht h
  exact he'.symm.trans_le (hm hu)

end HeunSpectralTrees.Selection
