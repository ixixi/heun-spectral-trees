module

public import HeunSpectralTrees.Finite.HighPieces

@[expose] public section

/-! # Uniform Lipschitz bounds on every compact band of strips -/

namespace HeunSpectralTrees.Finite.High.Radii

open Real Set Velocity Filter Topology
open scoped NNReal

noncomputable section

variable {k : ℕ} (r : Radii k) (e : Equiv.Perm (Fin (k+1))) (a : ℂ)
    {F : Fin (k+1) → ℂ → ℂ} {G : ℝ → ℝ → ℂ}

theorem closed_turn (t : ℝ) {y : ℝ} (hy : y ∈ Icc 0 (2*π)) :
    ∃ i : Fin (k+1), (t,y) ∈ r.band e i := by
  rcases hy.2.eq_or_lt with h|h
  · have he := theta_end r.sectors.clock e t (Fin.last k)
    rw [cut_last,lengths_sum] at he
    refine ⟨Fin.last k,?_⟩
    rw [h,← he]
    rw [band,mem_preimage]
    rw [angleInv_theta]
    exact right_mem_Icc.mpr (by positivity)
  obtain ⟨i,φ,hφ,rfl⟩ := sector_turn r.sectors.clock e t ⟨hy.1,h⟩
  exact ⟨i,by simpa only [band,mem_preimage,angleInv_theta] using hφ⟩

theorem compact_band (hf : AnalyticStrips F) (hv : r.ChartValues e a F G) (A B : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (Function.uncurry G) (Icc A B ×ˢ Icc 0 (2*π)) := by
  let S := Icc A B ×ˢ Icc 0 (2*π)
  let U := fun i => S ∩ r.band e i
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hu (i) : IsCompact (U i) := hs.inter_right (r.closed_band e i)
  have hl (i) : LocallyLipschitzOn (U i) (Function.uncurry G) := by
    intro p hp
    obtain ⟨K,T,hT,ht⟩ := (r.smooth_value e a hf i hp.2).exists_lipschitzOnWith
    refine ⟨K,T ∩ U i,inter_mem (mem_nhdsWithin_of_mem_nhds hT) self_mem_nhdsWithin,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [r.value_on_band e a hv i hp.2.2,r.value_on_band e a hv i hq.2.2]
    exact ht.dist_le_mul _ hp.1 _ hq.1
  choose K hK using fun i => (hl i).exists_lipschitzOnWith_of_compact (hu i)
  refine ⟨Finset.univ.sup K,lipschitz_patch ((convex_Icc _ _).prod (convex_Icc _ _))
    U (fun i => (hu i).isClosed) ?_ (fun i => (hK i).weaken (Finset.le_sup (Finset.mem_univ i)))⟩
  rintro ⟨t,y⟩ hp
  obtain ⟨i,hi⟩ := r.closed_turn e t hp.2
  exact mem_iUnion.mpr ⟨i,hp,hi⟩

end
end HeunSpectralTrees.Finite.High.Radii
