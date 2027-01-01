module

public import HeunSpectralTrees.Finite.HighPatch
public import HeunSpectralTrees.Finite.HighLocal

@[expose] public section

/-! # Periodic continuation of compact-band Lipschitz bounds -/

namespace HeunSpectralTrees.Finite.High

open Real Set Filter Topology
open scoped NNReal

noncomputable section

variable {G : ℝ → ℝ → ℂ} {P : ℝ}

theorem extend_band (hg : ∀ t, Function.Periodic (G t) P)
    {K : ℝ≥0} {A B : ℝ} (hK : LipschitzOnWith K (Function.uncurry G)
      (Icc A B ×ˢ Icc 0 P)) :
    LipschitzOnWith K (Function.uncurry G) (Icc A B ×ˢ Icc (-P) (2*P)) := by
  let d := fun i : Fin 3 => ((i.val:ℤ)-1) • P
  let U := fun i : Fin 3 => Icc A B ×ˢ Icc (d i) (P+d i)
  refine lipschitz_patch ((convex_Icc _ _).prod (convex_Icc _ _)) U
    (fun _ => isClosed_Icc.prod isClosed_Icc) ?_ ?_
  · rintro ⟨t,y⟩ ⟨ht,hy⟩
    change y ∈ Icc (-P) (2*P) at hy
    rcases le_total y 0 with h|h
    · refine mem_iUnion.mpr ⟨0,ht,?_⟩
      simpa [d] using (show y ∈ Icc (-P) 0 from ⟨hy.1,h⟩)
    rcases le_total y P with h'|h'
    · refine mem_iUnion.mpr ⟨1,ht,?_⟩
      simpa [d] using (show y ∈ Icc 0 P from ⟨h,h'⟩)
    refine mem_iUnion.mpr ⟨2,ht,?_⟩
    have hd : d 2 = P := by norm_num [d]
    rw [hd]
    simpa [two_mul] using (show y ∈ Icc P (2*P) from ⟨h',hy.2⟩)
  intro i
  have hsub (p : ℝ × ℝ) (hp : p ∈ U i) : (p.1,p.2-d i) ∈ Icc A B ×ˢ Icc 0 P :=
    ⟨hp.1,sub_nonneg.mpr hp.2.1,sub_le_iff_le_add.mpr hp.2.2⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨t,y⟩ hy ⟨s,z⟩ hz
  have hh := hK.dist_le_mul _ (hsub _ hy) _ (hsub _ hz)
  simpa only [Function.uncurry_apply_pair,Prod.dist_eq,dist_sub_right,d,
    (hg t).sub_zsmul_eq,(hg s).sub_zsmul_eq] using hh

theorem periodic_local (hp : 0 < P) (hg : ∀ t, Function.Periodic (G t) P)
    (h : ∀ A B : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K (Function.uncurry G)
      (Icc A B ×ˢ Icc 0 P)) : LocallyLipschitz (Function.uncurry G) := by
  rintro ⟨t,y⟩
  obtain ⟨K,hK⟩ := h (t-1) (t+1)
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hp y 0
  rw [zero_add] at hm
  refine ⟨K,Icc (t-1) (t+1) ×ˢ Icc (-P+m • P) (2*P+m • P),?_,?_⟩
  · exact prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith [hm.1]) (by linarith [hm.2]))
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨r,u⟩ ⟨hr,hu⟩ ⟨s,v⟩ ⟨hs,hv⟩
  have hy {z : ℝ} (hz : z ∈ Icc (-P+m • P) (2*P+m • P)) :
      z-m • P ∈ Icc (-P) (2*P) := ⟨le_sub_iff_add_le.mpr hz.1,sub_le_iff_le_add.mpr hz.2⟩
  have hh := (extend_band hg hK).dist_le_mul (r,u-m • P) ⟨hr,hy hu⟩ (s,v-m • P) ⟨hs,hy hv⟩
  simpa only [Function.uncurry_apply_pair,Prod.dist_eq,dist_sub_right,
    (hg r).sub_zsmul_eq,(hg s).sub_zsmul_eq] using hh

end
end HeunSpectralTrees.Finite.High
