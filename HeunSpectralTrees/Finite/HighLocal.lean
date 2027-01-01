module

public import HeunSpectralTrees.Finite.HighTransport
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section

/-! # Local bounds on an entire turn from periodicity and compactness -/

namespace HeunSpectralTrees.Finite.High

open Real Set Filter Topology
open scoped NNReal

noncomputable section

theorem periodic_global {P : ℝ} (hp : 0 < P) {g : ℝ → ℂ}
    (hg : Function.Periodic g P) {K : ℝ≥0}
    (hK : LipschitzOnWith K g (Icc (-P) (2*P))) : LipschitzWith K g := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hp x 0
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hp y 0
  rw [zero_add] at hn hm
  have hx : x-n • P ∈ Icc (-P) (2*P) := ⟨by linarith [hn.1],by linarith [hn.2]⟩
  by_cases he : |x-y| ≤ P
  · have hy : y-n • P ∈ Icc (-P) (2*P) :=
      ⟨by linarith [(abs_le.mp he).2,hn.1],by linarith [(abs_le.mp he).1,hn.2]⟩
    simpa only [hg.sub_zsmul_eq,dist_sub_right] using hK.dist_le_mul _ hx _ hy
  have hy : y-m • P ∈ Icc (-P) (2*P) := ⟨by linarith [hm.1],by linarith [hm.2]⟩
  have h := hK.dist_le_mul _ hx _ hy
  rw [hg.sub_zsmul_eq,hg.sub_zsmul_eq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  rw [Real.dist_eq,Real.dist_eq]
  apply le_trans _ (not_le.mp he).le
  exact abs_le.mpr ⟨by linarith [hn.1,hm.2],by linarith [hn.2,hm.1]⟩

theorem band_lipschitz {G : ℝ → ℝ → ℂ} (hG : LocallyLipschitz (Function.uncurry G))
    (hp : ∀ t, Function.Periodic (G t) (2*π)) (t : ℝ) :
    ∃ K : ℝ≥0, ∀ᶠ s in 𝓝 t, LipschitzWith K (G s) ∧
      ∀ y ∈ Icc 0 (2*π), ‖G s y-G t y‖ ≤ K*|s-t| := by
  let T := Icc (t-1) (t+1)
  let B := Icc (-(2*π)) (2*(2*π))
  have hT : T ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hc : IsCompact (T ×ˢ B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,hK⟩ := hG.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  refine ⟨K,?_⟩
  filter_upwards [hT] with s hs
  constructor
  · apply periodic_global (by positivity) (hp s)
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    simpa only [Function.uncurry_apply_pair,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      using hK.dist_le_mul (s,y) ⟨hs,hy⟩ (s,z) ⟨hs,hz⟩
  intro y hy
  have hy' : y ∈ B := ⟨by linarith [hy.1,Real.pi_pos],by linarith [hy.2,Real.pi_pos]⟩
  have h := hK.dist_le_mul (s,y) ⟨hs,hy'⟩ (t,y) ⟨mem_of_mem_nhds hT,hy'⟩
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq,dist_eq_norm] at h
  exact h

end
end HeunSpectralTrees.Finite.High
