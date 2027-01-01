module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # A subsequence converging uniformly up to the boundary -/

namespace HeunSpectralTrees.LowRadial
open Set Metric Filter Topology
open scoped NNReal BoundedContinuousFunction
noncomputable section

theorem chart_compact {K : Set ℂ} (hk : IsCompact K) (hb : K ⊆ closedBall 0 2)
    (h₀ : (0:ℂ) ∈ K) {f : ℕ → ℂ → ℂ} {C : ℝ≥0}
    (h : ∀ n, LipschitzOnWith C (f n) K) (hz : ∀ n, f n 0 = 0) :
    ∃ g : ℂ → ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformlyOn (f ∘ φ) g atTop K := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let F (n : ℕ) : K →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f n x,continuousOn_iff_continuous_domRestrict.mp (h n).continuousOn⟩
  have he : Equicontinuous ((↑) : range F → K → ℂ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => (C:ℝ)*r)
      (by simpa using (show Continuous (fun r : ℝ => (C:ℝ)*r) by fun_prop).tendsto 0) _ ?_
    rintro x y ⟨_,n,rfl⟩
    exact lipschitzOnWith_iff_dist_le_mul.mp (h n) _ x.property _ y.property
  have hs : ∀ (G : K →ᵇ ℂ) (x : K), G ∈ range F → G x ∈ closedBall 0 (C*2) := by
    rintro _ x ⟨n,rfl⟩
    apply mem_closedBall.mpr
    change dist (f n x) 0 ≤ _
    have hv := lipschitzOnWith_iff_dist_le_mul.mp (h n) _ x.property _ h₀
    rw [hz] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp (hb x.property)) C.coe_nonneg)
  have hcmp := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) _ hs he
  obtain ⟨G,_,φ,hφ,ht⟩ := hcmp.tendsto_subseq (x := F)
    (fun n => subset_closure (mem_range_self n))
  let g (z : ℂ) := if hz : z ∈ K then G ⟨z,hz⟩ else 0
  refine ⟨g,φ,hφ,tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr ?_⟩
  have heg : (g ∘ (↑) : K → ℂ) = G := funext fun x => by simp [g]
  rw [heg]
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht

end
end HeunSpectralTrees.LowRadial
