module

public import HeunSpectralTrees.Geometry.ConePatch

/-! # Simultaneous analytic continuation at a small time -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ}

theorem initial_sample (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hq : (rootPolynomial p.1).eval p.2 ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ γ, RayAt p γ → AnalyticSample p γ s := by
  obtain ⟨U,G,h₀,hg,hu,hG⟩ := cone_patch hk hq
  obtain ⟨τ,hτ,ht⟩ := eventually_short_initial hk hm (hu.and (eventually_eventually_nhds.mpr hu))
  have hm' := (continuous_fst.tendsto p).eventually (eventually_multiplicity_lt hm)
  filter_upwards [Ioo_mem_nhdsGT hτ,eventually_small_power hk hG] with s hs hz
  have he : ∀ᶠ q in 𝓝 p, ∀ δ, RayAt q δ →
      U (q,δ s)^(k+1) = (s:ℂ)^k ∧ G (q,U (q,δ s)) = δ s := by
    filter_upwards [ht,hm'] with q hq hm'' δ hδ
    have hh := fun t ht => (hq δ hδ t ht).1
    refine ⟨hδ.cone_power (U := fun z => U (q,z)) hk (natDegree_rootPolynomial q.1) (monic_rootPolynomial q.1)
      hm'' hτ (h₀ q) (fun r hr => analytic_at_slice (hh r hr).1)
      (fun r hr => (hh r (Ioo_subset_Icc_self hr)).2.2) hs,?_⟩
    exact (hh s (Ioo_subset_Icc_self hs)).2.1
  intro γ hγ
  let z := U (p,γ s)
  obtain ⟨hp,hx⟩ := he.self_of_nhds γ hγ
  have hf := hz.self_of_nhds z hp 1 (right_mem_Icc.mpr zero_le_one)
  simp only [Complex.ofReal_one,one_mul] at hf
  have ha : AnalyticAt ℂ (fun q => G (q,z)) p := hf.1.comp (f := fun q => (q,z))
    (analyticAt_id.prod analyticAt_const)
  refine ⟨fun q => G (q,z),ha,hx,?_,?_,?_⟩
  · refine SampleHistory.initial hs.1 ha hx h₀ ?_ ?_
    · intro t ht'
      exact (ht.self_of_nhds γ hγ t ⟨ht'.1,ht'.2.trans hs.2.le⟩).2.mono
        fun _ h => ⟨h.1,h.2.2⟩
    · filter_upwards [hz] with q h
      have hh := (h z hp 1 (right_mem_Icc.mpr zero_le_one)).2.1
      simp only [Complex.ofReal_one,one_mul] at hh
      exact hh
  · filter_upwards [hz,hg] with q h hh
    have hcost := cone_inverse_cost (t := q.2) (Q := rootPolynomial q.1) (G := fun z => G (q,z))
      hk hs.1 hp (fun r hr => ⟨analytic_at_slice (h z hp r hr).1,(h z hp r hr).2.2⟩)
    rwa [hh] at hcost
  · have hγ' := (ht.self_of_nhds γ hγ s (Ioo_subset_Icc_self hs)).1.1
    let f := fun q : Marked k × (ℝ → ℂ) => (q.1,q.2 s)
    have hF : Continuous f := continuous_fst.prodMk ((continuous_apply s).comp continuous_snd)
    have hx' := eventually_one_power (Nat.succ_pos k) (w := (s:ℂ)^k)
      (hγ'.continuousAt.tendsto.comp (hF.tendsto (p,γ)))
    filter_upwards [hx',(continuous_fst.tendsto (p,γ)).eventually he] with q hh he' hδ
    obtain ⟨h₁,h₂⟩ := he' q.2 hδ
    have h₃ : U (q.1,q.2 s) = z := hh h₁
    rw [h₃] at h₂
    exact h₂.symm

end HeunSpectralTrees.Geometry
