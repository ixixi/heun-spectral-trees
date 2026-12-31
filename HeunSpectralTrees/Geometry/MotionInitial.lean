module

public import HeunSpectralTrees.Geometry.MotionData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuation from the moving cone tip -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ δ : ℝ → ℂ} {s x y r ρ : ℝ}
    {A B : Marked k → ℝ → ℂ} {U G : Marked k × ℂ → ℂ}

theorem MotionStart.first_sample (h : MotionStart p U G)
    (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ γ, RayAt p γ →
      MotionSample p γ s (fun q => chartFlow U G p γ (fun _ => 0) q s) := by
  obtain ⟨h₀,hg,hu,hG⟩ := h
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
  simp only [chartFlow,add_zero]
  refine ⟨ha,hx,?_,?_,?_⟩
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

theorem MotionStart.first (h : MotionStart p U G) (hγ : RayAt p γ)
    (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ A, MotionTo p γ s A ∧ StartsIn U G p γ A := by
  let A := chartFlow U G p γ (fun _ => 0)
  have h₀ : ∀ᶠ q in 𝓝 p, ∀ t ≤ (0:ℝ), A q t = q.2 := by
    filter_upwards [h.inverse_zero] with q hq t ht
    simp only [A,chartFlow,hγ.1 t ht,h.forward_zero,add_zero,hq]
  have hp := (h.flow hγ).self_of_nhds.point hγ
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp (h.flow hγ)
  filter_upwards [Ioo_mem_nhdsGT ha,h.first_sample hk hm] with s hs hd
  have hf (t) (ht : t ∈ Icc 0 s) := ha' (y := t) (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt hs.2)
  have hc (t) (ht : t ∈ Icc 0 s) : ∀ᶠ u in 𝓝 (p,t), ContinuousAt (Function.uncurry A) u :=
    ((hf t ht).point hγ).mono fun _ hh => hh.2.2.2.2
  have hm' := hd γ hγ
  refine ⟨A,⟨hs.1,?_,?_,(motion_continuous hc h₀).and h₀,?_,?_,
    hm'.1,hm'.2.2.1,hm'.2.2.2.1,hm'.2.2.2.2⟩,?_⟩
  · intro t ht
    rcases lt_or_ge t 0 with h'|h'
    · exact (h₀.self_of_nhds t h'.le).trans (hγ.1 t h'.le).symm
    exact ((hf t ⟨h',ht⟩).base hγ).self_of_nhds
  · intro t ht
    rcases lt_or_ge t 0 with h'|h'
    · apply (continuous_snd.comp continuous_fst).continuousAt.congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto (p,t)).eventually h₀,
        (continuous_snd.tendsto (p,t)).eventually (Iio_mem_nhds h')] with q hq ht'
      exact hq _ (le_of_lt ht')
    exact (hc t ⟨h',ht⟩).self_of_nhds
  · exact fun t ht => (hf t ht).inj hγ
  · exact fun t ht => (hf t (Ioc_subset_Icc_self ht)).regular hγ hk hm ht.1
  · filter_upwards [hp] with q hq
    refine ⟨by simp [A,chartFlow],?_,hq.1⟩
    simpa only [add_zero] using hq.2.2.2.1

end HeunSpectralTrees.Geometry
