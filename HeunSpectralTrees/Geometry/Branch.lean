module

public import HeunSpectralTrees.Geometry.InitialScale
public import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A definite branch of the fractional departure power -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ}

/-- A continuous curve whose n-th power converges to a nonzero value
approaches a single root. The quotient by a local analytic root is
continuous with finite image on a connected interval. -/
theorem branch_limit {n : ℕ} (hn : 0 < n) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Ioi 0)) {A : ℂ} (ha : A ≠ 0)
    (h : Tendsto (fun s => f s ^ n) (𝓝[>] 0) (𝓝 A)) :
    ∃ a : ℂ, a ≠ 0 ∧ a ^ n = A ∧ Tendsto f (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨g,hg⟩ := local_kth_root hn (show AnalyticAt ℂ (fun z : ℂ => z) A from
    analyticAt_id) ha
  let b : ℝ → ℂ := fun u => g (f u ^ n)
  have ht : Tendsto b (𝓝[>] 0) (𝓝 (g A)) := hg.self_of_nhds.1.continuousAt.tendsto.comp h
  have hb : g A ≠ 0 := by
    have he : g A ^ n = A := hg.self_of_nhds.2
    intro h₀
    rw [h₀,zero_pow hn.ne'] at he
    exact ha he.symm
  obtain ⟨ε,hε,hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((h.eventually hg).and (ht.eventually_ne hb))
  let q := fun s => f s / b s
  let S := Ioo 0 ε
  have hc : ContinuousOn q S := by
    have hf' := hf.mono (show S ⊆ Ioi 0 from Ioo_subset_Ioi_self)
    have hb' : ContinuousOn b S := fun u hu =>
      (hnear hu).1.1.continuousAt.comp_continuousWithinAt (f := fun u => f u ^ n) ((hf'.pow n) u hu)
    exact hf'.div hb' (fun _ hu => (hnear hu).2)
  have hfin : (q '' S).Finite := by
    apply (nthRootsFinset n (1:ℂ)).finite_toSet.subset
    rintro _ ⟨u,hu,rfl⟩
    have he : b u ^ n = f u ^ n := (hnear hu).1.2
    apply (mem_nthRootsFinset hn _).mpr
    rw [show q u = f u / b u from rfl,div_pow,← he,div_self (pow_ne_zero _ (hnear hu).2)]
  have hsub : (q '' S).Subsingleton := Set.not_nontrivial_iff.mp fun hntr =>
    (isPreconnected_Ioo.image q hc).infinite_of_nontrivial hntr hfin
  obtain ⟨u,hu⟩ := Set.nonempty_Ioo.mpr hε
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (q u * g A)) := by
    apply (ht.const_mul (q u)).congr'
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    rw [hsub (mem_image_of_mem q hu) (mem_image_of_mem q hs)]
    exact div_mul_cancel₀ _ (hnear hs).2
  have he := tendsto_nhds_unique (hlim.pow n) h
  refine ⟨_,?_,he,hlim⟩
  intro h₀
  rw [h₀,zero_pow hn.ne'] at he
  exact ha he.symm

theorem IsShortestRay.departure_coefficient (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ a ^ (k+1) = (coneExponent k:ℂ)^k * Q.eval t ∧
      Tendsto (fun s => (γ s-t) / (departureScale k s:ℂ)) (𝓝[>] 0) (𝓝 a) := by
  have h₀ : (coneExponent k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (coneExponent_pos k).ne'
  apply branch_limit (Nat.succ_pos k) _ (mul_ne_zero (pow_ne_zero _ h₀) hq)
    (hγ.scaled_power_limit hk hd hQ hm hq)
  have hc : Continuous (departureScale k) :=
    continuous_id.rpow_const fun _ => Or.inr (by positivity)
  exact (hγ.2.1.sub continuous_const).continuousOn.div
    (Complex.continuous_ofReal.comp hc).continuousOn fun _ hs =>
      Complex.ofReal_ne_zero.mpr (departureScale_pos k hs).ne'

end HeunSpectralTrees.Geometry
