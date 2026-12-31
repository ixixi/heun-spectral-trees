module

public import HeunSpectralTrees.Selection.GlueHoles
public import HeunSpectralTrees.Selection.SectorIncidence
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Complementary components of ray sectors and their ramified covers
-/

@[expose] public noncomputable section

open Filter Topology Set Metric Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t w a : ℂ} {ι : Type*} [Finite ι] [Nonempty ι]
    {Γ : ι → ℝ → ℂ} {U : Set ℂ}

theorem sector_no_holes (hγ : ∀ j, IsShortestRay k Q t (Γ j))
    (hinj : Function.Injective Γ) (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (w : ℂ) :
    NoHoles (connectedComponentIn (rayComplement Γ) w) := by
  apply noHoles_of_unbounded
  intro z hz
  by_cases h : z ∈ rayComplement Γ
  · refine ⟨connectedComponentIn (rayComplement Γ) z,?_,mem_connectedComponentIn h,
      isPreconnected_connectedComponentIn,ray_component_unbounded hγ hinj hk hd hQ hm h⟩
    intro y hy hy'
    rw [connectedComponentIn_eq hy',← connectedComponentIn_eq hy] at hz
    exact hz (mem_connectedComponentIn h)
  · change ¬ ∀ i, z ∉ range (Γ i) at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨range (Γ i),fun y hy hy' ↦ (connectedComponentIn_subset _ _ hy') i hy,hi,
      isPreconnected_range (hγ i).2.1,?_⟩
    intro R
    obtain ⟨s,hs⟩ := ((hγ i).escape hk hd hQ hm).eventually (eventually_gt_atTop R) |>.exists
    exact ⟨_,mem_range_self s,hs⟩

def tipLift (k : ℕ) (a u : ℂ) := a + u^k

theorem tipLift_continuous (k : ℕ) (a : ℂ) : Continuous (tipLift k a) := by
  unfold tipLift
  fun_prop

theorem tipLift_open_at (hk : 0 < k) {u : ℂ} (hu : u ≠ 0) :
    Filter.map (tipLift k a) (𝓝 u) = 𝓝 (tipLift k a u) := by
  have hd := (hasStrictDerivAt_pow k u).const_add a
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  exact hd.map_nhds_eq (mul_ne_zero hn (pow_ne_zero _ hu))

theorem tipLift_no_holes (hk : 0 < k) (hn : NoHoles U) (ha : a ∈ U) :
    NoHoles ((tipLift k a) ⁻¹' U) := by
  refine hn.preimage (tipLift_continuous k a) (fun z hz ↦ tipLift_open_at hk ?_)
  intro h
  exact hz (by simpa [tipLift,h,zero_pow hk.ne'] using ha)

theorem tipLift_closed (hk : 0 < k) (a : ℂ) : IsClosedMap (tipLift k a) := by
  have hp : IsProperMap (tipLift k a) := by
    refine isProperMap_iff_tendsto_cocompact.mpr ⟨tipLift_continuous k a,?_⟩
    rw [← Metric.cobounded_eq_cocompact]
    have ht : Tendsto (fun z : ℂ ↦ z^k) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp only [norm_pow]
      exact (tendsto_pow_atTop hk.ne').comp tendsto_norm_cobounded_atTop
    exact (tendsto_const_add_cobounded a).comp ht
  exact hp.isClosedMap

theorem tipLift_preconnected (hk : 0 < k) (hu : IsOpen U) (hc : IsPreconnected U)
    (ha : a ∈ U) : IsPreconnected ((tipLift k a) ⁻¹' U) := by
  let P := tipLift k a
  let V := P ⁻¹' U
  have hp := tipLift_continuous k a
  have hb := tipLift_closed hk a
  apply isPreconnected_of_forall 0
  intro z hz
  let S := connectedComponentIn V z
  have ho : IsOpen S := (hu.preimage hp).connectedComponentIn
  have hs : S ⊆ V := connectedComponentIn_subset _ _
  refine ⟨S,hs,?_,mem_connectedComponentIn hz,isPreconnected_connectedComponentIn⟩
  by_contra hn
  have hi : IsOpen (P '' S) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨v,hv,rfl⟩
    have hv' : v ≠ 0 := fun h ↦ hn (h ▸ hv)
    rw [← show Filter.map P (𝓝 v) = 𝓝 (P v) from tipLift_open_at hk hv']
    exact Filter.image_mem_map (ho.mem_nhds hv)
  have hsub : U ⊆ P '' S := by
    apply hc.subset_of_closure_inter_subset hi ⟨P z,hz,mem_image_of_mem _ (mem_connectedComponentIn hz)⟩
    rintro u ⟨hh,hu'⟩
    rw [hb.closure_image_eq_of_continuous hp] at hh
    obtain ⟨v,hv,rfl⟩ := hh
    exact mem_image_of_mem _ (component_closed_in_open (hu.preimage hp) hu' hv)
  obtain ⟨v,hv,he⟩ := hsub ha
  have he' : v^k = 0 := add_eq_left.mp he
  exact hn (eq_zero_of_pow_eq_zero he' ▸ hv)

end HeunSpectralTrees.Selection
