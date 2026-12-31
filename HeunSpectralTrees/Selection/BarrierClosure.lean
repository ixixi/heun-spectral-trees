module

public import HeunSpectralTrees.Selection.BarrierValue
public import HeunSpectralTrees.Selection.RankRay
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Scaling orbits in a component and continuity at the collision divisor
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {X Y : Fin (k+1) → ℂ} {b : ℂ}

def oneRayRoots (k : ℕ) : Set (Fin (k+1) → ℂ) :=
  {X | divisorProduct X ≠ 0 ∧ ¬ IsTie k (rootPolynomial X) 0}

theorem oneRayRoots_scale (hk : 2 ≤ k) (hX : X ∈ oneRayRoots k) (hb : b ≠ 0) :
    b • X ∈ oneRayRoots k := by
  have hm := regular_multiplicity hk (divisor_ne_zero.mp hX.1).2
  have ht := similar_tie (p := (X,0)) (by omega) hm hb 0
  have hs : similar 0 b (X,(0:ℂ)) = (b • X,0) := by
    apply Prod.ext
    · funext j
      simp [similar]
    · simp [similar]
  rw [hs] at ht
  exact ⟨by rw [divisor_homogeneous]; exact mul_ne_zero (pow_ne_zero _ hb) hX.1,
    fun h ↦ hX.2 (ht.mp h)⟩

theorem component_scale (hk : 2 ≤ k)
    (hY : Y ∈ connectedComponentIn (oneRayRoots k) X) (hb : b ≠ 0) :
    b • Y ∈ connectedComponentIn (oneRayRoots k) X := by
  have hy := connectedComponentIn_subset _ _ hY
  let f := fun c : ℂ ↦ c • Y
  have hc := (isConnected_compl_singleton_of_one_lt_rank (by simp) (0:ℂ)).isPreconnected
  have hf := hc.image f (continuous_id.smul continuous_const).continuousOn
  have h₀ : Y ∈ f '' {0}ᶜ := ⟨1,one_ne_zero,one_smul _ _⟩
  have hs : f '' {0}ᶜ ⊆ oneRayRoots k := by
    rintro _ ⟨c,hc,rfl⟩
    exact oneRayRoots_scale hk hy hc
  rw [connectedComponentIn_eq hY]
  exact hf.subset_connectedComponentIn h₀ hs (mem_image_of_mem f hb)

theorem closure_scale (hk : 2 ≤ k)
    (hY : Y ∈ closure (connectedComponentIn (oneRayRoots k) X)) (hb : b ≠ 0) :
    b • Y ∈ closure (connectedComponentIn (oneRayRoots k) X) := by
  have h : MapsTo (fun Z ↦ b • Z) (connectedComponentIn (oneRayRoots k) X)
      (connectedComponentIn (oneRayRoots k) X) := fun _ hz ↦ component_scale hk hz hb
  exact h.closure (by fun_prop) hY

theorem barrier_continuous (hk : 2 ≤ k) :
    ContinuousOn (barrierValue (k := k)) (sphere 0 1) := by
  intro X _
  have hv := (weightedRoots_analytic X).continuousAt.norm
  by_cases hx : divisorProduct X = 0
  · obtain ⟨C,hC⟩ := barrier_bound hk
    have ht := (hv.mul_const C).continuousWithinAt (s := sphere 0 1) |>.tendsto
    have hz : weightedRoots X = 0 := by simp [weightedRoots,hx]
    rw [hz,norm_zero,zero_mul] at ht
    rw [ContinuousWithinAt,barrier_zero hx]
    apply squeeze_zero' (Eventually.of_forall fun y ↦
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) _ ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hC y (by simpa only [mem_sphere,dist_zero_right] using hy)
  · have hm := regular_multiplicity hk (divisor_ne_zero.mp hx).2
    have hh : ContinuousAt (fun Y ↦ metricHeight k (rootPolynomial Y) 0) X :=
      (continuousAt_labelled_height (by omega) hm 0).comp
        (f := fun Y ↦ (Y,(0:ℂ))) (continuousAt_id.prodMk_nhds continuousAt_const)
    exact (hv.mul (continuousAt_const.mul hh).rexp).continuousWithinAt

end HeunSpectralTrees.Selection
