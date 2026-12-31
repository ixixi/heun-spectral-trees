module

public import HeunSpectralTrees.Selection.RankInvariant
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Vanishing in every component containing a leading root
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {Q : ℂ[X]} {t w : ℂ} {γ : ℝ → ℂ}
  {ι : Type*} {Γ : ι → ℝ → ℂ} {c : ι → ℂ}

def rayComplement (Γ : ι → ℝ → ℂ) : Set ℂ := {z | ∀ i, z ∉ range (Γ i)}

theorem closed_ray (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    IsClosed (range γ) := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr fun w hw ↦ ?_
  obtain ⟨c,hc,h⟩ := ray_moment_bound hγ hk hd hQ hm hw
  refine mem_of_superset (ball_mem_nhds _ hc) ?_
  rintro _ hz ⟨s,rfl⟩
  have he : γ (max s 0) = γ s := by
    rcases le_total s 0 with hs|hs
    · rw [max_eq_right hs,hγ.1 _ le_rfl,hγ.1 _ hs]
    rw [max_eq_left hs]
  have hl := (h (max s 0) (le_max_right _ _)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (le_max_right _ _))))
  rw [he,← dist_eq_norm] at hl
  exact hl.not_gt (mem_ball.mp hz)

theorem open_rayComplement [Finite ι]
    (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    IsOpen (rayComplement Γ) := by
  rw [show rayComplement Γ = ⋂ i, (range (Γ i))ᶜ by ext; simp [rayComplement]]
  exact isOpen_iInter_of_finite fun i ↦ (closed_ray (hγ i) hk hd hQ hm).isOpen_compl

variable [Fintype ι] [Nonempty ι]

theorem zero_invariant_on_component
    (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hk : 0 < k) (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0)
    (hc : ∀ j, rayCombination Γ c (ξ j) = 0)
    (hw : w ∈ rayComplement Γ)
    {j : Fin (k+1)} (hj : ξ j ∈ connectedComponentIn (rayComplement Γ) w) :
    rayCombination Γ c w = 0 := by
  let f := rayCombination Γ c
  let K := connectedComponentIn (rayComplement Γ) w
  have ho : IsOpen K := (open_rayComplement hγ hk (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) hm).connectedComponentIn
  have hv (z : ℂ) (hz : z ∈ K) : z ≠ t := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro h
    exact connectedComponentIn_subset _ _ hz i ⟨0,((hγ i).1 _ le_rfl).trans h.symm⟩
  have hzξ (z : ℂ) (hz : (rootPolynomial ξ).eval z = 0) : f z = 0 := by
    rw [eval_rootPolynomial,Finset.prod_eq_zero_iff] at hz
    obtain ⟨r,_,hr⟩ := hz
    rw [sub_eq_zero.mp hr]
    exact hc r
  let g := fun z ↦ f z ^ k * (rootPolynomial ξ).eval z / (z-t)
  have hd (z : ℂ) (hz : z ∈ K) : HasDerivAt g 0 z := by
    have hw' : z ∈ rayComplement Γ := connectedComponentIn_subset _ _ hz
    exact variation_zero_deriv hk (rayCombination_deriv hγ hk hm hw' c).differentiableAt
      (hv z hz) (hzξ z) (fun h ↦ rayCombination_variation hγ hk hm ht h hw' hc)
  have hw' : w ∈ K := mem_connectedComponentIn hw
  have he := ho.is_const_of_deriv_eq_zero isPreconnected_connectedComponentIn
    (show DifferentiableOn ℂ g K from fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hd z hz).deriv) hw' hj
  have hf : f (ξ j) = 0 := hc j
  simp only [g,hf,zero_pow hk.ne',zero_mul,zero_div] at he
  rcases mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (sub_ne_zero.mpr (hv w hw'))) with h|h
  · exact eq_zero_of_pow_eq_zero h
  exact hzξ w h

end HeunSpectralTrees.Selection
