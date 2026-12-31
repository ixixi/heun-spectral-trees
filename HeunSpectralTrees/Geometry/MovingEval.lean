module

public import HeunSpectralTrees.Geometry.MovingLimit
import Mathlib.Tactic.Linarith

/-! # Evaluation along moving rays -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {ξ : Fin (k+1) → ℂ} {a : ℂ} {γ : ℝ → ℂ} {s : ℝ}
variable {ι : Type*} {l : Filter ι} {T : ι → ℂ} {X : ι → Fin (k+1) → ℂ}
variable {G : ι → ℝ → ℂ} {S : ι → ℝ}

theorem IsShortestRay.real_time (hγ : IsShortestRay k Q a γ) (s r : ℝ) :
    distanceTo k Q a (γ s) {γ r} = |max 0 r - max 0 s| := by
  have hmax (u : ℝ) : γ (max 0 u) = γ u := by
    rcases le_total 0 u with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h,hγ.1 0 le_rfl,hγ.1 u h]
  rw [← hmax s,← hmax r]
  rcases le_total (max 0 s) (max 0 r) with h|h
  · rw [hγ.2.2.1 _ _ (le_max_left _ _) h,abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [distanceTo_symm,hγ.2.2.1 _ _ (le_max_left _ _) h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]

theorem moving_ray_eval (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (hX : Tendsto X l (𝓝 ξ)) (ht : Tendsto T l (𝓝 a)) (hg : Tendsto G l (𝓝 γ))
    (hr : ∀ᶠ i in l, IsShortestRay k (rootPolynomial (X i)) (T i) (G i))
    (hs : Tendsto S l (𝓝 s)) :
    Tendsto (fun i => G i (S i)) l (𝓝 (γ s)) := by
  apply (distanceTo_tendsto_iff hk (natDegree_rootPolynomial ξ) hm a (γ s)).mp
  have hd := moving_diagonal hm hX ht (tendsto_pi_nhds.mp hg s)
  have hvel := ((tendsto_const_nhds (x := (0:ℝ))).max hs).sub_const (max 0 s)
  rw [sub_self] at hvel
  have hh := hd.add hvel.abs
  rw [abs_zero,add_zero] at hh
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hr,(hX.prodMk_nhds ht).eventually (moving_additive hk hm a (γ s) (half_pos hε)),
    hX.eventually (eventually_multiplicity_lt hm),hh.eventually (gt_mem_nhds (half_pos hε))]
    with i hi hc hm' hu
  have hl := distanceTo_triangle hk (natDegree_rootPolynomial (X i)) hm'
    (T i) (γ s) (G i s) (G i (S i))
  rw [hi.real_time] at hl
  have hcmp : |distanceTo k (rootPolynomial (X i)) (T i) (γ s) {G i (S i)} -
    distanceTo k (rootPolynomial ξ) a (γ s) {G i (S i)}| ≤ ε/2 := hc _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (distanceTo_nonneg _ _ _ _ _)]
  linarith [(abs_le.mp hcmp).1]

end HeunSpectralTrees.Geometry
