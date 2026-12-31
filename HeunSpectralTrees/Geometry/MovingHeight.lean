module

public import HeunSpectralTrees.Geometry.RelativeEnd
public import HeunSpectralTrees.Geometry.Moving
import Mathlib.Tactic.Linarith

/-! # Renormalized heights under arbitrary motion of the labels -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {a : ℂ}
variable {ι : Type*} {l : Filter ι} {T : ι → ℂ} {X : ι → Fin (k+1) → ℂ}

theorem moving_tip_cost (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (hX : Tendsto X l (𝓝 ξ)) (ht : Tendsto T l (𝓝 a))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in l, ∀ w : ℂ, |distanceTo k (rootPolynomial (X i)) (T i) (T i) {w} -
      distanceTo k (rootPolynomial ξ) a a {w}| ≤ e := by
  filter_upwards [(hX.prodMk_nhds ht).eventually (moving_additive hk hm a a (half_pos he)),
    hX.eventually (eventually_multiplicity_lt hm),
    (moving_diagonal hm hX ht ht).eventually (gt_mem_nhds (half_pos he))]
    with i hi hm' hu w
  have hd := natDegree_rootPolynomial (X i)
  have h₁ := distanceTo_triangle hk hd hm' (T i) (T i) a w
  have h₂ := distanceTo_triangle hk hd hm' (T i) a (T i) w
  rw [distanceTo_symm k _ (T i) (T i) a] at h₁
  have hh : |distanceTo k (rootPolynomial (X i)) (T i) a {w} -
      distanceTo k (rootPolynomial ξ) a a {w}| ≤ e/2 := hi w
  rw [abs_le] at hh ⊢
  constructor <;> linarith

theorem moving_height_tendsto (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (hX : Tendsto X l (𝓝 ξ)) (ht : Tendsto T l (𝓝 a)) :
    Tendsto (fun i => metricHeight k (rootPolynomial (X i)) (T i)) l
      (𝓝 (metricHeight k (rootPolynomial ξ) a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [moving_tip_cost hk hm hX ht (half_pos hε),
    hX.eventually (eventually_multiplicity_lt hm)] with i hi hm'
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have hd' := natDegree_rootPolynomial (X i)
  have hP := monic_rootPolynomial (X i)
  have h₁ := height_compare_surface hk hd hQ hm hd' hP hm' (t := a) (u := T i)
    (e := ε/2) (fun w => by linarith [(abs_le.mp (hi w)).2])
  have h₂ := height_compare_surface hk hd' hP hm' hd hQ hm (t := T i) (u := a)
    (e := ε/2) (fun w => by linarith [(abs_le.mp (hi w)).1])
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem continuousAt_labelled_height (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k) (a : ℂ) :
    ContinuousAt (fun p : (Fin (k+1) → ℂ) × ℂ => metricHeight k (rootPolynomial p.1) p.2)
      (ξ,a) :=
  moving_height_tendsto hk hm (continuous_fst.tendsto (ξ,a)) (continuous_snd.tendsto (ξ,a))

end HeunSpectralTrees.Geometry
