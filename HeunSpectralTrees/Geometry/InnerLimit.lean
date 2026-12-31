module

public import HeunSpectralTrees.Geometry.InnerCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Convergence of rescaled distances with moving endpoints -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {r ε : ℝ}
    {ι : Type*} {l : Filter ι} {b y z : ι → ℂ} {u v : ℂ}

theorem inner_distance_error (hk : 0 < k) (hm : m < k)
    (hQ : Q ≠ 0) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hr : 0 < r) (he : 0 < ε) : ∀ᶠ b in 𝓝[≠] (0:ℂ),
      ∀ x y, innerDistance k m 1 x ≤ r → innerDistance k m x y < r →
        |rescaledDistance k m Q P ξ b x y - innerDistance k m x y| ≤ ε := by
  let η := min (1/2) (ε/r)
  have h₁ : 0 < η := by unfold η; positivity
  have h₂ : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h₃ : η*r ≤ ε := (le_div_iff₀ hr).mp (min_le_right _ _)
  filter_upwards [inner_lower hk hm hQ hM h hp hr h₁ h₂,inner_upper hk hm h hp r h₁]
    with b hb hu x y hx hy
  have h₄ := hb x y hx
  rw [min_eq_right hy.le] at h₄
  have h₅ := hu x y hx hy
  have h₆ := mul_le_mul_of_nonneg_left hy.le h₁.le
  rw [abs_le]
  constructor <;> linarith

theorem inner_distance_limit (hk : 0 < k) (hm : m < k)
    (hQ : Q ≠ 0) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto b l (𝓝[≠] 0)) (hy : Tendsto y l (𝓝 u)) (hz : Tendsto z l (𝓝 v)) :
    Tendsto (fun i => rescaledDistance k m Q P ξ (b i) (y i) (z i)) l
      (𝓝 (innerDistance k m u v)) := by
  let r := max (innerDistance k m 1 u) (innerDistance k m u v) + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos
    ((show 0 ≤ innerDistance k m 1 u from distanceTo_nonneg _ _ _ _ _).trans
      (le_max_left _ _)) zero_lt_one
  have h₁ : innerDistance k m 1 u < r := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₂ : innerDistance k m u v < r := (le_max_right _ _).trans_lt (lt_add_one _)
  have h₃ := ((inner_continuous hk hm).tendsto _).comp
    ((tendsto_const_nhds (x := (1:ℂ))).prodMk_nhds hy)
  have h₄ := ((inner_continuous hk hm).tendsto _).comp (hy.prodMk_nhds hz)
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h₃.eventually (gt_mem_nhds h₁),h₄.eventually (gt_mem_nhds h₂),
    Metric.tendsto_nhds.mp h₄ (ε/2) (half_pos he),
    hb.eventually (inner_distance_error hk hm hQ hM h hp hr (half_pos he))]
    with i ha hb hc hd
  refine lt_of_le_of_lt (dist_triangle _ (innerDistance k m (y i) (z i)) _) ?_
  rw [Real.dist_eq]
  exact (add_lt_add_of_le_of_lt (hd _ _ (le_of_lt ha) hb) hc).trans_eq (add_halves ε)

theorem inner_close_limit (hk : 0 < k) (hm : m < k)
    (hQ : Q ≠ 0) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto b l (𝓝[≠] 0)) (hy : Tendsto y l (𝓝 u))
    (hd : Tendsto (fun i => rescaledDistance k m Q P ξ (b i) (y i) (z i)) l (𝓝 0)) :
    Tendsto z l (𝓝 u) := by
  let r := innerDistance k m 1 u + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos (distanceTo_nonneg _ _ _ _ _) zero_lt_one
  have h₁ : innerDistance k m 1 u < r := lt_add_one _
  have h₂ := ((inner_continuous hk hm).tendsto _).comp
    ((tendsto_const_nhds (x := (1:ℂ))).prodMk_nhds hy)
  have h₃ : Tendsto (fun i => innerDistance k m u (y i)) l (𝓝 0) :=
    (plane_distanceTo_tendsto_iff hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm) 1 u).mpr hy
  apply (plane_distanceTo_tendsto_iff hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm) 1 u).mp
  have ht := h₃.add (hd.const_mul 2)
  rw [mul_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => distanceTo_nonneg _ _ _ _ _) ?_ ht
  filter_upwards [h₂.eventually (gt_mem_nhds h₁),hd.eventually (gt_mem_nhds (half_pos hr)),
    hb.eventually (inner_lower hk hm hQ hM h hp hr (half_pos zero_lt_one)
      (half_lt_self zero_lt_one))] with i h₄ h₅ h₆
  have he := h₆ (y i) (z i) (le_of_lt h₄)
  rcases le_total r (innerDistance k m (y i) (z i)) with hle|hle
  · rw [min_eq_left hle] at he
    exfalso
    linarith
  rw [min_eq_right hle] at he
  exact (inner_triangle hk hm u (y i) (z i)).trans (add_le_add le_rfl (by linarith))

end HeunSpectralTrees.Geometry
