module

public import HeunSpectralTrees.Geometry.Coarse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform distance error when all marked points move -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {a z w : ℂ} {e : ℝ}
variable {ι : Type*} {l : Filter ι} {T : ι → ℂ} {X : ι → Fin (k+1) → ℂ}
variable {Z W : ι → ℂ}

theorem moving_additive (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (a z : ℂ) (he : 0 < e) :
    ∀ᶠ p in 𝓝 (ξ,a), ∀ w : ℂ,
      |distanceTo k (rootPolynomial p.1) p.2 z {w} -
        distanceTo k (rootPolynomial ξ) a z {w}| ≤ e := by
  let Q := rootPolynomial ξ
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  obtain ⟨C,hC,hg⟩ := distance_growth hk hd hQ hm a
  let A := 4*((1+distanceTo k Q a z {a})^2*C)
  have hA : 0 < A := by
    have h := distanceTo_nonneg k Q a z {a}
    unfold A
    positivity
  let M := (Fintype.card (Option (Fin (k+1))) : ℝ)
  let b := e/(M+2)
  have hb : 0 < b := by unfold b M; positivity
  have hbe : (M+2)*b = e := mul_div_cancel₀ _ (by unfold M; positivity)
  let d := min 1 (b/(2*A))
  have hd' : 0 < d := by unfold d; positivity
  obtain ⟨B,hB,hr⟩ := labelled_comparison hk hm a hb hd' (min_le_left _ _)
  have hx (x : ℂ) : (1+distanceTo k Q a z {x})^2 ≤ A*(1+‖x-a‖) :=
    anchor_growth hk hd hm (hg x) (by
      linarith [distanceTo_nonneg k Q a z {x}]) (distanceTo_nonneg _ _ _ _ _)
  filter_upwards [hr, moving_coarse hk hm a, (continuous_fst.tendsto (ξ,a)).eventually
    (eventually_multiplicity_lt hm)] with p hp hc hm' w'
  have hp' (x : ℂ) : (1+distanceTo k (rootPolynomial p.1) p.2 z {x})^2 ≤ A*(1+‖x-a‖) :=
    anchor_growth hk hd hm (hg x) (hc z x) (distanceTo_nonneg _ _ _ _ _)
  have hdp := natDegree_rootPolynomial p.1
  have h₁ := disk_additive hk hd hQ hm hdp hm' hb hA (min_le_right _ _) hp.1 hp.2.1 hx w'
  have h₂ := disk_additive hk hdp (monic_rootPolynomial p.1) hm' hd hm hb hA
    (min_le_right _ _) hB hp.2.2 hp' w'
  unfold M at hbe
  rw [hbe] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem moving_diagonal (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (hX : Tendsto X l (𝓝 ξ)) (ht : Tendsto T l (𝓝 a)) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => distanceTo k (rootPolynomial (X i)) (T i) z {Z i}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,h⟩ := disk_around_cluster hm a z hε
  filter_upwards [hX.eventually h,ht.eventually (ball_mem_nhds _ zero_lt_one),
    hz.eventually (ball_mem_nhds _ hr)] with i hi hj hu
  rw [dist_eq_norm] at hj hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (distanceTo_nonneg _ _ _ _ _)]
  exact hi _ hj.le _ hu.le

theorem moving_distance_tendsto (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (hX : Tendsto X l (𝓝 ξ)) (ht : Tendsto T l (𝓝 a))
    (hz : Tendsto Z l (𝓝 z)) (hw : Tendsto W l (𝓝 w)) :
    Tendsto (fun i => distanceTo k (rootPolynomial (X i)) (T i) (Z i) {W i}) l
      (𝓝 (distanceTo k (rootPolynomial ξ) a z {w})) := by
  have h₁ := (moving_diagonal hm hX ht hz).add (moving_diagonal hm hX ht hw)
  rw [add_zero] at h₁
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(hX.prodMk_nhds ht).eventually (moving_additive hk hm a z (half_pos hε)),
    hX.eventually (eventually_multiplicity_lt hm), h₁.eventually (gt_mem_nhds (half_pos hε))]
    with i hi hm' hj
  rw [Real.dist_eq]
  apply (abs_sub_le _ (distanceTo k (rootPolynomial (X i)) (T i) z {w}) _).trans_lt
  exact (add_lt_add_of_lt_of_le ((distanceTo_change hk (natDegree_rootPolynomial (X i))
    hm' (T i) z w (Z i) (W i)).trans_lt hj) (hi w)).trans_eq (add_halves _)

end HeunSpectralTrees.Geometry
