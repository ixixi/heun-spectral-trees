module

public import HeunSpectralTrees.Geometry.Labelled
public import HeunSpectralTrees.Geometry.Cluster
public import HeunSpectralTrees.Geometry.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform diameter control under simultaneous splitting of roots -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {ξ η : Fin (k+1) → ℂ} {a u z : ℂ} {e : ℝ}

theorem cluster_block (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (z : ℂ) : ∃ S : Finset (Fin (k+1)), 0 < S.card ∧ S.card < k ∧
      ∀ i, z = ξ i → i ∈ S := by
  simp only [multiplicity_rootPolynomial] at hm
  by_cases hz : ∃ i, z = ξ i
  · obtain ⟨i,hi⟩ := hz
    exact ⟨_,Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩,
      hm z,fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  · have hk : 1 < k := by
      refine lt_of_le_of_lt ?_ (hm (ξ 0))
      exact Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    exact ⟨{0},by simp,by simpa using hk,fun i hi => False.elim (hz ⟨i,hi⟩)⟩

theorem split_block (S : Finset (Fin (k+1))) (η : Fin (k+1) → ℂ) (w : ℂ) :
    (rootPolynomial η).eval w = (∏ i ∈ Sᶜ, (w-η i)) *
      ∏ i : Fin S.card, (w - η (S.equivFin.symm i)) := by
  rw [eval_rootPolynomial,← Finset.prod_compl_mul_prod S]
  congr 1
  rw [← Finset.prod_coe_sort]
  exact Fintype.prod_equiv S.equivFin _ _ (by intro i; simp)

theorem block_lower (S : Finset (Fin (k+1))) (hs : ∀ i, z = ξ i → i ∈ S) :
    ∃ B > (0:ℝ), ∃ r > (0:ℝ), ∀ᶠ η in 𝓝 ξ, ∀ w : ℂ, ‖w-z‖ ≤ r →
      B ≤ ‖∏ i ∈ Sᶜ, (w-η i)‖ := by
  let P := fun p : (Fin (k+1) → ℂ) × ℂ => ∏ i ∈ Sᶜ, (p.2 - p.1 i)
  have hp : 0 < ‖P (ξ,z)‖ := norm_pos_iff.mpr <| Finset.prod_ne_zero_iff.mpr fun i hi =>
    sub_ne_zero.mpr fun h => (Finset.mem_compl.mp hi) (hs _ h)
  have hc : Continuous P := by unfold P; fun_prop
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((hc.norm.continuousAt (x := (ξ,z))).eventually (lt_mem_nhds (half_lt_self hp)))
  refine ⟨_,half_pos hp,δ/2,half_pos hδ,?_⟩
  filter_upwards [ball_mem_nhds ξ hδ] with η hη w hw
  apply le_of_lt
  exact h (show dist (η,w) (ξ,z) < δ by
    rw [Prod.dist_eq]
    exact max_lt hη (by rw [dist_eq_norm]; exact hw.trans_lt (half_lt_self hδ)))

theorem disk_around_cluster (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (a z : ℂ) (he : 0 < e) :
    ∃ r > (0:ℝ), ∀ᶠ η in 𝓝 ξ, ∀ u : ℂ, ‖u-a‖ ≤ 1 → ∀ w : ℂ, ‖w-z‖ ≤ r →
      distanceTo k (rootPolynomial η) u z {w} < e := by
  obtain ⟨S,hS,hk,hs⟩ := cluster_block hm z
  obtain ⟨B,hB,ρ,hρ,hb⟩ := block_lower S hs
  let R := ‖z-a‖ + 2
  let p := (S.card : ℝ) * (-1 / (k:ℝ)) + 1
  let C := R ^ (1 / (k:ℝ)) / B ^ (1 / (k:ℝ))
  have hp : 0 < p := by
    have h₁ : (0:ℝ) < S.card := by exact_mod_cast hS
    have h₂ : (S.card:ℝ) < k := by exact_mod_cast hk
    have h₃ := lt_trans h₁ h₂
    unfold p
    have h : -1 < (S.card:ℝ) * (-1 / (k:ℝ)) := by
      rw [← mul_div_assoc,lt_div_iff₀ h₃]
      linarith
    linarith
  let F := fun x : ℝ => C * (2*x^p / p)
  have hc : Continuous F := continuous_const.mul
    ((continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hp.le)).div_const _)
  have he' : F 0 < e := by simpa [F,Real.zero_rpow hp.ne'] using he
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds he'))
  refine ⟨min ρ (min 1 (δ/2)),by positivity,?_⟩
  filter_upwards [hb] with η hη u hu w hw
  by_cases heq : w = z
  · subst w
    simpa only [distanceTo_self] using he
  let L := ‖w-z‖
  let v := (w-z) / (L:ℂ)
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,div_self hL.ne']
  have hv' : z + (L:ℂ)*v = w := by
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL.ne')]
    ring
  obtain ⟨hw₁,hw₂⟩ := le_min_iff.mp hw
  obtain ⟨hw₃,hw₄⟩ := le_min_iff.mp hw₂
  have hR : ‖z-u‖ + L ≤ R := by
    have h := norm_sub_triangle z a u
    rw [norm_sub_rev a u] at h
    unfold L R
    linarith
  have hl := moving_chord_bound hS hk u z v hv hL.le hR hB (split_block S η)
    (fun w h => hη w (h.trans hw₁))
  rw [hv'] at hl
  exact hl.trans_lt (hsmall (show dist L 0 < δ by
    rw [Real.dist_eq,sub_zero,abs_of_pos hL]
    exact hw₄.trans_lt (half_lt_self hδ)))

end HeunSpectralTrees.Geometry
