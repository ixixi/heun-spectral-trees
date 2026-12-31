module

public import HeunSpectralTrees.Geometry.ProductRatio
public import HeunSpectralTrees.Geometry.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small exceptional regions for moving roots and moving tip -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {ξ η : Fin (k+1) → ℂ} {a u x y : ℂ} {e d : ℝ}

def allMarks (p : (Fin (k+1) → ℂ) × ℂ) : Option (Fin (k+1)) → ℂ
  | none => p.2
  | some i => p.1 i

theorem continuous_allMarks (i : Option (Fin (k+1))) :
    Continuous (fun p : (Fin (k+1) → ℂ) × ℂ => allMarks p i) := by
  cases i with
  | none => exact continuous_snd
  | some i => exact (continuous_apply i).comp continuous_fst

def smallRegions (k : ℕ) (Q : Polynomial ℂ) (t : ℂ)
    (B : Option (Fin (k+1)) → Set ℂ) (e : ℝ) : Prop :=
  ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, distanceTo k Q t x {y} < e

theorem marked_regions (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k) (a : ℂ)
    (he : 0 < e) (hd : 0 < d) :
    ∃ B : Option (Fin (k+1)) → Set ℂ, ∀ᶠ p in 𝓝 (ξ,a),
      smallRegions k (rootPolynomial p.1) p.2 B e ∧
      ∀ i x, x ∉ B i → ∀ᶠ y in 𝓝 x, let b := allMarks (ξ,a) i
        let v := allMarks p i
        let K := 1+d/(1+‖x-a‖)
        y ≠ b ∧ y ≠ v ∧ ‖y-v‖ ≤ K*‖y-b‖ ∧ ‖y-b‖ ≤ K*‖y-v‖ := by
  let b := allMarks (ξ,a)
  choose r hr h using fun i => disk_around_cluster hm a (b i) (half_pos he)
  let B := fun i => closedBall (b i) (r i)
  refine ⟨B,?_⟩
  have hf := continuous_fst.tendsto (ξ,a)
  have hg := continuous_snd.tendsto (ξ,a)
  have har := eventually_all.mpr (fun i => hf.eventually (h i))
  have hrat := eventually_all.mpr (fun i => ((continuous_allMarks i).tendsto (ξ,a)).eventually
    (mark_ratio a (b i) (hr i) hd))
  filter_upwards [har,hrat,hf.eventually (eventually_multiplicity_lt hm),
    hg.eventually (ball_mem_nhds a zero_lt_one)] with p hp hrat' hm' hu
  constructor
  · intro i x hx y hy
    change dist p.2 a < 1 at hu
    rw [dist_eq_norm] at hu
    have hx' : ‖x-b i‖ ≤ r i := by rw [← dist_eq_norm]; exact hx
    have hy' : ‖y-b i‖ ≤ r i := by rw [← dist_eq_norm]; exact hy
    apply (distanceTo_triangle hk (natDegree_rootPolynomial p.1) hm' p.2 x (b i) y).trans_lt
    rw [distanceTo_symm k _ _ x (b i)]
    exact (add_lt_add (hp i _ hu.le _ hx') (hp i _ hu.le _ hy')).trans_eq (add_halves _)
  · intro i x hx
    have hlt : r i < ‖x-b i‖ := by
      rw [← dist_eq_norm]
      exact lt_of_not_ge hx
    exact hrat' i x hlt

theorem scaled_power_bound (n : ℕ) (ha : 0 ≤ e) (he : e ≤ 1) (x a : ℂ) :
    (1+e/2^n/(1+‖x-a‖))^n ≤ 1+e/(1+‖x-a‖) := by
  have h₂ : e/2^n/(1+‖x-a‖) ≤ 1 :=
    (div_le_self (by positivity) (by simp)).trans
      ((div_le_self ha (one_le_pow₀ one_le_two)).trans he)
  apply (pow_gain n (by positivity) h₂).trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)).trans
  rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]

def offRegions (k : ℕ) (Q : Polynomial ℂ) (t : ℂ) (P : Polynomial ℂ) (u a : ℂ)
    (B : Option (Fin (k+1)) → Set ℂ) (d : ℝ) : Prop :=
  ∀ x : ℂ, (∃ i, x ∈ B i) ∨
    ∀ᶠ y in 𝓝 x, density k P u y ≤ (1+d/(1+‖x-a‖))*density k Q t y

theorem labelled_comparison (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k) (a : ℂ)
    (he : 0 < e) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ B : Option (Fin (k+1)) → Set ℂ,
      smallRegions k (rootPolynomial ξ) a B e ∧
      ∀ᶠ p in 𝓝 (ξ,a), smallRegions k (rootPolynomial p.1) p.2 B e ∧
        offRegions k (rootPolynomial ξ) a (rootPolynomial p.1) p.2 a B d ∧
        offRegions k (rootPolynomial p.1) p.2 (rootPolynomial ξ) a a B d := by
  obtain ⟨B,h⟩ := marked_regions hk hm a he (by positivity : 0 < d/2^(k+2))
  refine ⟨B,h.self_of_nhds.1,?_⟩
  filter_upwards [h] with p hp
  refine ⟨hp.1,?_⟩
  have hh (x : ℂ) (hx : ¬ ∃ i, x ∈ B i) :
      ∀ᶠ y in 𝓝 x,
        density k (rootPolynomial p.1) p.2 y ≤
          (1+d/(1+‖x-a‖))*density k (rootPolynomial ξ) a y ∧
        density k (rootPolynomial ξ) a y ≤
          (1+d/(1+‖x-a‖))*density k (rootPolynomial p.1) p.2 y := by
    filter_upwards [eventually_all.mpr (fun i => hp.2 i x (not_exists.mp hx i))] with y hy
    have hK : 1 ≤ 1+d/2^(k+2)/(1+‖x-a‖) := le_add_of_nonneg_right (by positivity)
    have hpow := scaled_power_bound (k+2) hd.le hd' x a
    exact ⟨(product_ratio hk hK (fun i => (hy (some i)).1)
      (fun i => (hy (some i)).2.1) (fun i => (hy (some i)).2.2.2) (hy none).2.2.1).trans
        (mul_le_mul_of_nonneg_right hpow (density_nonneg _ _ _ _)),
      (product_ratio hk hK (fun i => (hy (some i)).2.1)
        (fun i => (hy (some i)).1) (fun i => (hy (some i)).2.2.1) (hy none).2.2.2).trans
        (mul_le_mul_of_nonneg_right hpow (density_nonneg _ _ _ _))⟩
  exact ⟨fun x => or_iff_not_imp_left.mpr fun hx => (hh x hx).mono fun _ h => h.1,
    fun x => or_iff_not_imp_left.mpr fun hx => (hh x hx).mono fun _ h => h.2⟩

end HeunSpectralTrees.Geometry
