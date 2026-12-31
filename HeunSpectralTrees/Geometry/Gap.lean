module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Oriented endpoint gaps

Gaps and imaginary actions in this file are measured in turns. On an open arc the
outgoing gap is the negative of the normalized imaginary action modulo a constant
integer, whereas its imaginary action increases with the cumulative mass.
-/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Filter Set
open scoped Topology

/-- A cyclically ordered list of distinct angles lifts to a sequence ending one
turn after its start. This also treats two complementary gaps at a subdivision. -/
theorem cyclic_gap_sum (θ : ℕ → ℝ) (d : ℕ) (hend : θ d = θ 0 + 1) :
    ∑ j ∈ Finset.range d, (θ (j + 1) - θ j) = 1 := by
  rw [Finset.sum_range_sub, hend, add_sub_cancel_left]

/-- This fixes the sign of the gap derivative relative to the direction of travel. -/
theorem gap_add_mass_const {b A F h : ℝ → ℝ} {n : ℤ}
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, b x = (n : ℝ) - A x)
    (hA : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (h x) x)
    (hF : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (h x) x) :
    ∃ D, ∀ x ∈ Ioo (0 : ℝ) 1, b x + F x = D := by
  let g := fun x => F x - A x
  have hzero (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt g 0 x := by
    have hz := (hF x hx).sub (hA x hx)
    rw [sub_self] at hz
    exact hz
  have hd : DifferentiableOn ℝ g (Ioo (0 : ℝ) 1) :=
    fun x hx => (hzero x hx).differentiableAt.differentiableWithinAt
  refine ⟨(n : ℝ) + g (1/2), fun x hx => ?_⟩
  have he : g x = g (1/2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd
      (fun ⦃y⦄ hy => (hzero y hy).deriv) hx (by constructor <;> norm_num)
  rw [hb x hx, ← he]
  unfold g
  ring

/-- Endpoint limits of the two outward orientations. No injectivity of the
endpoint map is assumed. The incoming limiting gap is complemented to obtain
the outgoing one. -/
theorem oriented_gap_limits {b F : ℝ → ℝ} {m D : ℝ}
    (hD : ∀ x ∈ Ioo (0 : ℝ) 1, b x + F x = D)
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, b x ∈ Ioo (0 : ℝ) 1)
    (hf₀ : Tendsto F (𝓝[>] 0) (𝓝 0))
    (hf₁ : Tendsto F (𝓝[<] 1) (𝓝 m)) :
    ∃ p q : ℝ, Tendsto b (𝓝[>] 0) (𝓝 p) ∧
      Tendsto (fun x => 1 - b x) (𝓝[<] 1) (𝓝 q) ∧
      0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 + m := by
  have h₀ : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  have h₁ : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have hp : Tendsto b (𝓝[>] 0) (𝓝 D) := by
    have hlim : Tendsto (fun x => D - F x) (𝓝[>] 0) (𝓝 (D - 0)) :=
      tendsto_const_nhds.sub hf₀
    rw [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [h₀] with x hx
    exact sub_eq_iff_eq_add.mpr (hD x hx).symm
  have hq : Tendsto (fun x => 1 - b x) (𝓝[<] 1) (𝓝 (1 - (D - m))) := by
    have hlim : Tendsto (fun x => 1 - (D - F x)) (𝓝[<] 1) (𝓝 (1 - (D - m))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.sub hf₁)
    apply hlim.congr'
    filter_upwards [h₁] with x hx
    linarith [hD x hx]
  refine ⟨D, 1 - (D - m), hp, hq, ge_of_tendsto hp ?_, ge_of_tendsto hq ?_, by ring⟩
  · exact h₀.mono fun x hx => (hb x hx).1.le
  · exact h₁.mono fun x hx => sub_nonneg.mpr (hb x hx).2.le

/-- With the two outgoing angles coalescing at a leaf, a zero gap is impossible:
the mass of the arc is positive and the opposite gap is at most one turn. -/
theorem coalesced_gap {p q m : ℝ} (h : p + q = 1 + m) (hm : 0 < m)
    (hq : q ≤ 1) (hp : p = 0 ∨ p = 1) : p = 1 := by
  rcases hp with hp | hp
  · linarith
  · exact hp

end HeunSpectralTrees.Geometry
