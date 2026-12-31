module

public import HeunSpectralTrees.Geometry.Disk
public import HeunSpectralTrees.Geometry.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Comparing two moving metrics for fixed Q -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t u a z : ℂ} {ε C r : ℝ}

theorem exterior_ratio (hC : 1 < C) (h : ‖u-a‖ + C * ‖t-a‖ ≤ (C-1)*r)
    {x : ℂ} (hx : r < ‖x-a‖) :
    ∀ᶠ y in 𝓝 x, ‖y-u‖ ≤ C * ‖y-t‖ := by
  have hc : ContinuousAt (fun y => ‖y-a‖) x := (continuousAt_id.sub continuousAt_const).norm
  filter_upwards [hc.eventually (lt_mem_nhds hx)] with y hy
  have h₁ := norm_sub_triangle y a u
  rw [norm_sub_rev a u] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (norm_sub_triangle y t a) (zero_le_one.trans hC.le)
  linarith [mul_lt_mul_of_pos_left hy (sub_pos.mpr hC)]

/-- A single pair of constants compares all endpoint pairs for all
marks in a fixed neighborhood. The additive and multiplicative errors
can be prescribed independently. -/
theorem compare_marks (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (a : ℂ) (hε : 0 < ε) (hC : 1 < C) :
    ∃ δ > (0:ℝ), ∀ t u : ℂ, ‖t-a‖ ≤ δ → ‖u-a‖ ≤ δ →
      ∀ z w, distanceTo k Q u z {w} ≤ ε + C * distanceTo k Q t z {w} := by
  have hc := zero_lt_one.trans hC
  let e := ε/(C+2)
  have he : 0 < e := div_pos hε (by positivity)
  obtain ⟨r,hr,hsmall⟩ := uniform_disk hk hd hm a a he
  let δ := min 1 ((C-1)*r/(1+C))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (mul_pos (sub_pos.mpr hC) hr) (by positivity))
  refine ⟨δ,hδ,fun t u ht hu => ?_⟩
  have ht' := ht.trans (min_le_left _ _)
  have hu' := hu.trans (min_le_left _ _)
  have hout : ‖u-a‖ + C * ‖t-a‖ ≤ (C-1)*r := by
    have hδ' := (le_div_iff₀' (show 0 < 1+C by positivity)).mp
      (show δ ≤ (C-1)*r/(1+C) from min_le_right _ _)
    linarith [mul_le_mul_of_nonneg_left ht hc.le]
  have hcompare (c : ℝ) (hc' : 0 < c) (z : ℂ)
      (h : ∀ x : ℂ, ‖x-a‖ ≤ r →
        distanceTo k Q u z {x} < c + C * distanceTo k Q t z {x}) :
      ∀ w : ℂ, distanceTo k Q u z {w} ≤ c + C * distanceTo k Q t z {w} := by
    apply distance_profile (t := t) (F := fun s => c + C*s) hk hd hQ hm
      (by fun_prop) (by simpa using hc'.le)
    intro x
    rcases le_or_gt ‖x-a‖ r with hx|hx
    · exact Or.inl (h x hx)
    · exact Or.inr ⟨C,hC.le,exterior_ratio hC hout hx,
        Eventually.of_forall fun s => by linarith⟩
  have hbase := hcompare e he a fun x hx =>
    (hsmall u hu' x hx).trans_le (le_add_of_nonneg_right
      (mul_nonneg hc.le (distanceTo_nonneg _ _ _ _ _)))
  intro z
  apply hcompare ε hε z
  intro x hx
  have hs := (distanceTo_triangle hk hd hm u z a x)
  rw [distanceTo_symm k Q u z a] at hs
  have h₁ := hsmall u hu' x hx
  have h₂ := (distanceTo_triangle hk hd hm t a x z)
  rw [distanceTo_symm k Q t x z] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hc.le
  have h₄ := mul_lt_mul_of_pos_left (hsmall t ht' x hx) hc
  have he' : e * (C+2) = ε := div_mul_cancel₀ _ (by positivity)
  linarith [hbase z]

end HeunSpectralTrees.Geometry
