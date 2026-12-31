module

public import HeunSpectralTrees.Geometry.LocalCompare
public import HeunSpectralTrees.Geometry.Geodesic
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-! # Propagating local comparisons along a minimizing segment -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t u z : ℂ}

/-- At a point where the desired bound is tight it suffices to
compare the two local densities against a right slope of the bound. -/
theorem distance_profile (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    {F : ℝ → ℝ} (hF : Continuous F) (h₀ : 0 ≤ F 0)
    (h : ∀ x : ℂ, let d := distanceTo k Q t z {x}
      distanceTo k Q u z {x} < F d ∨
      ∃ C : ℝ, 1 ≤ C ∧ (∀ᶠ y in 𝓝 x, ‖y-u‖ ≤ C * ‖y-t‖) ∧
        ∀ᶠ r in 𝓝[>] d, F d + C*(r-d) ≤ F r)
    (w : ℂ) : distanceTo k Q u z {w} ≤ F (distanceTo k Q t z {w}) := by
  let D := distanceTo k Q t z {w}
  have hD : 0 ≤ D := distanceTo_nonneg _ _ _ _ _
  obtain ⟨γ,hc,hz,hw,hγ⟩ := geodesic_between hk hd hQ hm t z w (show D = _ from rfl) hD
  let p := γ ∘ projIcc 0 D hD
  have hp : Continuous p := hc.comp continuous_projIcc
  have hstart : p 0 = z := by
    change γ (projIcc 0 D hD 0) = z
    rw [projIcc_of_mem _ (left_mem_Icc.mpr hD)]
    exact hz
  have hend : p D = w := by
    change γ (projIcc 0 D hD D) = w
    rw [projIcc_of_mem _ (right_mem_Icc.mpr hD)]
    exact hw
  have hdist (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) :
      distanceTo k Q t (p a) {p b} = b-a := by
    change distanceTo k Q t (γ (projIcc 0 D hD a)) {γ (projIcc 0 D hD b)} = b-a
    rw [hγ,projIcc_of_mem _ (show a ∈ Icc 0 D from ⟨ha,hab.trans hb⟩),
      projIcc_of_mem _ (show b ∈ Icc 0 D from ⟨ha.trans hab,hb⟩)]
    exact abs_of_nonneg (sub_nonneg.mpr hab)
  let G := fun s => distanceTo k Q u z {p s}
  let S := {s | G s ≤ F s}
  have hG : Continuous G :=
    (continuous_distanceTo hk hd hm u).comp (continuous_const.prodMk hp)
  have hs : IsClosed (S ∩ Icc 0 D) := (isClosed_le hG hF).inter isClosed_Icc
  have hs₀ : 0 ∈ S := by simpa only [S,mem_ofPred_eq,G,hstart,distanceTo_self] using h₀
  suffices hh : D ∈ S from by
    change distanceTo k Q u z {p D} ≤ F D at hh
    rw [hend] at hh
    exact hh
  apply (hs.Icc_subset_of_forall_mem_nhdsWithin hs₀ _) (right_mem_Icc.mpr hD)
  rintro s ⟨hs',h₁,h₂⟩
  have hh := h (p s)
  have hd' := hdist 0 s le_rfl h₁ h₂.le
  rw [hstart,sub_zero] at hd'
  dsimp only at hh
  rw [hd'] at hh
  rcases hh with hlt|⟨C,hC,hreg,hr⟩
  · have he : ∀ᶠ r in 𝓝 s, G r < F r :=
      hG.continuousAt.eventually_lt hF.continuousAt hlt
    exact (he.filter_mono nhdsWithin_le_nhds).mono (fun _ h => h.le)
  · have hcomp := metric_compare_near hk hd hm hC hreg
    have hnear := (hp.continuousAt.eventually hcomp).filter_mono
      (nhdsWithin_le_nhds (s := Ioi s))
    filter_upwards [hnear,hr,Ioo_mem_nhdsGT h₂] with r hle hu hr'
    rw [hdist _ _ h₁ hr'.1.le hr'.2.le] at hle
    exact (distanceTo_triangle hk hd hm u z (p s) (p r)).trans
      ((add_le_add hs' hle).trans hu)

end HeunSpectralTrees.Geometry
