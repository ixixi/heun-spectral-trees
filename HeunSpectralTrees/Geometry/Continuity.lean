module

public import HeunSpectralTrees.Geometry.CompareMarks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joint continuity of the moving distance, including collisions -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t z w : ℂ}
variable {ι : Type*} {l : Filter ι} {T Z W : ι → ℂ}

theorem distanceTo_tendsto_mark (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (ht : Tendsto T l (𝓝 t)) (z w : ℂ) :
    Tendsto (fun i => distanceTo k Q (T i) z {w}) l (𝓝 (distanceTo k Q t z {w})) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D := distanceTo k Q t z {w}
  have hD : 0 ≤ D := distanceTo_nonneg _ _ _ _ _
  let h := (ε/2)/(D+1)
  have hp : 0 < h := by unfold h; positivity
  have he : h*(D+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨δ,hδ,hcomp⟩ := compare_marks hk hd hQ hm t (half_pos hε)
    (show 1 < 1+h by linarith)
  have h₀ : ‖t-t‖ ≤ δ := by simpa using hδ.le
  filter_upwards [ht.eventually (ball_mem_nhds _ hδ)] with i hi
  rw [dist_eq_norm] at hi
  rw [Real.dist_eq,abs_lt]
  have h₁ := hcomp t (T i) h₀ hi.le z w
  have h₂ := hcomp (T i) t hi.le h₀ z w
  change -ε < distanceTo k Q (T i) z {w} - D ∧ distanceTo k Q (T i) z {w} - D < ε
  change distanceTo k Q (T i) z {w} ≤ ε/2 + (1+h)*D at h₁
  change D ≤ ε/2 + (1+h)*distanceTo k Q (T i) z {w} at h₂
  refine ⟨?_,by linarith⟩
  by_contra! hbad
  have hle : distanceTo k Q (T i) z {w} ≤ D := by linarith
  linarith [mul_le_mul_of_nonneg_left hle hp.le]

theorem distanceTo_tendsto_diagonal (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (ht : Tendsto T l (𝓝 t)) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => distanceTo k Q (T i) z {Z i}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,h⟩ := uniform_disk hk hd hm t z hε
  filter_upwards [ht.eventually (ball_mem_nhds _ zero_lt_one),
    hz.eventually (ball_mem_nhds _ hr)] with i hi hj
  rw [dist_eq_norm] at hi hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (distanceTo_nonneg _ _ _ _ _)]
  exact h _ hi.le _ hj.le

theorem distanceTo_tendsto_joint (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (ht : Tendsto T l (𝓝 t)) (hz : Tendsto Z l (𝓝 z)) (hw : Tendsto W l (𝓝 w)) :
    Tendsto (fun i => distanceTo k Q (T i) (Z i) {W i}) l (𝓝 (distanceTo k Q t z {w})) := by
  have h := (distanceTo_tendsto_diagonal hk hd hm ht hz).add
    (distanceTo_tendsto_diagonal hk hd hm ht hw)
  rw [add_zero] at h
  have hdiff : Tendsto (fun i => distanceTo k Q (T i) (Z i) {W i} -
      distanceTo k Q (T i) z {w}) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h
    rw [Real.norm_eq_abs]
    exact distanceTo_change hk hd hm (T i) z w (Z i) (W i)
  have hh := hdiff.add (distanceTo_tendsto_mark hk hd hQ hm ht z w)
  simpa only [zero_add,sub_add_cancel] using hh

theorem continuous_moving_distance (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    Continuous (fun p : ℂ × ℂ × ℂ => distanceTo k Q p.1 p.2.1 {p.2.2}) :=
  continuous_iff_continuousAt.mpr fun _ => distanceTo_tendsto_joint hk hd hQ hm
    continuous_fst.continuousAt.tendsto (continuous_fst.comp continuous_snd).continuousAt.tendsto
    (continuous_snd.comp continuous_snd).continuousAt.tendsto

end HeunSpectralTrees.Geometry
