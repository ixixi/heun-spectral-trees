module

public import HeunSpectralTrees.Geometry.Crossing
public import HeunSpectralTrees.Geometry.FiniteDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Positivity of the moving distance, even when a tip is an endpoint -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Polynomial Metric

variable {k : ℕ} {Q : Polynomial ℂ}

/-- The lower bound holds simultaneously for every point outside an
arbitrary disk about z. In particular a curve cannot escape a tip for free. -/
theorem positive_exit_cost (k : ℕ) (hQ : Q ≠ 0) (t z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, ρ ≤ ‖w-z‖ → ∀ u ∈ pathCosts k Q t z {w}, δ ≤ u := by
  let bad := insert t (Q.roots.toFinset : Set ℂ) \ {z}
  have hclosed : IsClosed bad :=
    (Q.roots.toFinset.finite_toSet.insert t).sdiff.isClosed
  have hgood : z ∈ badᶜ := by simp [bad]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z hgood
  let R := min ρ (ε/2)
  have hR : 0 < R := lt_min hρ (half_pos hε)
  let K := closedBall z R \ ball z (R/2)
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hsafe (y : ℂ) (hy : y ∈ K) : y ≠ t ∧ Q.eval y ≠ 0 := by
    have hyz : y ≠ z := by
      intro h
      exact hy.2 (by rw [h]; exact mem_ball_self (half_pos hR))
    have hye : y ∈ ball z ε :=
      mem_ball.mpr ((mem_closedBall.mp hy.1).trans_lt
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)))
    have hbad : y ∉ insert t (Q.roots.toFinset : Set ℂ) :=
      fun h => hball hye ⟨h,hyz⟩
    exact ⟨fun h => hbad (Or.inl h), fun h => hbad (Or.inr
      (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h)))⟩
  have hct : ContinuousOn (density k Q t) K := by
    have hnum : ContinuousOn (fun y : ℂ => y-t) K := (continuous_id.sub continuous_const).continuousOn
    have hden : ContinuousOn (fun y : ℂ => Q.eval y) K := Q.continuous.continuousOn
    exact (hnum.div hden (fun y hy => (hsafe y hy).2)).norm.rpow_const
      (fun _ _ => Or.inr (by positivity))
  have hc : ∃ c, 0 < c ∧ ∀ y ∈ K, c ≤ density k Q t y := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, zero_lt_one, by simp [he]⟩
    obtain ⟨y,hy,hmin⟩ := hK.exists_isMinOn hne hct
    have h := hsafe y hy
    exact ⟨density k Q t y,
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr h.1) h.2)) _,
      fun _ h' => hmin h'⟩
  obtain ⟨c,hc,hbound⟩ := hc
  refine ⟨c * (R - R/2), mul_pos hc (sub_pos.mpr (half_lt_self hR)), fun w hw u hu => ?_⟩
  apply crossing_cost (half_pos hR).le hc.le ((min_le_left _ _).trans hw) _ hu
  intro y hry hyR
  apply hbound
  rw [← dist_eq_norm] at hry hyR
  exact ⟨mem_closedBall.mpr hyR.le, fun h => hry.not_ge (mem_ball.mp h).le⟩

theorem distanceTo_pos (hk : 0 < k) (hd : Q.natDegree = k + 1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t : ℂ) {z w : ℂ} (hw : w ≠ z) :
    0 < distanceTo k Q t z {w} := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨δ,hδ,h⟩ := positive_exit_cost k hQ t z (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
  exact hδ.trans_le (le_csInf (pathCosts_nonempty hk hd hm t z w) (h w le_rfl))

end HeunSpectralTrees.Geometry
