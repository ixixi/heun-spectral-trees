module

public import HeunSpectralTrees.Geometry.LevelBounds
public import HeunSpectralTrees.Geometry.Geodesic
import Mathlib.Tactic.Linarith

/-! # Existence of a shortest segment to each sufficiently high level -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Metric Filter

variable {k : ℕ} {Q : Polynomial ℂ}

/-- A high level lies entirely on the regular exterior sheet. It is bounded,
closed, and meets the positive real axis. -/
theorem compact_high_levels (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (t : ℂ) :
    ∀ᶠ L : ℝ in atTop, (highLevel k Q t L).Nonempty ∧ IsCompact (highLevel k Q t L) := by
  obtain ⟨A,hA,hcont⟩ := continuous_endHeight_outside hd hQ t
  obtain ⟨C,hC,hbound⟩ := endHeight_bound_all hk hd hQ t
  have hclose (z : ℂ) (hz : endRadius Q t ≤ ‖z‖) :
      -C ≤ endHeight k Q t z - Real.log ‖z‖ ∧ endHeight k Q t z - Real.log ‖z‖ ≤ C :=
    abs_le.mp ((hbound z hz).trans (div_le_self hC.le ((one_le_endRadius Q t).trans hz)))
  let R := max (A+1) (endRadius Q t)
  have hAR : A < R := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hR := hA.trans hAR
  have hr : endRadius Q t ≤ R := le_max_right _ _
  filter_upwards [eventually_ge_atTop (Real.log R + C)] with L hL
  let B := Real.exp (L+C)
  have hB : R ≤ B := (Real.log_le_iff_le_exp hR).mp (by linarith)
  have hb : 0 < B := hR.trans_le hB
  have hn (x : ℝ) (hx : R ≤ x) : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR.trans_le hx)]
  constructor
  · let f := fun x : ℝ => endHeight k Q t x
    have hf : ContinuousOn f (Icc R B) := by
      intro x hx
      have hc := hcont (x : ℂ) (by rw [hn x hx.1]; exact hAR.trans_le hx.1)
      exact (hc.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hlow : f R ≤ L := by
      have hh := (hclose R (by rw [hn R le_rfl]; exact hr)).2
      rw [hn R le_rfl] at hh
      unfold f
      linarith
    have hhigh : L ≤ f B := by
      have hh := (hclose B (by rw [hn B hB]; exact hr.trans hB)).1
      rw [hn B hB, show Real.log B = L+C from Real.log_exp _] at hh
      unfold f
      linarith
    obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc hB hf ⟨hlow,hhigh⟩
    exact ⟨x, (hr.trans hx.1).trans_eq (hn x hx.1).symm, hfx⟩
  · let K := closedBall (0:ℂ) B \ ball 0 R
    have hc : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
    have hkr (z : ℂ) (hz : z ∈ K) : R ≤ ‖z‖ := by
      simpa using (not_lt.mp (mt mem_ball.mpr hz.2))
    have he : highLevel k Q t L = K ∩ endHeight k Q t ⁻¹' {L} := by
      ext z
      constructor
      · rintro ⟨hz,hz'⟩
        have hp : 0 < ‖z‖ := zero_lt_one.trans_le ((one_le_endRadius Q t).trans hz)
        obtain ⟨h₁,h₂⟩ := hclose z hz
        rw [hz'] at h₁ h₂
        have hl : R ≤ ‖z‖ := (Real.log_le_log_iff hR hp).mp (by linarith)
        have hu : ‖z‖ ≤ B := (Real.log_le_iff_le_exp hp).mp (by linarith)
        exact ⟨⟨mem_closedBall.mpr (by simpa using hu),
          fun h => hl.not_gt (by simpa using mem_ball.mp h)⟩,hz'⟩
      · exact fun h => ⟨hr.trans (hkr z h.1),h.2⟩
    have hf : ContinuousOn (endHeight k Q t) K :=
      fun z hz => (hcont z (hAR.trans_le (hkr z hz))).continuousWithinAt
    rw [he]
    exact hc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hc.isClosed
      isClosed_singleton) inter_subset_left

/-- A nearest point of a compact set realizes the infimum over all finite
competitors, using the same distance as the high-level test. -/
theorem compact_nearest (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t z : ℂ)
    {K : Set ℂ} (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ w ∈ K, distanceTo k Q t z K = distanceTo k Q t z {w} := by
  have hcont : Continuous (fun w => distanceTo k Q t z {w}) :=
    (continuous_distanceTo hk hd hm t).comp (continuous_const.prodMk continuous_id)
  obtain ⟨w, hw, hmin⟩ := hc.exists_isMinOn hne hcont.continuousOn
  have hmono : pathCosts k Q t z {w} ⊆ pathCosts k Q t z K := by
    rintro u ⟨L,v,hL,hv,hfin,hf,he⟩
    exact ⟨L,v,hL,hv,(mem_singleton_iff.mp hfin).symm ▸ hw,hf,he⟩
  have h₁ := pathCosts_nonempty hk hd hm t z w
  refine ⟨w,hw,le_antisymm (le_csInf h₁ (fun u hu => distanceTo_le k Q t (hmono hu))) ?_⟩
  apply le_csInf (h₁.mono hmono)
  rintro u ⟨L,v,hL,hv,hfin,hf,he⟩
  exact (hmin hfin).trans (distanceTo_le k Q t ⟨L,v,hL,hv,rfl,hf,he⟩)

/-- The high-level minimization problem has a continuous unit-speed solution
from the moving tip, without taking the existence of an end ray as an input. -/
theorem high_level_segment (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t : ℂ) :
    ∀ᶠ L : ℝ in atTop,
      let D := distanceTo k Q t t (highLevel k Q t L)
      let hD := distanceTo_nonneg k Q t t (highLevel k Q t L)
      ∃ γ : Icc (0 : ℝ) D → ℂ, Continuous γ ∧ γ ⟨0,le_rfl,hD⟩ = t ∧
        γ ⟨D,hD,le_rfl⟩ ∈ highLevel k Q t L ∧
        ∀ x y, distanceTo k Q t (γ x) {γ y} = |y.val-x.val| := by
  filter_upwards [compact_high_levels hk hd hQ t] with L h
  obtain ⟨w,hw,he⟩ := compact_nearest hk hd hm t t h.2 h.1
  obtain ⟨γ,hc,h₀,h₁,hγ⟩ := geodesic_between hk hd hQ hm t t w he
    (distanceTo_nonneg k Q t t _)
  exact ⟨γ,hc,h₀,h₁.symm ▸ hw,hγ⟩

end HeunSpectralTrees.Geometry
