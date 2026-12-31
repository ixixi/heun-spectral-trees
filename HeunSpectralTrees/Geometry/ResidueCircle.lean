module

public import HeunSpectralTrees.Geometry.ResidueShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The annular residue is constant throughout the logarithmic strip -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


def logStrip (r ρ : ℝ) (b : ℂ) :=
  {L : ℂ | Real.log (‖b‖ * r) < L.re} ∩ {L : ℂ | L.re < Real.log ρ}

theorem logStrip_iff (hr : 1 < r) (hρ : 0 < ρ) (hb : b ≠ 0) :
    L ∈ logStrip r ρ b ↔ ‖b‖ * r < ‖Complex.exp L‖ ∧ ‖Complex.exp L‖ < ρ := by
  rw [Complex.norm_exp]
  exact and_congr (Real.log_lt_iff_lt_exp
    (mul_pos (norm_pos_iff.mpr hb) (zero_lt_one.trans hr))) (Real.lt_log_iff_exp_lt hρ)

theorem RootExpansion.strip_dilation (hx : RootExpansion k m P ξ V R ρ r D C)
    (hb : b ≠ 0) (hL : L ∈ logStrip r ρ b) :
    SolvesDilation (collisionExponent k m) (annularForm k (collisionUnit k P ξ)) V R
      (annularPoint b L) := by
  obtain ⟨h₁,h₂⟩ := (logStrip_iff hx.inner_gt hx.outer_pos hb).mp hL
  refine (hx.domain _ _ h₂ ?_).2.2
  rw [Complex.exp_neg,norm_mul,norm_inv,← div_eq_mul_inv,← one_div]
  rw [div_lt_div_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _))
    (zero_lt_one.trans hx.inner_gt),one_mul]
  exact h₁

theorem RootExpansion.strip_residue
    (hx : RootExpansion k m P ξ V R ρ r D C) (hα : collisionExponent k m = 1) :
    ∀ᶠ b in 𝓝[≠] (0:ℂ), ∀ L ∈ logStrip r ρ b, annularResidue 1 R b L = b*C b := by
  obtain ⟨M,hM⟩ := exists_gt r
  have hM' := (zero_lt_one.trans hx.inner_gt).trans hM
  obtain ⟨K,hK,hk'⟩ := (hx.overlap.and (eventually_gt_atTop M)).exists
  have hw : (M:ℂ) ∈ exteriorSlit r ∩ ball (0:ℂ) K := by
    simp only [exteriorSlit,mem_inter_iff,mem_ofPred_eq,mem_ball,dist_zero_right,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM']
    exact ⟨⟨hM,Or.inl hM'⟩,hk'⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hK,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (div_pos hx.outer_pos hM'))]
      with b hb hh hsmall L hL
  change b ≠ 0 at hb
  have ht : Complex.log b + Complex.log (M:ℂ) ∈ logStrip r ρ b := by
    rw [logStrip_iff hx.inner_gt hx.outer_pos hb,Complex.exp_add,Complex.exp_log hb,
      Complex.exp_log (Complex.ofReal_ne_zero.mpr hM'.ne'),norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hM']
    exact ⟨mul_lt_mul_of_pos_left hM (norm_pos_iff.mpr hb),
      (lt_div_iff₀ hM').mp (by simpa [mem_ball] using hsmall)⟩

  have ho : IsOpen (logStrip r ρ b) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hpre : Convex ℝ (logStrip r ρ b) :=
    (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have hd (z) (hz : z ∈ logStrip r ρ b) : HasDerivAt (annularResidue 1 R b) 0 z := by
    have h₁ := annularResidue_deriv (hx.strip_dilation hb hz)
    rwa [hα] at h₁
  have h₁ := ho.is_const_of_deriv_eq_zero hpre.isPreconnected
    (show DifferentiableOn ℂ (annularResidue 1 R b) (logStrip r ρ b) from fun z hz =>
      (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hL ht
  exact h₁.trans (MatchesInterior.residue hh hα hw (Complex.exp_log hb))

end HeunSpectralTrees.Geometry
