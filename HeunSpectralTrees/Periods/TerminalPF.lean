module

public import HeunSpectralTrees.Periods.EndShift
public import HeunSpectralTrees.Periods.ExteriorPF
import Mathlib.Tactic.Ring

/-! # Terminal contribution to the relative Picard–Fuchs equation -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t s w : ℂ} {x R : ℝ}

theorem endY_continuous (hk : 0 < k) (hr : endRegion k Q t w)
    (hs : s ∈ closedBall t 1) :
    ContinuousOn (endY k Q w s) (Icc 0 1) := by
  intro x hx
  have h := hr x hx
  have ha := (endFactor_analytic hk h.1 (h.2 s hs)).continuousAt
  have hw : ContinuousAt (fun x : ℝ => (x:ℂ)*w) x := by fun_prop
  exact (hw.mul (ha.comp' (f := fun x : ℝ => (x:ℂ)*w) hw)).continuousWithinAt

theorem terminal_pf (hk : 2 ≤ k) (hm : Q.Monic) (hd : Q.natDegree = k+1)
    (hr : endRegion k Q t w) (hw : w ≠ 0) :
    ∀ᶠ s in 𝓝 t, -alpha k * pfOperator k Q (endC k Q w) s =
      (k:ℂ)⁻¹ * (1 - pathBracket k Q s (endZ w) (endY k Q w s) 1) := by
  have hk' : 0 < k := by omega
  obtain ⟨R,hR,hb⟩ := end_gap_bound hr hw
  have hz (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : DifferentiableAt ℝ (endZ w) x := by
    have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne') hw
    exact DifferentiableAt.inv (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => (x:ℂ)*w) x) hn
  have h₀ : t ∈ closedBall t 1 := mem_closedBall_self zero_le_one
  have hn := fun x hx => end_gap hr hw h₀ (x := x) (Ioo_subset_Ioc_self hx)
  have hb' := fun x hx => hb x (Ioo_subset_Ioc_self hx)
  let U := ball t (min 1 (1/(2*R)))
  have ha : EqOn (endC k Q w) (fun u => -(k:ℂ)⁻¹ *
      etaGerm k t (endZ w) (endY k Q w t) u) U := by
    intro a hu
    dsimp only
    rw [endC,eta_integral k hR hb' hn (ball_subset_ball (min_le_right _ _) hu)]
    congr 1
    apply integral_congr_ae
    filter_upwards [show Ioo (0:ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
      with x hx
    rw [pathDensity,pathDensity,end_shift hk hd hr hw hR hb hu (Ioo_subset_Ioc_self hx)]
  filter_upwards [show U ∈ 𝓝 t from ball_mem_nhds t (by positivity)] with s hs
  have hs' : s ∈ closedBall t 1 := ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hs)
  have hs'' : s ∈ ball t (1/(2*R)) := ball_subset_ball (min_le_right _ _) hs
  have hhe : EqOn (pathBracket k Q s (endZ w)
      (shiftedLift k t s (endZ w) (endY k Q w t)))
      (pathBracket k Q s (endZ w) (endY k Q w s)) (Ioc 0 1) := by
    intro x hx
    rw [pathBracket,pathBracket,end_shift hk hd hr hw hR hb hs hx]
  have he := end_at_infinity hk' hm hw s
  have hcl := bracket_end (k := k) (Q := Q) (t := s) (one_pow k) he.1 he.2
    ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).mono
      fun x hx => end_cover hk' hd hw hx.1 (hr x (Ioc_subset_Icc_self hx)).1 s)
  have hzc : ContinuousOn (endZ w) (Ioc 0 1) :=
    fun x hx => (hz x hx).continuousAt.continuousWithinAt
  have hg : ContinuousOn (pathBracket k Q s (endZ w) (endY k Q w s)) (Ioc 0 1) :=
    ((Q.continuous.comp_continuousOn hzc).mul
      ((endY_continuous hk' hr hs').mono Ioc_subset_Icc_self)).div
      ((hzc.sub continuousOn_const).pow k) fun _ hx => pow_ne_zero _ (end_gap hr hw hs' hx)
  have hm' : 𝓝[<] (1:ℝ) ≤ 𝓝[Ioc 0 1] 1 :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Ioc_self)
  have hcr := (hg 1 ⟨zero_lt_one,le_rfl⟩).tendsto.mono_left hm'
  have hp := piece_pf hk hd.le (fun x hx => hz x (Ioo_subset_Ioc_self hx))
    ((endY_continuous hk' hr h₀).mono Ioo_subset_Icc_self) hn
    (fun x hx => end_cover hk' hd hw hx.1 (hr x (Ioo_subset_Icc_self hx)).1 t)
    hR hb' (end_eta_integrable hk' hr hw) hs''
    (hcl.congr' ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).mono
      fun _ hx => (hhe hx).symm))
    (hcr.congr' ((show ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).mono
      fun _ hx => (hhe (Ioo_subset_Ioc_self hx)).symm))
  rw [pf_congr k Q (ha.eventuallyEq_of_mem (isOpen_ball.mem_nhds hs)),pf_const_mul,
    mul_left_comm,hp]
  ring

end HeunSpectralTrees.Periods
