module

public import HeunSpectralTrees.Selection.GlueApexAvoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A single full-turn parameter at the apex
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {z t D : ℂ} {Γ : Bool → ℝ → ℂ}
    {F G : ℂ → ℂ}

def wedgeUnroll (k : ℕ) (D z : ℂ) :=
  onLine (arcParam D (unitDirection z) / stretch k) (Real.log ‖z‖ / stretch k)

theorem arcParam_full (hd : ‖D‖ = 1) (hz : z ≠ 0) :
    arcParam D (unitDirection z) ∈ Ico 0 (2*π) ∧
      phase (arcParam D (unitDirection z)) * D = unitDirection z := by
  by_cases he : unitDirection z = D
  · have hn := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
    rw [he,arcParam,cutAngle,div_neg,div_self hn,Complex.arg_neg_one,sub_self]
    exact ⟨⟨le_rfl,Real.two_pi_pos⟩,by simp [phase]⟩
  obtain ⟨hh,hp⟩ := arcParam_spec hd (direction_norm_one hz) he
  exact ⟨⟨hh.1.le,hh.2⟩,hp⟩

theorem wedgeUnroll_right (hk : 0 < k) (hd : D^(k+1) = 1) (hz : z ≠ 0) :
    wedgeParameter k D (wedgeUnroll k D z) = z ∧
      (wedgeUnroll k D z).im ∈ Ico 0 (flatGap k + 2*π) := by
  have hp := stretch_pos hk
  obtain ⟨ha,he⟩ := arcParam_full (Complex.norm_eq_one_of_pow_eq_one hd (Nat.succ_ne_zero _)) hz
  constructor
  · rw [wedgeUnroll,wedgeParameter_line,mul_div_cancel₀ _ hp.ne',he]
    have hr : departureScale k (Real.exp (Real.log ‖z‖ / stretch k)) = ‖z‖ := by
      rw [departureScale,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
        ← show stretch k = (k:ℝ) / ((k:ℝ)+1) from rfl,div_mul_cancel₀ _ hp.ne',Real.exp_log (norm_pos_iff.mpr hz)]
    rw [hr,unitDirection,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr hz))]
  · rw [wedgeUnroll,(onLine_parts _ _).2]
    refine ⟨div_nonneg ha.1 hp.le, (div_lt_iff₀ hp).mpr ?_⟩
    rw [mul_comm, mul_add,stretch_gap hk,stretch_full]
    exact ha.2

theorem ApexChart.unroll (h : ApexChart ξ t F G) (hk : 0 < k) (hd : D^(k+1) = 1) :
    let W := fun z ↦ wedgeUnroll k D (F z)
    Tendsto W (𝓝[≠] t) leftEnd ∧
      ∀ᶠ z in 𝓝[≠] t, wedgeInverse k G D (W z) = z ∧
        (W z).im ∈ Ico 0 (flatGap k+2*π) := by
  have hn : ∀ᶠ z in 𝓝[≠] t, F z ≠ 0 := by
    filter_upwards [h.local_left.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz' he
    exact hz' (hz.2.1.symm.trans ((congrArg G he).trans h.inverse_base))
  have ht := h.local_left.self_of_nhds.1.continuousAt.tendsto.norm
  rw [h.base,norm_zero] at ht
  have hh : Tendsto (fun z ↦ ‖F z‖) (𝓝[≠] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,
      hn.mono fun _ hz ↦ norm_pos_iff.mpr hz⟩
  constructor
  · apply tendsto_comap_iff.mpr
    refine ((Real.tendsto_log_nhdsGT_zero.comp hh).atBot_div_const (stretch_pos hk)).congr ?_
    intro z
    exact (onLine_parts _ _).1.symm
  · filter_upwards [h.local_left.filter_mono nhdsWithin_le_nhds,hn] with z hz hz'
    obtain ⟨he,hi⟩ := wedgeUnroll_right hk hd hz'
    exact ⟨by rw [wedgeInverse,he,hz.2.1],hi⟩

end HeunSpectralTrees.Selection
