module

public import HeunSpectralTrees.Selection.GlueMapPower

/-!
# The unfolded coordinate is regular including the tip
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z : ℂ}
    {Γ : Bool → ℝ → ℂ} {B G P : ℂ → ℂ}

theorem Unfolding.regular_everywhere
    (hp : Unfolding k a (seamWidth Γ) (pairSector Γ) G P)
    (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hz : z ∈ pairSector Γ) : deriv P z ≠ 0 := by
  by_cases he : z = a
  · subst z
    exact hp.regular
  have hk : 0 < k-1 := Nat.sub_pos_of_lt h.order
  obtain ⟨F,c,hf,hc⟩ := h.regular_interior hd hz he
  let d := (-wedgeTip k (seamWidth Γ))^k
  have heq : (fun w ↦ P w ^ (k-1) * d) =ᶠ[𝓝 z] (fun w ↦ (F w - c)^k) := by
    filter_upwards [h.open_sector.mem_nhds hz,hf,hc] with w hw hw' hh
    rw [← hh,hd.field_power h.pos hw hw'.1 hw'.2.1 hw'.2.2.2]
    exact hp.power w hw
  have hn : F z - c ≠ 0 := by
    intro h₀
    have hv := heq.self_of_nhds
    change P z ^ (k-1) * d = (F z - c)^k at hv
    rw [h₀,zero_pow h.pos.ne'] at hv
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr he))
      (pow_ne_zero _ (h.development_nonzero hd z hz)) ((hp.power z hz).symm.trans hv)
  have h₁ := (((hp.analytic z hz).differentiableAt.hasDerivAt.pow (k-1)).mul_const d)
  have h₂ := (hf.self_of_nhds.2.2.1.differentiableAt.hasDerivAt.sub_const c).pow k
  have hh := (h₁.congr_of_eventuallyEq heq.symm).unique h₂
  intro h₀
  rw [h₀,mul_zero,zero_mul] at hh
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  exact mul_ne_zero (mul_ne_zero hk' (pow_ne_zero _ hn)) (hf.self_of_nhds.nonzero h.pos)
    hh.symm

end HeunSpectralTrees.Selection
