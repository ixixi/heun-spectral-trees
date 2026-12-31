module

public import HeunSpectralTrees.Main.Regularity
public import HeunSpectralTrees.Selection.RankEnvelope
import Mathlib.Tactic.Ring

/-! # First derivatives of the active functions at a tie -/
@[expose] public noncomputable section
namespace HeunSpectralTrees

open Selection Geometry Filter Topology Polynomial Set Complex
variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ}

theorem active_at_moments (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hc : rayMoment γ t ≠ rayMoment δ t) :
    DistinctActiveAt (fun w => metricHeight k Q w - heightConstant k) t := by
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have eq := rootPolynomial_of_monic hQ hξ
  subst Q
  let p : Marked k := (ξ,t)
  obtain ⟨F,hF,he,hv,hg,_⟩ := variation_envelope (p := p) hk hm hq
  let I₀ := {η // RayAt p η}
  let f (η : I₀) (w : ℂ) := (F η (ξ,w)).re - heightConstant k
  let d (η : I₀) := (k:ℂ)⁻¹ * rayMoment η.val t
  have h (η : I₀) : HasDerivAt (fun w => F η (ξ,w)) (d η) t := by
    have hl : HasDerivAt (fun w => (ξ,w)) ((0,1) : Marked k) t :=
      (hasDerivAt_const t ξ).prodMk (hasDerivAt_id' t)
    have h' := (hF η).differentiableAt.hasFDerivAt.comp_hasDerivAt t hl
    rw [hv η] at h'
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero,one_mul] at h'
    exact h'
  have h₁ (η : I₀) := (Complex.reCLM.hasFDerivAt.comp t
    (h η).complexToReal_fderiv).sub_const (heightConstant k)
  let a : I₀ := ⟨γ,hγ⟩
  let b : I₀ := ⟨δ,hδ⟩
  refine ⟨f a,f b,(h₁ a).differentiableAt,(h₁ b).differentiableAt,
    congrArg (· - heightConstant k) (he a),congrArg (· - heightConstant k) (he b),?_,?_⟩
  · have h' : Tendsto (fun w => (ξ,w)) (𝓝 t) (𝓝 p) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [h'.eventually hg] with w hw
    exact ⟨sub_le_sub (hw.2 (mem_range_self a)) le_rfl,sub_le_sub (hw.2 (mem_range_self b)) le_rfl⟩
  · intro hh
    have eqd := ((h₁ a).fderiv.symm.trans hh).trans (h₁ b).fderiv
    have hd' : d a = d b := by
      apply Complex.ext
      · have hr : (d a * 1).re = (d b * 1).re := DFunLike.congr_fun eqd (1:ℂ)
        simpa using hr
      · have hi : (d a * I).re = (d b * I).re := DFunLike.congr_fun eqd I
        simpa using congrArg Neg.neg hi
    exact hc (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne' : (k:ℂ) ≠ 0)) hd')

end HeunSpectralTrees
