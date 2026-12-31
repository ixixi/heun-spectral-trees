module

public import HeunSpectralTrees.Geometry.InnerLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linearity of the lifted coordinate in the original arclength -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ z b : ℂ} {γ : ℝ → ℂ}
    {θ α ρ r s : ℝ} {V R : AnnularPair → ℂ} {ι : Type*} {l : Filter ι} {u : ι → ℂ}


variable {L : ℂ} {F : ℂ → ℂ} {K M : ℝ}

theorem IsShortestRay.linear_from_zero (hγ : IsShortestRay k Q b γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (hK : 0 < K) (h₀ : Tendsto (fun s => F (γ s)) (𝓝[>] 0) (𝓝 0))
    (hF : ∀ s ∈ Ioo 0 K, AnalyticAt ℂ F (γ s) ∧ deriv F (γ s) ^ k = (γ s-b)/Q.eval (γ s)) :
    ∃ c : ℂ, ∀ s ∈ Ioo 0 K, F (γ s) = (s:ℂ)*c := by
  obtain ⟨x,hx⟩ := exists_between hK
  let c := deriv F (γ x) * deriv γ x
  have h₁ (t) (ht : t ∈ Ioo 0 K) : F (γ t)-F (γ x) = ((t-x:ℝ):ℂ)*c :=
    (hγ.flat_affine hk hd hQ hM isOpen_Ioo isPreconnected_Ioo
      (fun t ht => ⟨ht.1,hF t ht⟩) hx ht).2
  have h₂ : (0:ℂ)-F (γ x) = ((0-x:ℝ):ℂ)*c :=
    tendsto_nhds_unique_of_eventuallyEq (h₀.sub_const _)
      (((Complex.continuous_ofReal.tendsto _).comp
        (((tendsto_id (x := 𝓝[>] (0:ℝ))).mono_right nhdsWithin_le_nhds).sub_const x)).mul_const _)
      (Eventually.mono (Ioo_mem_nhdsGT hK) h₁)
  rw [Complex.ofReal_sub,Complex.ofReal_zero,zero_sub,zero_sub,neg_mul,neg_inj] at h₂
  refine ⟨c,fun s hs => ?_⟩
  have h₃ := h₁ s hs
  rw [h₂,Complex.ofReal_sub,sub_mul] at h₃
  exact sub_left_inj.mp h₃

theorem IsShortestRay.lift_time (hγ : IsShortestRay k Q (ξ+b) γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) (hn : m+n=k+1) (hp : P.eval ξ ≠ 0)
    (h : Q = (X-C ξ)^m * P) (ht : phase θ ^ n = unitDirection (P.eval ξ))
    (hL : Complex.exp L = b)
    (hF : ∀ w ∈ innerPatch K, HasDerivAt F (perturbedForm k m (collisionUnit k P ξ) b w) w)
    (h₀ : Tendsto F (𝓝[innerSlit] 1) (𝓝 0)) (hM' : 0 < M)
    (hW : ∀ s ∈ Ioc 0 M, innerRay k m P ξ b γ s ∈ innerPatch K) :
    ∃ c : ℂ, ∀ s ∈ Ioo 0 (collisionScale k m P ξ b * M),
      innerLift k m P ξ θ b L F (γ s) = (s:ℂ)*c := by
  have hb := hL.symm.trans_ne (Complex.exp_ne_zero _)
  have hσ := collisionScale_pos k m hp hb
  have hσ' := mul_pos hσ hM'
  have hw (s) (hs : s ∈ Ioo 0 (collisionScale k m P ξ b * M)) :
      (γ s-ξ)/b ∈ innerPatch K := by
    have hx : s / collisionScale k m P ξ b ∈ Ioc 0 M :=
      ⟨div_pos hs.1 hσ,(div_le_iff₀ hσ).mpr (by rw [mul_comm]; exact hs.2.le)⟩
    simpa only [innerRay,mul_div_cancel₀ _ hσ.ne'] using hW _ hx
  refine hγ.linear_from_zero hk hd hQ hM hσ' ?_ (fun s hs =>
    innerLift_power hk hn hp h ht hL hF (hw s hs))
  have hx : Tendsto (fun s => (γ s-ξ)/b) (𝓝[>] 0) (𝓝[innerSlit] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [add_sub_cancel_left,div_self hb] using! (hγ.tendsto_start.sub_const ξ).div_const b
    · filter_upwards [Ioo_mem_nhdsGT hσ'] with s hs using (hw s hs).1
  simpa only [mul_zero] using! (((h₀.comp hx).const_mul
    (Complex.exp ((collisionExponent k m:ℂ)*L))).const_mul (branchScale k m P ξ θ))

end HeunSpectralTrees.Geometry
