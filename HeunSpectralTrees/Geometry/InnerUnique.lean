module

public import HeunSpectralTrees.Geometry.InnerProfile
public import HeunSpectralTrees.Geometry.SignedInner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniqueness of an inner geodesic with prescribed signed angle -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {R W : ℂ × ℂ → ℂ} {d : ℂ} {a : ℝ}

theorem inner_geodesic_profile (hk : 0 < k) (hm : m < k) (hγ : IsGeodesicRay k (X^m) 1 γ)
    (hp : P.eval ξ ≠ 0) (hR : AnalyticAt ℂ R (0,1)) (hn : R (0,1) ≠ 0)
    (he : ∀ᶠ q in 𝓝 ((0:ℂ),(1:ℂ)), AnalyticAt ℂ (innerChart R) q ∧
        W (q.1,innerChart R q) = q.2 ∧
        (coneExponent k:ℂ)^k * innerChart R q *
          deriv (fun z => innerChart R (q.1,z)) q.2 ^ k =
            (q.2-1) / innerPolynomial m P ξ q.1 q.2)
    (hdir : Tendsto (fun s => unitDirection (γ s-1)) (𝓝[>] 0) (𝓝 d)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ‖innerChart R (0,γ s)‖^(k+1) = ‖(s:ℂ)‖^k ∧
      unitDirection (innerChart R (0,γ s)) = d * unitDirection (R (0,1)) ∧
      W (0,innerChart R (0,γ s)) = γ s := by
  have hQ : (X:Polynomial ℂ)^m ≠ 0 := pow_ne_zero _ X_ne_zero
  have hM := inner_multiplicity hm
  obtain ⟨c,hc,h₁⟩ := hγ.constant_phase hk hQ hM
  obtain ⟨τ,hτ,h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((tendsto_const_nhds (x := (0:ℂ))).prodMk_nhds hγ.tendsto_start).eventually he)
  have h₃ : (∀ s ∈ Ioo 0 τ, DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ (deriv γ) s ∧
      ((γ s-1) / innerPolynomial m P ξ 0 (γ s)) * deriv γ s ^ k = c) := by
    intro s hs
    refine ⟨hγ.differentiableAt hk hQ hM hs.1,hγ.acceleration hk hQ hM hs.1,?_⟩
    have h₄ := (hγ.regular hk hQ hM hs.1).2
    rw [innerPolynomial_zero m hp,div_mul_eq_mul_div,h₁ s hs.1,eval_pow,eval_X]
    rw [eval_pow,eval_X] at h₄
    exact mul_div_cancel_left₀ _ h₄
  have hf := inner_chart_profile hk hτ (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero))
    hγ.tendsto_start h₃ hR hn (fun _ hs => ⟨(h₂ hs).1,(h₂ hs).2.2⟩) hdir
  filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
  refine ⟨?_,(hf s hs).2,(h₂ hs).2.1⟩
  rw [← norm_pow,(hf s hs).1,norm_mul,hc,one_mul,norm_pow]

theorem inner_geodesic_unique (hk : 0 < k) (hm : m < k)
    (hγ : IsGeodesicRay k (X^m) 1 γ) (hδ : IsGeodesicRay k (X^m) 1 δ)
    (hγ' : Tendsto (fun s => unitDirection (γ s-1)) (𝓝[>] 0) (𝓝 d))
    (hδ' : Tendsto (fun s => unitDirection (δ s-1)) (𝓝[>] 0) (𝓝 d)) : γ = δ := by
  have hp : (1:Polynomial ℂ).eval 0 ≠ 0 := by simp
  obtain ⟨R,W,hR,hn,he⟩ := inner_chart hk m hp
  obtain ⟨s,hs,⟨h₁,h₂,h₃⟩,h₄,h₅,h₆⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from
    self_mem_nhdsWithin).and ((inner_geodesic_profile hk hm hγ hp hR hn he hγ').and
      (inner_geodesic_profile hk hm hδ hp hR hn he hδ'))).exists
  have h₇ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.succ_ne_zero _)).mp
    (h₁.trans h₄.symm)
  have h₈ := h₂.trans h₅.symm
  have h₉ : innerChart R (0,δ s) ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_pow (Nat.succ_ne_zero _)] at h₄
    exact (pow_ne_zero k (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hs.ne'))) h₄.symm
  rw [unitDirection,unitDirection,h₇,div_left_inj'
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₉))] at h₈
  rw [h₈] at h₃
  exact hγ.eq_of_meeting hδ hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm)
    hs hs (h₃.symm.trans h₆)

theorem signed_inner_unique (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) (hδ : IsGeodesicRay k (X^m) 1 δ)
    (hγ' : Tendsto (fun s => (γ s).arg) atTop (𝓝 a))
    (hδ' : Tendsto (fun s => (δ s).arg) atTop (𝓝 a)) : γ = δ := by
  have h (w : ℝ → ℂ) (hw : IsGeodesicRay k (X^m) 1 w)
      (hw' : Tendsto (fun s => (w s).arg) atTop (𝓝 a)) :
      Tendsto (fun s => unitDirection (w s-1)) (𝓝[>] 0)
        (𝓝 (phase (collisionExponent k m * a / coneExponent k))) := by
    obtain ⟨b,_,h₁,h₂⟩ := signed_inner_angle hk hm hm' hw
    rw [tendsto_nhds_unique h₁ hw'] at h₂
    apply (continuous_phase.continuousAt.tendsto.comp h₂).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact phase_arg (sub_ne_zero.mpr (hw.regular hk (pow_ne_zero _ X_ne_zero)
      (inner_multiplicity hm) hs).1)
  exact inner_geodesic_unique hk hm hγ hδ (h _ hγ hγ') (h _ hδ hδ')

end HeunSpectralTrees.Geometry
