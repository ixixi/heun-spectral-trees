module

public import HeunSpectralTrees.Geometry.DirectionWindow
public import HeunSpectralTrees.Geometry.InnerVelocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convergence of scaled initial directions at a collision -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem inner_initial_direction [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ)) {D : ι → ℂ}
    (hD : ∀ᶠ i in l, Tendsto (fun s => unitDirection (G i s-(ξ+u i))) (𝓝[>] 0) (𝓝 (D i)))
    {d : ℂ} (hd₀ : Tendsto (fun s => unitDirection (γ s-1)) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun i => D i / unitDirection (u i)) l (𝓝 d) := by
  obtain ⟨R,W,hR,hn,he⟩ := inner_chart hk m hp
  obtain ⟨τ,hτ,h₁⟩ := innerRay_window hk hm hQ hM h hp hb hg hγ he
  have hγ' := innerRay_limit hk hm hQ.ne_zero hM h hp hb hg hγ
  have h₂ := inner_geodesic_profile hk hm hγ' hp hR hn he hd₀
  have h₃ := he
  have ht := ((tendsto_const_nhds (x := (0:ℂ))).prodMk_nhds hγ'.tendsto_start).eventually h₃
  obtain ⟨s,hs,⟨hs₀,hs₁,_⟩,hs₂⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 τ from
    Ioo_mem_nhdsGT hτ).and (h₂.and ht)).exists
  have hs₃ : innerChart R (0,γ s) ≠ 0 := by
    intro h₄
    rw [h₄,norm_zero,zero_pow (Nat.succ_ne_zero _)] at hs₀
    exact pow_ne_zero k (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hs.1.ne')) hs₀.symm
  have hb' := tendsto_nhds_of_tendsto_nhdsWithin hb
  have ht' := hb'.prodMk_nhds (tendsto_const_nhds (x := (1:ℂ)))
  have hT := unitDirection_tendsto (hs₂.1.continuousAt.tendsto.comp
    (hb'.prodMk_nhds (tendsto_pi_nhds.mp hγ s))) hs₃
  have hT' := hT.div (unitDirection_tendsto (hR.continuousAt.tendsto.comp ht') hn)
    (unitDirection_nonzero hn)
  rw [hs₁,mul_div_cancel_right₀ _ (unitDirection_nonzero hn)] at hT'
  apply hT'.congr'
  filter_upwards [h₁,hg,hD,hb.eventually self_mem_nhdsWithin,ht'.eventually hR.eventually_analyticAt,
    ht'.eventually (hR.continuousAt.eventually_ne hn)] with i hi hg' hd' hu hR' hn'
  let w := innerRay k m P ξ (u i) (G i)
  have hw : Tendsto w (𝓝[>] 0) (𝓝 1) := by
    have hw' : Continuous w :=
      ((hg'.2.1.comp (continuous_const.mul continuous_id)).sub continuous_const).div_const _
    have hlim := (hw'.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
    rw [ContinuousWithinAt,show w 0 = 1 from innerRay_start m hp hu hg' le_rfl] at hlim
    exact hlim
  have hc := Complex.ofReal_ne_zero.mpr (collisionScale_pos k m hp hu).ne'
  have H := inner_chart_profile hk hτ
    (div_ne_zero (mul_ne_zero (mul_ne_zero hp (pow_ne_zero m (show u i ≠ 0 from hu)))
      (pow_ne_zero k hc)) (pow_ne_zero (k+1) (show u i ≠ 0 from hu)))
    hw (m := m) (P := P) (ξ := ξ)
    (fun _ hr => innerRay_velocity hk hd hQ hM h hp hu hg' hr.1) hR' hn'
    (fun r hr => ⟨(hi r hr).1,(hi r hr).2.2⟩) (innerRay_direction hp hu hd') s hs
  exact (div_eq_iff (unitDirection_nonzero hn')).mpr H.2

end HeunSpectralTrees.Geometry
