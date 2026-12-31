module

public import HeunSpectralTrees.Geometry.SignedCollision
public import HeunSpectralTrees.Geometry.RayLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint control of the initial direction under rescaling -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem inner_start_joint [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ))
    {d : ℂ} (hd₀ : Tendsto (fun i => initialDirection (ξ+u i) (G i) /
        unitDirection (u i)) l (𝓝 d)) (hs : Tendsto S l (𝓝[>] 0)) :
    Tendsto (fun i => unitDirection (innerRay k m P ξ (u i) (G i) (S i)-1)) l (𝓝 d) := by
  obtain ⟨R,W,hR,hn,he⟩ := inner_chart hk m hp
  obtain ⟨τ,hτ,h₁⟩ := innerRay_window hk hm hQ hM h hp hb hg hγ he
  have hγ' := innerRay_limit hk hm hQ.ne_zero hM h hp hb hg hγ
  have hb' := tendsto_nhds_of_tendsto_nhdsWithin hb
  have ht' := hb'.prodMk_nhds (tendsto_const_nhds (x := (1:ℂ)))
  have hw' := innerRay_eval hk hm hQ.ne_zero hM h hp hb hg hγ (hs.mono_right nhdsWithin_le_nhds)
  rw [hγ'.1 _ le_rfl] at hw'
  have hR₀ := hR.continuousAt.tendsto.comp ht'
  have hR₁ := hR.continuousAt.tendsto.comp (hb'.prodMk_nhds hw')
  have hT := (hd₀.mul (unitDirection_tendsto hR₀ hn)).div
    (unitDirection_tendsto hR₁ hn) (unitDirection_nonzero hn)
  rw [mul_div_cancel_right₀ _ (unitDirection_nonzero hn)] at hT
  apply hT.congr'
  filter_upwards [h₁,hg,hb.eventually self_mem_nhdsWithin,ht'.eventually hR.eventually_analyticAt,
    ht'.eventually (hR.continuousAt.eventually_ne hn),hs.eventually (Ioo_mem_nhdsGT hτ),
    hR₁.eventually_ne hn] with i hi hg' hu hR' hn' hs hn''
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
    (fun r hr => ⟨(hi r hr).1,(hi r hr).2.2⟩) (innerRay_direction hp hu (hg'.initial_direction hk hd hQ hM)) (S i) hs
  apply (div_eq_iff (unitDirection_nonzero hn'')).mpr
  rw [← unitDirection_mul]
  exact H.2.symm

theorem slit_of_unit {z : ℂ} (h : unitDirection z ∈ Complex.slitPlane) :
    z ∈ Complex.slitPlane := by
  rcases h with h|h
  · left
    rw [unitDirection,Complex.div_ofReal_re] at h
    exact (div_pos_iff_of_pos_right (norm_pos_iff.mpr
      (show z ≠ 0 from fun he => by simp [he] at h))).mp h
  · right
    rw [unitDirection,Complex.div_ofReal_im] at h
    exact fun he => h (by rw [he,zero_div])

open Real

theorem inner_start_slit (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    {a : ℝ} (ha : a ∈ Icc (-π) π) :
    phase (collisionExponent k m * a / coneExponent k) ∈ Complex.slitPlane := by
  have h₀ := collisionExponent_pos hk hm
  have h₁ : collisionExponent k m < coneExponent k := by
    unfold collisionExponent coneExponent
    exact sub_lt_self _ (by positivity)
  have h₂ : collisionExponent k m * a / coneExponent k - 0 ∈ Ioo (-π) π := by
    rw [sub_zero,mem_Ioo,lt_div_iff₀ (coneExponent_pos k),div_lt_iff₀ (coneExponent_pos k)]
    have h₃ := mul_lt_mul_of_pos_right h₁ pi_pos
    constructor <;> nlinarith [ha.1,ha.2]
  simpa [phase] using (rayLog_polar h₂ zero_lt_one).2

end HeunSpectralTrees.Geometry
