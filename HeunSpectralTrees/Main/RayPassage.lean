module

public import HeunSpectralTrees.Main.RayRadii
public import HeunSpectralTrees.Main.RayGauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The limiting phase of the frame on a transverse circle -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Set Filter Topology Metric Complex
open scoped Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {D : ℂ → ℂ} {l : Filter ℝ}
variable {γ : ℝ → ℂ} {a b r α : ℝ} {B : ℂ} {V : ℝ → ℝ → ℂ} {θ : ℝ → ℝ}

structure Passage (l : Filter ℝ) (γ : ℝ → ℂ) (t : ℂ) (a : ℝ) (θ : ℝ → ℝ) : Prop where
  cross : ∀ᶠ r in l, SimpleCrossing γ t r ∧
    turnPoint t r (θ r) = γ (crossingTime γ t r)
  angle : Tendsto θ l (𝓝 a)
  velocity : Tendsto (fun r => unitDirection (deriv γ (crossingTime γ t r))) l (𝓝 (phase a))

theorem point_representation {x : ℂ} (hr : ‖x-t‖ = r) (ha : unitDirection (x-t) = phase a) :
    turnPoint t r a = x := by
  unfold turnPoint
  rw [←ha,←hr,unitDirection]
  by_cases h : x-t = 0
  · rw [sub_eq_zero.mp h]
    simp
  rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]
  abel

theorem passage_tip (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (ha : RadialAngles γ t a b) :
    ∃ θ, Passage (𝓝[>] 0) γ t a θ := by
  have ht := crossing_limit_tip hγ hk hd hQ hm
  have hv := (ha.velocity hγ hk hd hQ hm).comp ht
  obtain ⟨f,_,hf,hf',_⟩ := ha
  refine ⟨f ∘ crossingTime γ t,?_,hf'.comp ht,hv⟩
  filter_upwards [crossing_tip hγ hk hd hQ hm hq] with r hr
  exact ⟨hr,point_representation hr.2.2.1 (hf _ hr.2.1)⟩

theorem passage_end (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ha : RadialAngles γ t a b) :
    ∃ θ, Passage atTop γ t b θ := by
  have ht := crossing_limit_end hγ hk hd hQ hm
  have hv := (hγ.terminal_directions hk hd hQ hm).2.2.comp ht
  rw [← ha.terminal hγ hk hd hQ hm] at hv
  obtain ⟨f,_,hf,_,hf'⟩ := ha
  refine ⟨f ∘ crossingTime γ t,?_,hf'.comp ht,hv⟩
  filter_upwards [crossing_end hγ hk hd hQ hm] with r hr
  exact ⟨hr,point_representation hr.2.2.1 (hf _ hr.2.1)⟩

def frameFactor (V : ℝ → ℝ → ℂ) (θ : ℝ → ℝ) (γ : ℝ → ℂ) (t : ℂ) (r : ℝ) :=
  V r (θ r) / deriv γ (crossingTime γ t r)

theorem Passage.frame_limit (hp : Passage l γ t a θ)
    (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (hV : EndFrame l k Q t D α V B) :
    Tendsto (frameFactor V θ γ t) l (𝓝 (B * phase (α*a) / phase a)) := by
  refine ((hV.direction hp.angle).div hp.velocity (phase_ne _)).congr' ?_
  filter_upwards [hp.cross,hV.regular] with r hr hv
  let s := crossingTime γ t r
  have hs : 0 < s := hr.1.2.1
  have h := (hv.2.2 (θ r)).2
  rw [hr.2,←hγ.arclength hk hd hQ hm hs,mul_comm (γ s-t)] at h
  have he : ‖V r (θ r)‖ = ‖deriv γ s‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk.ne').mp
    rw [← norm_pow,← norm_pow,mul_right_cancel₀
      (sub_ne_zero.mpr (hγ.regular hk hd hm hs).1) h]
  have hn := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ.velocity_ne_zero hk hd hQ hm hs))
  change unitDirection (V r (θ r)) / unitDirection (deriv γ s) = _
  rw [unitDirection,unitDirection,he,div_div_div_cancel_right₀ hn]
  rfl

end HeunSpectralTrees.Energy
