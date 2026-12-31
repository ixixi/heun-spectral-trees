module

public import HeunSpectralTrees.Geometry.ScaledBranch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading height of a winning signed lift -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


open Real

def scaledHeight (k m : ℕ) (Q P : Polynomial ℂ) (ξ b : ℂ) : ℝ :=
  (metricHeight k Q (ξ+b)-metricHeight k Q ξ)/heightScale k m P ξ b

theorem terminal_real {t x : ℂ} (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) (he : Complex.exp x = terminalCoefficient γ) :
    x.re = metricHeight k Q t := by
  exact Real.exp_injective (by rw [← Complex.norm_exp,he,hγ.terminal_norm hk hd hQ hM])

theorem SignedLimit.height [l.NeBot] (hl : SignedLimit k m P ξ l u G δ γ a v)
    (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-Polynomial.C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i)) (hm' : 0 < m)
    (hδ : IsShortestRay k Q ξ δ) (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 v)) :
    Tendsto (fun i => scaledHeight k m Q P ξ (u i)) l
      (𝓝 (heightFactor k m * cos (collisionExponent k m * a))) := by
  obtain ⟨V,R,ρ,r,D,C,hx⟩ := root_expansion hk hm hm' hp
  have hnv : ‖v‖ = 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq hv.norm tendsto_const_nhds
    filter_upwards [hb.eventually self_mem_nhdsWithin] with i hi
    rw [← phase_arg hi,phase_one]
  let θ := v.arg+a
  have hθ : phase (θ-a) = v := by
    rw [show θ-a = v.arg by unfold θ; ring,phase_arg (norm_eq_zero.not.mp (hnv.trans_ne one_ne_zero)),
      unitDirection,hnv,Complex.ofReal_one,div_one]
  have ht : initialDirection ξ δ = phase θ := by
    rw [hl.2.2.2.1,← hθ,← phase_add,sub_add_cancel]

  obtain ⟨A,s,B,hA⟩ := hδ.outer_stem hk hm hd hQ hM h hp ht hx.outer_pos hx.inner_gt hx.domain
  have h₀ := terminal_real hδ hk hd hQ hM hA.value
  have h₁ := hx.realized hA hk hm hd hQ hM h hp hb hg hm' hδ ht hv hl
  have h₂ := (hx.branch_limit (θ := θ) (a := a) hA.holomorphic hk hm hm' hp hb (by rwa [hθ])).1
  have h₃ := (Complex.continuous_re.tendsto _).comp h₂
  have he : (angularTerm k m a).re = heightFactor k m * cos (collisionExponent k m * a) := by
    rw [angularTerm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,phase,Complex.exp_ofReal_mul_I_re,Real.cos_neg,mul_comm]
  rw [he] at h₃
  apply h₃.congr'
  filter_upwards [hg,h₁] with i hi he'
  rw [Function.comp_apply,Complex.div_ofReal_re,Complex.sub_re,
    terminal_real hi hk hd hQ hM he',h₀]
  rfl

end HeunSpectralTrees.Geometry
