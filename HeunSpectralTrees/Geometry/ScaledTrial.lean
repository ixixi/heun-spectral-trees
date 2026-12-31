module

public import HeunSpectralTrees.Geometry.WinningLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform trial inequalities and comparison angles -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


open Real

theorem IsShortestRay.scaled_trial (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-Polynomial.C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℂ in 𝓝[≠] 0, ∀ θ ∈ Icc (-π) π,
      initialDirection ξ γ = unitDirection b * phase θ →
      heightFactor k m * cos (collisionExponent k m*θ) - ε ≤ scaledHeight k m Q P ξ b := by
  have hb : Tendsto id (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := tendsto_id
  rcases (root_exponent_le k hm').lt_or_eq with ha|ha
  · filter_upwards [hγ.root_trial_power hk hm hd hQ hM h hp ha he,
      heightScale_pos k m hp hb] with b hi hs θ hθ he'
    change 0 < heightScale k m P ξ b at hs
    rw [scaledHeight,le_div_iff₀ hs,heightFactor,ite_eq_left ha,heightScale,ite_eq_left ha,mul_one]
    linarith [hi θ hθ he']
  have hm₁ := (root_exponent_one_iff hk).mp ha
  subst m
  obtain ⟨B,_,hB⟩ := hγ.root_trial_log hk hm hd hQ hM h hp
  have h₀ := (heightScale_dominates k hm' hp hb).norm.const_mul B
  rw [norm_zero,mul_zero] at h₀

  filter_upwards [hB,heightScale_pos k 1 hp hb,h₀.eventually (gt_mem_nhds he)]
    with b hi hs hε θ _ he'
  change 0 < heightScale k 1 P ξ b at hs
  simp only [id_eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,← mul_div_assoc,
    div_lt_iff₀ hs] at hε
  rw [scaledHeight,le_div_iff₀ hs,heightFactor,ite_eq_right (not_lt.mpr ha.ge),
    ha,one_mul,heightScale,ite_eq_right (not_lt.mpr ha.ge)]
  rw [heightScale,ite_eq_right (not_lt.mpr ha.ge)] at hε
  have h₁ := hi θ he'
  simp only [div_eq_mul_inv] at h₁ hε ⊢
  linarith

theorem relative_phase_limit
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 v))
    (hnv : ‖v‖ = 1) (ha : a ∈ Ioo (-π) π) :
    Tendsto (fun i => (v * phase a / unitDirection (u i)).arg) l (𝓝 a) ∧
      ∀ᶠ i in l, v * phase a =
        unitDirection (u i) * phase ((v * phase a / unitDirection (u i)).arg) := by
  have hn := norm_ne_zero_iff.mp (hnv.trans_ne one_ne_zero)
  have hl := (tendsto_const_nhds (x := v * phase a)).div hv hn
  rw [mul_div_cancel_left₀ _ hn] at hl
  have hi : (phase a).arg = a := by
    have ha' := congrArg Complex.im (Complex.log_exp
      (show -π < ((a:ℂ)*Complex.I).im by simpa using ha.1)
      (show ((a:ℂ)*Complex.I).im ≤ π by simpa using ha.2.le))
    simpa only [phase,Complex.log_im,Complex.mul_I_im,Complex.ofReal_re] using! ha'

  have hs : phase a ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨hi.trans_ne ha.2.ne,phase_ne _⟩
  constructor
  · have ht := (Complex.continuousAt_arg hs).tendsto.comp hl
    rwa [hi] at ht
  · filter_upwards [hb.eventually self_mem_nhdsWithin] with i he
    have hu : unitDirection (u i) ≠ 0 := by rw [← phase_arg he]; exact phase_ne _
    have hnorm : ‖v * phase a / unitDirection (u i)‖ = 1 := by
      rw [norm_div,norm_mul,hnv,phase_one,← phase_arg he,phase_one]
      simp
    rw [phase_arg (div_ne_zero (mul_ne_zero hn (phase_ne _)) hu)]
    change _ = unitDirection (u i) *
      ((v * phase a / unitDirection (u i)) / (‖v * phase a / unitDirection (u i)‖:ℂ))
    rw [hnorm,Complex.ofReal_one,div_one,mul_div_cancel₀ _ hu]

end HeunSpectralTrees.Geometry
