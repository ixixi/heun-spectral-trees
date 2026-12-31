module

public import HeunSpectralTrees.Geometry.HeightScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Leading complex values and angular slopes on the common scale -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


def angularTerm (k m : ℕ) (a : ℝ) : ℂ :=
  phase (-(collisionExponent k m * a)) * (heightFactor k m:ℂ)

theorem scaled_additive {x y : ι → ℂ} {c d : ℂ} {σ : ι → ℝ}
    (hb : Tendsto u l (𝓝[≠] 0))
    (hσ : Tendsto (fun i => u i / (σ i:ℂ)) l (𝓝 0))
    (hx : Tendsto (fun i => (x i-y i)/u i) l (𝓝 c))
    (hy : Tendsto (fun i => y i/(σ i:ℂ)) l (𝓝 d)) :
    Tendsto (fun i => x i/(σ i:ℂ)) l (𝓝 d) := by
  have h := (hx.mul hσ).add hy
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [hb.eventually self_mem_nhdsWithin] with i hi
  rw [← mul_div_assoc,div_mul_cancel₀ _ (show u i ≠ 0 from hi),← add_div,sub_add_cancel]

theorem radialTerm_limit (k : ℕ)
    (hp : P.eval ξ ≠ 0) (hα : collisionExponent k m < 1)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (θ-a)))) :
    Tendsto (fun i => radialTerm k m P ξ θ a (u i) / (heightScale k m P ξ (u i):ℂ))
      l (𝓝 (angularTerm k m a)) := by
  have h := (continuous_phase.tendsto _).comp
    (((rayArg_limit hv).sub_const θ).const_mul (collisionExponent k m))
  rw [show θ-a-θ = -a by ring,mul_neg] at h
  rw [angularTerm,heightFactor,ite_eq_left hα]
  refine (h.mul_const _).congr' ?_
  filter_upwards [hb.eventually self_mem_nhdsWithin] with i hi
  have hσ := Complex.ofReal_ne_zero.mpr (collisionScale_pos k m hp hi).ne'
  rw [radialTerm,heightScale,ite_eq_left hα,mul_one,mul_assoc,mul_div_cancel_left₀ _ hσ]
  rfl

theorem logLeading_limit (hk : 0 < k) (hp : P.eval ξ ≠ 0) (hα : collisionExponent k m = 1)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (θ-a)))) :
    Tendsto (fun i => u i * logLeading k m P ξ θ (u i) / (heightScale k m P ξ (u i):ℂ))
      l (𝓝 (angularTerm k m a)) := by
  have ht := (hv.div_const (phase θ)).div_const (k:ℂ)
  rw [← phase_sub,show θ-a-θ = -a by ring] at ht
  rw [angularTerm,heightFactor,ite_eq_right (not_lt.mpr hα.ge),hα,one_mul,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one,one_div,← div_eq_mul_inv]
  apply ht.congr'
  filter_upwards [hb.eventually self_mem_nhdsWithin,(scale_log_top hb).eventually
    (eventually_gt_atTop (0:ℝ))] with i hi h
  have h₁ := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (show u i ≠ 0 from hi))
  have h₂ := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) (1/(k:ℝ))).ne'
  have h₃ := Complex.ofReal_ne_zero.mpr (show 0 < Real.log (1/‖u i‖) from h).ne'
  have h₄ : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h₅ := phase_ne θ
  rw [logLeading,heightScale,ite_eq_right (not_lt.mpr hα.ge),collisionScale,branchScale,
    hα,Real.rpow_one,one_mul,Complex.ofReal_mul,Complex.ofReal_div,unitDirection]
  field_simp

theorem RootExpansion.branch_limit
    (hx : RootExpansion k m P ξ V R ρ r D C) (hA : AnalyticAt ℂ A 0)
    (hk : 0 < k) (hm : m < k) (hm' : 0 < m) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (θ-a)))) :
    let f := rootBranch k m P ξ θ a A D C
    let σ := heightScale k m P ξ
    Tendsto (fun i => (f (u i)-A 0)/(σ (u i):ℂ)) l (𝓝 (angularTerm k m a)) ∧
    Tendsto (fun i => u i * deriv f (u i)/(σ (u i):ℂ)) l
      (𝓝 ((collisionExponent k m:ℂ)*angularTerm k m a)) := by
  have hσ := heightScale_dominates k hm' hp hb
  dsimp only
  rcases (root_exponent_le k hm').lt_or_eq with ha|ha
  · obtain ⟨hv₀,hv₁⟩ := hx.power_deviation hA hk hm hp ha hb hv
    have hu := radialTerm_limit k hp ha hb hv
    have hu' := hu.const_mul (collisionExponent k m:ℂ)
    simp only [← mul_div_assoc] at hu'
    exact ⟨scaled_additive hb hσ hv₀ hu,scaled_additive hb hσ hv₁ hu'⟩
  · obtain ⟨hv₀,hv₁⟩ := hx.log_deviation hA hk hp ha hb hv
    have hu := logLeading_limit hk hp ha hb hv
    constructor
    · refine scaled_additive hb hσ (c := deriv A 0 - branchScale k m P ξ θ *
        (D 0 - (↑(θ-a):ℂ)*Complex.I*C 0)) (y := fun i => u i*logLeading k m P ξ θ (u i)) ?_ hu
      apply hv₀.congr'
      filter_upwards [hb.eventually self_mem_nhdsWithin] with i hi
      rw [sub_div _ (u i * logLeading k m P ξ θ (u i)),mul_div_cancel_left₀ _ (show u i ≠ 0 from hi)]
    · rw [ha,Complex.ofReal_one,one_mul]
      have h := (hσ.mul hv₁).add hu
      rw [zero_mul,zero_add] at h
      apply h.congr'
      filter_upwards with i
      ring

end HeunSpectralTrees.Geometry
