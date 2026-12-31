module

public import HeunSpectralTrees.Geometry.ResidueCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Computing the Laurent coefficient on a fixed circle -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


open Real MeasureTheory

def circularResidue (f : ℂ → ℂ) (x : ℝ) :=
  ∫ t in (0:ℝ)..1, let z := (x:ℂ)*phase (2*π*t); z * f z

def slitDensity (k : ℕ) (P : Polynomial ℂ) (ξ b z : ℂ) :=
  collisionUnit k P ξ z * binomialRoot k (b/z)

theorem RootExpansion.circular_residue
    (hx : RootExpansion k m P ξ V R ρ r D C) (hα : collisionExponent k m = 1)
    {x : ℝ} (hx₀ : 0 < x) (hxρ : x < ρ) :
    ∀ᶠ b in 𝓝[≠] (0:ℂ), circularResidue (slitDensity k P ξ b) x = b*C b := by
  have hr := zero_lt_one.trans hx.inner_gt
  filter_upwards [hx.strip_residue hα,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (div_pos hx₀ hr))]
      with b hb₀ hb hsmall
  change b ≠ 0 at hb
  have hsmall' : ‖b‖*r < x := (lt_div_iff₀ hr).mp (by simpa [mem_ball] using hsmall)
  let L := fun t : ℝ => (Real.log x:ℂ) + angularRate*t
  let z := fun t : ℝ => (x:ℂ)*phase (2*π*t)
  have hl (t) : Complex.exp (L t) = z t := by
    rw [show L t = (Real.log x:ℂ) + angularRate*t from rfl,Complex.exp_add,
      ← Complex.ofReal_exp,Real.exp_log hx₀]
    unfold z angularRate phase
    push_cast
    congr 2
    ring
  have hs (t) : L t ∈ logStrip r ρ b := by
    rw [logStrip_iff hx.inner_gt hx.outer_pos hb,hl]
    exact ⟨hsmall'.trans_eq (norm_polar hx₀ _).symm,(norm_polar hx₀ _).trans_lt hxρ⟩

  let F := annularValue 1 V R b
  let g := fun t => z t * slitDensity k P ξ b (z t)
  have hd (w) (hw : w ∈ logStrip r ρ b) :
      HasDerivAt F (Complex.exp w * slitDensity k P ξ b (Complex.exp w)) w := by
    have hh := annularValue_deriv (hx.strip_dilation hb hw)
    rw [hα,Complex.ofReal_one,one_mul,annularPoint,Complex.exp_neg] at hh
    simpa only [F,annularForm,slitDensity,div_eq_mul_inv] using! hh
  have he (t) : HasDerivAt (fun t => F (L t)) (angularRate * g t) t := by
    have hL : HasDerivAt L angularRate t := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] using!
        (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul angularRate).const_add
          (Real.log x:ℂ))
    have hh := (hd _ (hs t)).comp t hL
    rw [hl,mul_comm] at hh
    exact hh
  have ho : IsOpen (logStrip r ρ b) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hg : Continuous g := by
    have hL : Continuous L := continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    have hg' : g = deriv F ∘ L := funext fun t => by
      rw [Function.comp_apply,(hd _ (hs t)).deriv,hl]
    rw [hg']
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have ha : AnalyticAt ℂ F (L t) := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      filter_upwards [ho.mem_nhds (hs t)] with w hw using (hd w hw).differentiableAt
    exact ha.deriv.continuousAt.comp hL.continuousAt

  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => F (L t)) (f' := fun t => angularRate*g t)
    (a := (0:ℝ)) (b := 1) (fun t _ => he t)
    ((continuous_const.mul hg).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,
    show L 1 = L 0 + angularRate by simp [L],annularValue_shift] at hh
  exact mul_left_cancel₀ angularRate_ne (hh.trans (congrArg (angularRate * ·) (hb₀ _ (hs 0))))

end HeunSpectralTrees.Geometry
