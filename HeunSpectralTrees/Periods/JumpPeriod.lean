module

public import HeunSpectralTrees.Periods.ClosedAction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Real-part and tangent conditions for the same period cycle -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {A B : ℂ → ℂ} {γ δ : ℝ → ℂ}

def jumpEta (k : ℕ) (A B : ℂ → ℂ) (s : ℂ) := (k:ℂ)*(deriv B s-deriv A s)

theorem TwoBranches.tangent (h : TwoBranches k Q t γ δ A B)
    (ht : Q.eval t ≠ 0) (c : ℝ → ℂ) (T : ℂ) (hc : c 0 = t) (hd : HasDerivAt c T 0)
    (hg : ∀ᶠ s in 𝓝 (0:ℝ), c s ∈ spectralTree k Q) :
    (T * jumpEta k A B t).re = 0 := by
  have hv := hd.continuousAt.tendsto
  rw [hc] at hv
  have he : ∀ᶠ s in 𝓝 (0:ℝ), (B (c s) - A (c s)).re = 0 := by
    filter_upwards [hg,hv.eventually h.tie,hv.eventually (tree_near_regular (k := k) ht)]
      with s hs h₁ h₂
    rw [sub_re,sub_eq_zero]
    exact (h₁.mp (h₂.mp hs)).symm
  have hp : HasDerivAt (fun s => B (c s) - A (c s))
      ((deriv B t-deriv A t)*T) 0 :=
    (h.right.differentiableAt.hasDerivAt.fun_sub
      h.left.differentiableAt.hasDerivAt).comp_of_eq 0 hd hc.symm
  have hr : HasDerivAt (fun s => (B (c s) - A (c s)).re)
      ((deriv B t-deriv A t)*T).re 0 := reCLM.hasFDerivAt.comp_hasDerivAt 0 hp
  have hi := hr.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)
  rw [jumpEta,mul_comm T,mul_assoc,mul_re,hi]
  simp

theorem TwoBranches.jump_period (h : TwoBranches k Q t γ δ A B)
    (hg : PairAt k Q t γ δ) (ha : IntegralBranch k Q t γ A)
    (hb : IntegralBranch k Q t δ B)
    (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∃ n : ℤ, PairedPeriod k Q t (liftedAction (A-B) n) (jumpEta k A B) ∧
      (liftedAction (A-B) n t).re = 0 ∧ jumpEta k A B t ≠ 0 ∧
      (∀ᶠ s in 𝓝 t, HasDerivAt (liftedAction (A-B) n)
        (-((k:ℂ)⁻¹ * jumpEta k A B s)) s ∧ pfOperator k Q (jumpEta k A B) s = 0) ∧
      (k:ℝ)⁻¹ * ‖jumpEta k A B t‖ = ‖deriv A t-deriv B t‖ ∧
      ∀ (c : ℝ → ℂ) (T : ℂ), c 0 = t → HasDerivAt c T 0 →
        (∀ᶠ s in 𝓝 (0:ℝ), c s ∈ spectralTree k Q) → (T*jumpEta k A B t).re = 0 := by
  obtain ⟨n,hn⟩ := ha.paired hb hg.first hg.second hk hd hQ hm
  have hc : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (show k ≠ 0 by omega)
  have hr : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (show k ≠ 0 by omega)
  refine ⟨n,hn,?_,?_,?_,?_,h.tangent hg.regular⟩
  · simp [liftedAction,h.equal,mul_re]
  · exact mul_ne_zero hc (sub_ne_zero.mpr h.different.symm)
  · filter_upwards [h.left.eventually_analyticAt,h.right.eventually_analyticAt,
      hn.integral.pf hk hd.le] with s hs hs' hp
    refine ⟨?_,hp⟩
    exact (((hs.differentiableAt.hasDerivAt.sub hs'.differentiableAt.hasDerivAt).add_const
      (n * (2*Real.pi*I))).congr_deriv (by rw [jumpEta,inv_mul_cancel_left₀ hc,neg_sub]))
  rw [jumpEta,norm_mul,Complex.norm_natCast,inv_mul_cancel_left₀ hr,norm_sub_rev]

end HeunSpectralTrees.Periods
