module

public import HeunSpectralTrees.Finite.HighSlitEnds
public import HeunSpectralTrees.Finite.BoxOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! # Analytic chart models for the apex and the cylindrical end -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Filter Set Topology
open scoped Real ComplexConjugate

noncomputable section

variable {V : Set ℂ} {G A : ℂ → ℂ} {k : ℕ}

def apexPower (k : ℕ) := (↑(1/P k):ℂ)

def Simple (G : ℂ → ℂ) := AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ deriv G 0 ≠ 0

structure Models (k : ℕ) (V : Set ℂ) (A : ℂ → ℂ) : Prop where
  apex : ∃ G, Simple G ∧ ∀ᶠ w in 𝓝[V] 0, A w = G (w ^ apexPower k)
  cylinder : ∃ G, Simple G ∧ ∀ᶠ w in endOf V atTop, A w = (G (exp (-w)))⁻¹

def quotient (A : ℂ → ℂ) (w : ℂ) := deriv A w/A w

def orderAt (A : ℂ → ℂ) (w : ℂ) := w * quotient A w

theorem Simple.slope (h : Simple G) :
    Tendsto (fun w => G w/w) (𝓝[≠] 0) (𝓝 (deriv G 0)) := by
  refine (hasDerivAt_iff_tendsto_slope.mp h.1.differentiableAt.hasDerivAt).congr' ?_
  exact Eventually.of_forall fun w => by rw [slope_def_field,h.2.1,sub_zero,sub_zero]

theorem Simple.order (h : Simple G) :
    Tendsto (orderAt G) (𝓝[≠] 0) (𝓝 1) := by
  have hd : Tendsto (deriv G) (𝓝[≠] 0) (𝓝 (deriv G 0)) :=
    h.1.deriv.continuousAt.continuousWithinAt
  have he := hd.div h.slope h.2.2
  rw [div_self h.2.2] at he
  exact he.congr' (Eventually.of_forall fun w => by
    change deriv G w / (G w/w) = orderAt G w
    rw [div_div_eq_mul_div,orderAt,quotient,mul_comm (deriv G w),mul_div_assoc])

theorem Simple.near (h : Simple G) : ∀ᶠ w in 𝓝[≠] 0, G w ≠ 0 := by
  filter_upwards [h.slope.eventually (eventually_ne_nhds h.2.2)] with w hw
  exact fun e => hw (by rw [e,zero_div])

theorem power_limit (hk : 0 < k) (hv : V ⊆ slitPlane) :
    Tendsto (fun w => w ^ apexPower k) (𝓝[V] 0) (𝓝[≠] 0) := by
  have hp : 0 < (apexPower k).re := by rw [apexPower,ofReal_re,P]; positivity
  have hn : apexPower k ≠ 0 := fun h => hp.ne' (by rw [h,zero_re])
  have hc := (continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl le_rfl) hp).tendsto
  rw [zero_cpow hn] at hc
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (cpow_ne_zero_iff_of_exponent_ne_zero hn).mpr (slitPlane_ne_zero (hv hw))

theorem exp_limit (V : Set ℂ) :
    Tendsto (fun w => exp (-w)) (endOf V atTop) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
    Eventually.of_forall fun w => exp_ne_zero _⟩
  simp only [norm_exp,neg_re]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (along_re V atTop))

end
end HeunSpectralTrees.Finite.High.Strip
