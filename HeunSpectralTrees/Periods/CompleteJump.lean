module

public import HeunSpectralTrees.Periods.JointBranch
public import HeunSpectralTrees.Periods.JumpPeriod

/-! # The same jump cycle gives both period tests and the positive density -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Selection Polynomial MeasureTheory Filter Metric Set Complex
open scoped Topology

variable {k : ℕ} (A : Operator k)

theorem complete_jump (hk : 1 < k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (hc : IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable})
    {μ : ProbabilityMeasure ℂ} (hμ : Tendsto A.spectralMeasure atTop (𝓝 μ))
    {t : ℂ} (ht : ordinaryPoint k (A.Q k) t) :
    ∃ γ δ B C, PairAt k (A.Q k) t γ δ ∧ TwoBranches k (A.Q k) t γ δ B C ∧
      IntegralBranch k (A.Q k) t γ B ∧ IntegralBranch k (A.Q k) t δ C ∧
      (∃ n : ℤ, PairedPeriod k (A.Q k) t (liftedAction (B-C) n) (jumpEta k B C) ∧
        (liftedAction (B-C) n t).re = 0 ∧ jumpEta k B C t ≠ 0 ∧
        (∀ᶠ s in 𝓝 t, HasDerivAt (liftedAction (B-C) n)
          (-((k:ℂ)⁻¹ * jumpEta k B C s)) s ∧ pfOperator k (A.Q k) (jumpEta k B C) s = 0) ∧
        (k:ℝ)⁻¹ * ‖jumpEta k B C t‖ = ‖deriv B t-deriv C t‖ ∧
        ∀ (c : ℝ → ℂ) (T : ℂ), c 0 = t → HasDerivAt c T 0 →
          (∀ᶠ s in 𝓝 (0:ℝ), c s ∈ spectralTree k (A.Q k)) → (T*jumpEta k B C t).re = 0) ∧
      (∀ᶠ z in 𝓝 t, ((B z).re < (C z).re → cauchy μ z = -deriv B z) ∧
        ((C z).re < (B z).re → cauchy μ z = -deriv C z)) ∧
    ∃ (w : ℂ → ℂ) (r d : ℝ), 0 < r ∧ 0 < d ∧ w 0 = t ∧
      AnalyticOnNhd ℂ w (ball 0 r) ∧ LeftInvOn (actionChart B C t) w (ball 0 r) ∧
      (∀ u ∈ Ioo (-r) r, (B (edgeCurve w u)-C (edgeCurve w u)).re = 0 ∧
        (B (edgeCurve w u)-C (edgeCurve w u)).im = (B t-C t).im + u ∧
        (deriv B (edgeCurve w u) - deriv C (edgeCurve w u)) * deriv (edgeCurve w) u = I ∧
        ‖deriv B (edgeCurve w u) - deriv C (edgeCurve w u)‖ * ‖deriv (edgeCurve w) u‖ = 1 ∧
        let D := deriv B (edgeCurve w u) - deriv C (edgeCurve w u)
        let V := deriv (edgeCurve w) u
        let T := V / (‖V‖:ℂ)
        0 < ‖D‖ ∧ ‖T‖ = 1 ∧ D*T = I*(‖D‖:ℂ) ∧ (D*(I*T)).re < 0) ∧
      (ENNReal.ofReal (2*Real.pi) • (μ : Measure ℂ)).restrict (ball t d) =
        ((volume.restrict (Ioo (-r) r)).map (edgeCurve w)).restrict (ball t d) := by
  obtain ⟨γ,δ,B,C,h₁,h₂,hB,hC,_,hc',w,r,d,hr,hd,hw,ha,hl,hg,hμ'⟩ :=
    selected_jump A hk hn hc hμ ht
  have hm := Geometry.multiplicity_lt_order A.degree_top hn
  refine ⟨γ,δ,B,C,h₁,h₂,hB,hC,h₂.jump_period h₁ hB hC hk A.degree_top A.monic hm,
    hc',w,r,d,hr,hd,hw,ha,hl,?_,hμ'⟩
  intro u hu
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hg u hu
  refine ⟨h₃,h₄,h₅,h₆,?_⟩
  intro D V T
  have hn : ‖D‖*‖V‖ = 1 := h₆
  have hD : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg _) fun h =>
    zero_ne_one (α := ℝ) (by rw [← hn,← h,zero_mul])
  have hV : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg _) fun h =>
    zero_ne_one (α := ℝ) (by rw [← hn,← h,mul_zero])
  have hh : D*T = I*(‖D‖:ℂ) := by
    change D*(V/_) = _
    rw [← mul_div_assoc,show D*V=I from h₅,div_eq_iff (by exact_mod_cast hV.ne'),
      mul_assoc,← ofReal_mul,hn,ofReal_one,mul_one]
  refine ⟨hD,?_,hh,?_⟩
  · change ‖V/(‖V‖:ℂ)‖ = 1
    rw [norm_div,norm_real,Real.norm_of_nonneg hV.le,div_self hV.ne']
  rw [mul_left_comm,hh,← mul_assoc,I_mul_I,neg_one_mul,neg_re,ofReal_re]
  exact neg_neg_of_pos hD

end HeunSpectralTrees.Periods
