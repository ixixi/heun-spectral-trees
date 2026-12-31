module

public import HeunSpectralTrees.Selection.CountsEmbedded
public import HeunSpectralTrees.Selection.CountsOutgoing

/-!
# Extension of a bounded-time continued geodesic to infinity
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

variable {p : Marked k} {P G : Marked k × ℂ → ℂ} {A : Marked k → ℝ → ℂ}
    {s r ρ : ℝ}

theorem MotionEnd.base (he : MotionEnd p P G r ρ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hγ : RayAt p γ) :
    ∀ᶠ s in atTop,
      (Real.exp s:ℂ) * endMap (fun z ↦ P (p,z)) (γ s)⁻¹ = (terminalCoefficient γ)⁻¹ ∧
      outgoing G (fun _ ↦ (terminalCoefficient γ)⁻¹) p s = γ s := by
  have hp := he.2.2.2.2.self_of_nhds
  have hb := ball_mem_nhds (0:ℂ) he.1
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  have ht := (hγ.terminal_formula hk hd hQ hm hb hp.1
    (hp.2.2.1 0 (mem_ball_self he.1)).1
    (fun _ h ↦ endMap_deriv hQ (hp.2.2.1 _ h).2.1)).2.2
  filter_upwards [ht,(hγ.inverse_limit hk hd hQ hm).eventually hb] with s hs hq
  refine ⟨hs,?_⟩
  have hh := (hp.2.2.1 _ hq).2.2.1
  dsimp only at hh
  unfold outgoing
  rw [← hs,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    hh,inv_inv]

theorem motionConstant_cont (h : MotionReady p γ s r)
    (ha : MotionTo p γ s A) (hP : ContinuousAt P (p,(γ s)⁻¹)) :
    ContinuousAt (motionConstant P A s) p := by
  have hz : A p s ≠ 0 := (ha.base _ le_rfl).trans_ne h.1
  have hi := ha.end_analytic.continuousAt.inv₀ hz
  rw [← ha.base _ le_rfl] at hP
  have ht := hP.tendsto.comp (tendsto_id.prodMk_nhds hi.tendsto)
  exact continuousAt_const.mul (hi.mul (Complex.continuous_exp.continuousAt.tendsto.comp ht))

def extendMotion (P G : Marked k × ℂ → ℂ) (A : Marked k → ℝ → ℂ) (s : ℝ) :
    Marked k → ℝ → ℂ :=
  continued s A (outgoing G (motionConstant P A s))

theorem MotionEnd.complete (he : MotionEnd p P G r ρ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hγ : RayAt p γ) :
    ∀ᶠ s in atTop, ∀ A, MotionTo p γ s A →
      RayMotion (extendMotion P G A s) p γ (fun q ↦ (motionConstant P A s q)⁻¹) ∧
      WidthClosure.EmbeddedBranch p γ (extendMotion P G A s) ∧
      ∀ᶠ q in 𝓝 p, extendMotion P G A s q 0 = q.2 := by
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  have hn := (hγ.terminal_limit hk hd hQ hm).1
  obtain ⟨a,ha,hg⟩ := product_radius he.2.2.2.1.eventually_analyticAt
  have ht : Tendsto (fun t ↦ (terminalCoefficient γ)⁻¹ / (Real.exp t:ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.tendsto_exp_atTop.const_div_atTop _
  obtain ⟨R,hR⟩ := eventually_atTop.mp (he.base hk hm hγ)
  have hi := hγ.inverse_limit hk hd hQ hm
  filter_upwards [eventually_ge_atTop R,motion_ready hγ hk hm he.1,
    ht.eventually (ball_mem_nhds _ (lt_min ha he.2.1)),
    (tendsto_const_nhds.prodMk_nhds hi).eventually he.2.2.1.eventually_analyticAt]
    with s hs hr hb hp A hA
  let c := motionConstant P A s
  have hc : ContinuousAt c p := motionConstant_cont hr hA hp.continuousAt
  have hc' : c p = (terminalCoefficient γ)⁻¹ := by
    unfold c motionConstant
    rw [hA.base s le_rfl]
    exact (hR s hs).1
  have hn' := hc'.trans_ne (inv_ne_zero hn)
  rw [← hc'] at hb
  obtain ⟨hco,hci⟩ := he.outgoing_control hc hn' (min_le_right a ρ) hb
    (fun z hz ↦ (hg.self_of_nhds _ (ball_subset_ball (min_le_left _ _) hz)).continuousAt)
  refine continued_embedded hA (motion_join hk hr hA.last he) hco hci ?_ ?_ ?_ ?_
  · intro t ht
    simpa only [outgoing,c,hc'] using (hR t (hs.trans ht)).2
  · simpa only [hc',inv_inv] using he.outgoing_limit hc hn'
  · filter_upwards [he.near,hc.eventually_ne hn'] with q he' hq
    exact he'.outgoing_fixed hq
  · rw [← inv_inv (terminalCoefficient γ),← hc']
    exact (hc.inv₀ hn').tendsto

end HeunSpectralTrees.Selection
