module

public import HeunSpectralTrees.Selection.CountsInverse

/-!
# Rigidity of the velocity at the join with the outgoing half-line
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

def motionConstant (P : Marked k × ℂ → ℂ) (A : Marked k → ℝ → ℂ)
    (s : ℝ) (q : Marked k) : ℂ :=
  (Real.exp s:ℂ) * endMap (fun z ↦ P (q,z)) (A q s)⁻¹

def MotionReady (p : Marked k) (γ : ℝ → ℂ) (s : ℝ) (r : ℝ) : Prop :=
  γ s ≠ 0 ∧ (γ s)⁻¹ ∈ ball (0:ℂ) r ∧
  ContinuousAt (fun q : Marked k × ℂ ↦ Geometry.endFactor k (rootPolynomial q.1.1)
    q.1.2 q.2) (p,(γ s)⁻¹) ∧
  endDifferential k (rootPolynomial p.1) p.2 (γ s) * deriv γ s = 1

theorem motion_ready (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hr : 0 < r) :
    ∀ᶠ s in atTop, MotionReady p γ s r := by
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  have hi := hγ.inverse_limit hk hd hQ hm
  filter_upwards [hγ.end_nonzero hk hd hQ hm, hi.eventually (ball_mem_nhds _ hr),
    ((tendsto_const_nhds (x:=p)).prodMk_nhds hi).eventually
      (analytic_endFactor p).eventually_analyticAt, hγ.end_velocity hk hd hQ hm]
    with s hn hb hc hv
  exact ⟨hn,hb,hc.continuousAt,hv.2⟩

theorem motion_velocity (hk : 0 < k) (h : MotionReady p γ s r)
    (ha : MotionRegular p γ s A) :
    ∀ᶠ u : Marked k × ℝ in 𝓝 (p,s),
      endDifferential k (rootPolynomial u.1.1) u.1.2 (A u.1 u.2) *
        deriv (A u.1) u.2 = 1 := by
  have ht : Tendsto (fun u : Marked k × ℝ ↦ A u.1 u.2) (𝓝 (p,s)) (𝓝 (γ s)) := by
    have ht := ha.regular.self_of_nhds.1.tendsto
    change Tendsto _ _ (𝓝 (A p s)) at ht
    rw [ha.base_near.eq_of_nhds] at ht
    exact ht
  let V := fun u : Marked k × ℝ ↦ endDifferential k (rootPolynomial u.1.1)
    u.1.2 (A u.1 u.2) * deriv (A u.1) u.2
  have hv : Tendsto V (𝓝 (p,s)) (𝓝 1) := by
    have hw := ((h.2.2.1.tendsto.comp ((continuous_fst.tendsto (p,s)).prodMk_nhds
      (ht.inv₀ h.1))).div ht h.1).mul ha.velocity.tendsto
    dsimp only at hw
    rw [ha.base_near.deriv.eq_of_nhds] at hw
    rw [← h.2.2.2]
    exact hw
  filter_upwards [ht.eventually_ne h.1, ha.regular, hv.eventually_ne one_ne_zero,
    eventually_one_power (w:=1) hk hv] with u hn hu hv' he
  apply he
  have hx : V u ^ k ≠ 0 := pow_ne_zero _ hv'
  unfold V at hx ⊢
  rw [mul_pow,endDifferential_pow hk (natDegree_rootPolynomial _) _ hn,div_mul_eq_mul_div,
    hu.2.2] at hx ⊢
  exact div_self (fun hz ↦ hx (by rw [hz,div_zero]))

theorem motion_constant (hk : 0 < k) (h : MotionReady p γ s r)
    (ha : MotionRegular p γ s A) (he : MotionEnd p P G r ρ) :
    ∀ᶠ u : Marked k × ℝ in 𝓝 (p,s), motionConstant P A u.2 u.1 = motionConstant P A s u.1 := by
  have ht : Tendsto (fun u : Marked k × ℝ ↦ A u.1 u.2) (𝓝 (p,s)) (𝓝 (γ s)) := by
    have ht := ha.regular.self_of_nhds.1.tendsto
    change Tendsto _ _ (𝓝 (A p s)) at ht
    rw [ha.base_near.eq_of_nhds] at ht
    exact ht
  have hd : ∀ᶠ u : Marked k × ℝ in 𝓝 (p,s),
      HasDerivAt (fun t ↦ motionConstant P A t u.1) 0 u.2 := by
    filter_upwards [motion_velocity hk h ha,ht.eventually_ne h.1,ha.regular,
      (ht.inv₀ h.1).eventually (isOpen_ball.mem_nhds h.2.1),
      (continuous_fst.tendsto (p,s)).eventually he.2.2.2.2] with u hv hn hu hb hp
    exact endMap_along_ray hu.2.1 hv hn
      (endMap_deriv (monic_rootPolynomial _) (hp.2.2.1 _ hb).2.1)
  rw [nhds_prod_eq] at hd ⊢
  obtain ⟨V,hV,B,hB,hd'⟩ := eventually_prod_iff.mp hd
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hB
  refine eventually_prod_iff.mpr ⟨V,hV,ball s r,ball_mem_nhds _ hr,?_⟩
  intro q hq u hu
  obtain ⟨a,ha'⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (s:=ball s r)
    (convex_ball s r).isPreconnected (f:=fun t ↦ motionConstant P A t q) (𝕜:=ℝ)
    (fun _ ht ↦ (hd' hq (hr' ht)).differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (hd' hq (hr' ht)).deriv)
  exact (ha' _ hu).trans (ha' _ (mem_ball_self hr)).symm

end HeunSpectralTrees.Selection
