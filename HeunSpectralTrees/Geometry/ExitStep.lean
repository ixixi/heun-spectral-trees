module

public import HeunSpectralTrees.Geometry.ExitEnd
public import HeunSpectralTrees.Geometry.FlatAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Transporting a terminal logarithm backwards in time -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {s x y r : ℝ} {U : Marked k × ℂ → ℂ}


theorem fiberRate_affine {A : Marked k → ℂ} {c : ℂ} {q : Marked k × ℂ}
    (h : AnalyticAt ℂ U q) :
    fiberRate (fun u : Marked k × ℂ => A u.1 + c * U u) q = c * fiberRate U q :=
  (((analytic_at_slice h).differentiableAt.hasDerivAt.const_mul c).const_add (A q.1)).deriv

set_option maxHeartbeats 500000 in
theorem exit_step (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s) :
    ∃ r > (0:ℝ), ∀ x ∈ ball s r, ∀ y ∈ ball s r,
      (∃ U, ExitGerm p γ x U) → (∃ U, ExitGerm p γ y U) := by
  obtain ⟨U,G,r,ρ,hr,_,hU,_⟩ := regular_window hγ hk hm hs
  refine ⟨r,hr,?_⟩
  rintro x hx y hy ⟨F,hf,hv,he⟩
  have hX := hU.self_of_nhds hγ x hx
  have hY := hU.self_of_nhds hγ y hy
  have hrate : ∀ᶠ q in 𝓝 (p,γ x), fiberRate F q^k = fiberRate U q^k := by
    filter_upwards [hf,hX.2.2.2.2.1] with q hq hu using hq.2.trans hu.2.2.symm
  have hne : fiberRate U (p,γ x) ≠ 0 := by
    have hn := left_ne_zero_of_mul_eq_one hv
    exact fun h => (pow_ne_zero k hn)
      (hrate.self_of_nhds.trans (by rw [h,zero_pow hk.ne']))
  let c := fiberRate F (p,γ x) / fiberRate U (p,γ x)
  have hc : c^k = 1 := by
    unfold c
    rw [div_pow,hrate.self_of_nhds,div_self (pow_ne_zero _ hne)]
  have hfc : fiberRate F (p,γ x) = c * fiberRate U (p,γ x) :=
    (div_mul_cancel₀ _ hne).symm
  obtain ⟨A,hA,ha⟩ := analytic_rebase hk hf.self_of_nhds.1 hX.2.1 hrate hne hfc
  let H := fun q : Marked k × ℂ => A q.1 + c * U q
  have hH : AnalyticAt ℂ H (p,γ y) :=
    (hA.comp ((ContinuousLinearMap.fst ℂ (Marked k) ℂ).analyticAt _)).add
      (analyticAt_const.mul hY.2.1)
  have hu : ∀ a ∈ ball s r, 0 < a ∧ AnalyticAt ℂ (fun z => U (p,z)) (γ a) ∧
      fiberRate U (p,γ a)^k = (γ a-p.2)/(rootPolynomial p.1).eval (γ a) := by
    intro a h
    obtain ⟨h₁,h₂,_,_,_,h₃⟩ := hU.self_of_nhds hγ a h
    exact ⟨h₁,analytic_at_slice h₂,h₃⟩
  obtain ⟨hvel,hstep⟩ := hγ.flat_affine (U := fun z => U (p,z)) hk
    (natDegree_rootPolynomial _) (monic_rootPolynomial _) hm isOpen_ball
    (convex_ball s r).isPreconnected hu hx hy
  change fiberRate U (p,γ y) * deriv γ y = fiberRate U (p,γ x) * deriv γ x at hvel
  change U (p,γ y)-U (p,γ x) = ((y-x:ℝ):ℂ)*(fiberRate U (p,γ x) * deriv γ x) at hstep
  have hw : c * (U (p,γ y)-U (p,γ x)) = (y:ℂ) - x := by
    rw [hstep,Complex.ofReal_sub,mul_left_comm,← mul_assoc c,← hfc,hv,mul_one]
  refine ⟨H,?_,?_,?_⟩
  · filter_upwards [hH.eventually_analyticAt,hY.2.2.2.2.1] with q hq hu'
    refine ⟨hq,?_⟩
    unfold H
    rw [fiberRate_affine hu'.2.1,mul_pow,hc,one_mul]
    exact hu'.2.2
  · unfold H
    rw [fiberRate_affine hY.2.1,mul_assoc,hvel,← mul_assoc,← hfc,hv]
  · let B := fun t (q : Marked k × (ℝ → ℂ)) => U (q.1,q.2 t)
    have hB (t : ℝ) (ht : t ∈ ball s r) : ContinuousAt (B t) (p,γ) :=
      (hU.self_of_nhds hγ t ht).2.1.continuousAt.comp'
        (f := fun q : Marked k × (ℝ → ℂ) => (q.1,q.2 t))
        (continuous_fst.prodMk ((continuous_apply t).comp continuous_snd)).continuousAt
    have hw' := eventually_one_power hk (w := ((y-x:ℝ):ℂ)^k) ((hB y hy).sub (hB x hx)).tendsto
    have hm' := (continuous_fst.tendsto p).eventually (eventually_multiplicity_lt hm)
    have ht := continuous_fst.tendsto (p,γ)
    have ht' := ((continuous_apply x).comp continuous_snd).tendsto (p,γ)
    filter_upwards [hU,hw',ht.eventually hm',he,(ht.prodMk_nhds ht').eventually ha]
      with q hq hw'' hm'' hq' hq'' hδ
    have hstep' : U (q.1,q.2 y)-U (q.1,q.2 x) = U (p,γ y)-U (p,γ x) := by
      apply hw''
      refine hδ.flat_power (U := fun z => U (q.1,z)) hk (natDegree_rootPolynomial q.1.1)
        (monic_rootPolynomial q.1.1) hm'' ?_ hx hy
      intro t ht
      obtain ⟨h₁,h₂,_,_,_,h₃⟩ := hq hδ t ht
      exact ⟨h₁,analytic_at_slice h₂,h₃⟩
    simp only [Function.comp_apply] at hq''
    rw [← hq' hδ,hq'']
    congr 1
    unfold H
    rw [← hstep'] at hw
    linear_combination hw

theorem exit_germ (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s) :
    ∃ U, ExitGerm p γ s U := by
  let S := {x : ℝ | 0 < x ∧ ∃ U, ExitGerm p γ x U}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨r,hr,h⟩ := exit_step hγ hk hm ht.1
    filter_upwards [ball_mem_nhds t hr,lt_mem_nhds ht.1] with x hx hx'
    exact ⟨hx',h _ (mem_ball_self hr) x hx ht.2⟩
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop 0).and (exit_end hγ hk hm)).exists
  have hc : closure S ∩ Ioi 0 ⊆ S := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨r,hr,h⟩ := exit_step hγ hk hm hx'
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx _ isOpen_ball (mem_ball_self hr)
    exact ⟨hx',h _ hy _ (mem_ball_self hr) hy'.2⟩
  exact (isPreconnected_Ioi.subset_of_closure_inter_subset ho
    ⟨t,ht,ht,ht'⟩ hc (show s ∈ Ioi 0 from hs)).2

end HeunSpectralTrees.Geometry
