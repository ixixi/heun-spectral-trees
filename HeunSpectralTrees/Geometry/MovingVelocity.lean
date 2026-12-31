module

public import HeunSpectralTrees.Geometry.RegularWindow
public import HeunSpectralTrees.Geometry.FlatPower
public import HeunSpectralTrees.Geometry.JointSlope
import Mathlib.Tactic.Linarith

/-! # Tangents along converging minimizing rays -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {s x y r : ℝ}
    {ι : Type*} {l : Filter ι} {X : ι → Marked k} {G : ι → ℝ → ℂ} {S : ι → ℝ}

theorem flat_secant {U : ℂ → ℂ} (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hu : ∀ a ∈ ball s r, 0 < a ∧ AnalyticAt ℂ U (γ a) ∧
      deriv U (γ a)^k = (γ a-p.2)/(rootPolynomial p.1).eval (γ a))
    (hx : x ∈ ball s r) (hy : y ∈ ball s r) (hne : x ≠ y) :
    deriv γ x = ((U (γ x) - U (γ y)) / ((x-y:ℝ):ℂ)) / deriv U (γ x) := by
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  obtain ⟨hp,ha,he⟩ := hu x hx
  have hn : deriv U (γ x) ≠ 0 := by
    obtain ⟨ht,hq⟩ := hγ.regular hk hd hm hp
    exact fun h => (div_ne_zero (sub_ne_zero.mpr ht) hq)
      (he.symm.trans (by rw [h,zero_pow hk.ne']))
  let V := fun a : ℝ => (U (γ a) - U (γ y)) / ((a-y:ℝ):ℂ)
  have hc : ContinuousAt V x :=
    ((ha.continuousAt.comp hγ.2.1.continuousAt).sub_const _).div
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.sub_const y))
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  have ht : (fun a : ℝ => U (γ a)) =ᶠ[𝓝 x]
      (fun a : ℝ => V x * ((a-y:ℝ):ℂ) + U (γ y)) := by
    filter_upwards [eventually_one_power hk (w := 1) hc.tendsto,
      isOpen_ball.mem_nhds hx,continuousAt_id.eventually_ne hne] with a hv ha' hn'
    have hax : ((a-y:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hn')
    have h : V a ^ k = 1 := by
      unfold V
      rw [div_pow,hγ.flat_power hk hd hQ hm hu hy ha',
        div_self (pow_ne_zero _ hax)]
    rw [← hv h]
    unfold V
    rw [div_mul_cancel₀ _ hax,sub_add_cancel]
  have hd₁ : HasDerivAt (fun a => U (γ a)) (deriv U (γ x) * deriv γ x) x :=
    ha.differentiableAt.hasDerivAt.comp x (hγ.differentiableAt hk hd hm hp).hasDerivAt
  have hd₂ : HasDerivAt (fun a : ℝ => V x * ((a-y:ℝ):ℂ) + U (γ y)) (V x) x := by
    have hd : HasDerivAt (fun a : ℝ => ((a-y:ℝ):ℂ)) 1 x := by
      simpa only [Complex.ofReal_one] using ((hasDerivAt_id' x).sub_const y).ofReal_comp
    simpa only [mul_one] using (hd.const_mul (V x)).add_const (U (γ y))
  rw [eq_div_iff hn,mul_comm]
  exact hd₁.unique (hd₂.congr_of_eventuallyEq ht)

theorem moving_ray_velocity (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s)
    (hX : Tendsto X l (𝓝 p)) (hg : Tendsto G l (𝓝 γ))
    (hr : ∀ᶠ i in l, RayAt (X i) (G i)) (hS : Tendsto S l (𝓝 s)) :
    Tendsto (fun i => deriv (G i) (S i)) l (𝓝 (deriv γ s)) := by
  obtain ⟨U,W,r,ρ,hr',_,hu,_⟩ := regular_window hγ hk hm hs
  let y := s + r/2
  have hx : s ∈ ball s r := mem_ball_self hr'
  have hy : y ∈ ball s r := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    unfold y; constructor <;> linarith
  have hn : s < y := by unfold y; linarith
  have hv := hu.self_of_nhds hγ
  have h₁ := (hv s hx).2.1
  have h₂ := (hv y hy).2.1
  have ht := hX.prodMk_nhds (moving_ray_eval hk hm ((continuous_fst.tendsto p).comp hX) ((continuous_snd.tendsto p).comp hX) hg hr hS)
  have h₃ := h₁.continuousAt.tendsto.comp ht
  have h₄ := h₂.continuousAt.tendsto.comp (hX.prodMk_nhds (tendsto_pi_nhds.mp hg y))
  have hd := (vertical_analytic h₁).continuousAt.tendsto.comp ht
  have hd' : deriv (fun z => U (p,z)) (γ s) ≠ 0 := by
    have he := (hv s hx).2.2.2.2.2
    obtain ⟨ht',hq⟩ := hγ.regular hk (natDegree_rootPolynomial _) hm hs
    exact fun h => (div_ne_zero (sub_ne_zero.mpr ht') hq)
      (he.symm.trans (by rw [h,zero_pow hk.ne']))
  have hc := ((h₃.sub h₄).div
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hS.sub_const y))
    (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hn.ne))).div hd hd'
  rw [flat_secant (U := fun z => U (p,z)) hγ hk hm
    (fun a ha => ⟨(hv a ha).1,analytic_at_slice (hv a ha).2.1,
      (hv a ha).2.2.2.2.2⟩) hx hy hn.ne]
  refine hc.congr' ?_
  filter_upwards [hr,((continuous_fst.tendsto p).comp hX).eventually (eventually_multiplicity_lt hm),
    (hX.prodMk_nhds hg).eventually hu,hS.eventually (isOpen_ball.mem_nhds hx),
    hS.eventually (gt_mem_nhds hn)] with i hi hm' hv' hx' hn'
  have h := hv' hi
  exact (flat_secant (U := fun z => U (X i,z)) hi hk hm'
    (fun a ha => ⟨(h a ha).1,analytic_at_slice (h a ha).2.1,
      (h a ha).2.2.2.2.2⟩) hx' hy (ne_of_lt hn')).symm

end HeunSpectralTrees.Geometry
