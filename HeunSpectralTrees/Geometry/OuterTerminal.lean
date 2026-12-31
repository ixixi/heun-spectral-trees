module

public import HeunSpectralTrees.Geometry.OuterCalibration
public import HeunSpectralTrees.Geometry.OuterVanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Holomorphic continuation through the outer end of the annulus -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ z b : ℂ} {γ : ℝ → ℂ}
    {θ α ρ r s : ℝ} {V R : AnnularPair → ℂ} {ι : Type*} {l : Filter ι} {u : ι → ℂ}


theorem outerDomain_atZero (hρ : 0 < ρ) (hr : 1 < r)
    (hu : Tendsto u l (𝓝[≠] 0))
    (hd : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase θ))) :
    ∀ᶠ i in l, OuterDomain θ ρ r (0,u i) := by
  filter_upwards [rayLog_limit (hu.eventually self_mem_nhdsWithin) hd,
    (tendsto_nhds_of_tendsto_nhdsWithin hu).eventually (ball_mem_nhds _ hρ)]
    with i hi h
  rw [dist_zero_right] at h
  refine ⟨hi.2,h,?_⟩
  simp only [zero_div,norm_zero]
  exact inv_pos.mpr (zero_lt_one.trans hr)

theorem IsShortestRay.outer_time (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hm : m < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0) (ht : initialDirection ξ γ = phase θ)
    (hρ : 0 < ρ) (hr : 1 < r) (ha : AnnularDomain k m (collisionUnit k P ξ) V R ρ r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), outerCoordinate k m P ξ θ V R (0,γ s-ξ) = (s:ℂ) := by
  let U := outerCoordinate k m P ξ θ V R
  have hu : Tendsto (fun s => γ s-ξ) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hγ.tendsto_start.sub_const ξ,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using
      sub_ne_zero.mpr (hγ.regular hk hd hM hs).1
  have hv := hγ.initial_direction hk hd hQ hM
  rw [ht] at hv
  have h₀ := ha 0 0 (by rwa [norm_zero]) (by rw [norm_zero]; exact inv_pos.mpr (zero_lt_one.trans hr))
  have hl := outerCoordinate_zero (P := P) (ξ := ξ) hk hm h₀.1 h₀.2.1 hu hv
  let f := fun s : ℝ => U (0,γ s-ξ) - (s:ℂ)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero,sub_zero] using!
      hl.sub ((Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds)

  have hf' : ∀ᶠ s in 𝓝[>] (0:ℝ), HasDerivAt f 0 s := by
    filter_upwards [outerDomain_atZero hρ hr hu hv,hγ.outer_calibration hk hm hd hQ hM h hp ht,
      self_mem_nhdsWithin] with s hs he hs'
    obtain ⟨ha',hder⟩ := outerCoordinate_regular ha hs
    have h₁ : HasDerivAt (fun z => U (0,z)) (outerRate k m P ξ θ 0 (γ s-ξ)) (γ s-ξ) := by
      rw [← hder]
      exact (analytic_at_slice ha').differentiableAt.hasDerivAt
    have h₂ := (h₁.comp s ((hγ.differentiableAt hk hd hM hs').hasDerivAt.sub_const ξ)).sub
      (Complex.ofRealCLM.hasDerivAt (x := s))
    rw [he] at h₂
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,sub_self] using! h₂
  obtain ⟨ε,hε,hf''⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf'
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  apply sub_eq_zero.mp
  change f s = 0
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hf
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ f (Ioo 0 ε) from fun t ht =>
      (hf'' ht : HasDerivAt f 0 t).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf'' ht : HasDerivAt f 0 t).deriv) hs ht

theorem IsShortestRay.outer_exit (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hm : m < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0) (ht : initialDirection ξ γ = phase θ)
    (hρ : 0 < ρ) (hr : 1 < r) (ha : AnnularDomain k m (collisionUnit k P ξ) V R ρ r) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      Complex.exp (A 0) = terminalCoefficient γ ∧
      ∀ᶠ q in 𝓝 ((0:ℂ),γ), IsShortestRay k Q (ξ+q.1) q.2 →
        Complex.exp (A q.1 + outerCoordinate k m P ξ θ V R (q.1,q.2 s-ξ) - (s:ℂ)) =
          terminalCoefficient q.2 := by
  let U := outerCoordinate k m P ξ θ V R
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show m ≤ k+1 by omega)
  have hpow := (hγ.departure_pow hk hm hd hQ hM h hp hn.symm).1
  have hv := hγ.initial_direction hk hd hQ hM
  rw [ht] at hpow hv
  have hu : Tendsto (fun s => γ s-ξ) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hγ.tendsto_start.sub_const ξ,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using
      sub_ne_zero.mpr (hγ.regular hk hd hM hs).1

  filter_upwards [outerDomain_atZero hρ hr hu hv,hγ.outer_calibration hk hm hd hQ hM h hp ht,
    hγ.outer_time hk hm hd hQ hM h hp ht hρ hr ha,self_mem_nhdsWithin] with s hs he hv' hs'
  obtain ⟨F,hf,hvel,hend⟩ := hγ.relative_exit hk hd hQ hM hs'
  have hval : fiberRate U (0,γ s-ξ) * deriv γ s = 1 := by
    unfold U
    rw [(outerCoordinate_regular ha hs).2,he]
  have hne := left_ne_zero_of_mul_eq_one hval
  have he' : fiberRate F (0,γ s-ξ) = (1:ℂ) * fiberRate U (0,γ s-ξ) := by
    rw [one_mul]
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hval) (hvel.trans hval.symm)
  have heq : ∀ᶠ q in 𝓝 ((0:ℂ),γ s-ξ), fiberRate F q^k = fiberRate U q^k := by
    filter_upwards [hf,hs.open_nhds] with q hq ho
    unfold U
    rw [(outerCoordinate_regular ha ho).2,outerRate_pow hk hn.symm hp h hpow _ ho.ne_zero]
    exact hq.2
  obtain ⟨A,hA,hbase⟩ := analytic_rebase hk hf.self_of_nhds.1
    (outerCoordinate_regular ha hs).1 heq hne he'
  have hh : ∀ᶠ q in 𝓝 ((0:ℂ),γ), IsShortestRay k Q (ξ+q.1) q.2 →
      Complex.exp (A q.1 + outerCoordinate k m P ξ θ V R (q.1,q.2 s-ξ) - (s:ℂ)) =
        terminalCoefficient q.2 := by
    have ht' : Continuous (fun q : ℂ × (ℝ → ℂ) => (q.1,q.2 s-ξ)) :=
      continuous_fst.prodMk (((continuous_apply s).comp continuous_snd).sub continuous_const)
    filter_upwards [(ht'.tendsto (0,γ)).eventually hbase,hend] with q hq hq' hδ
    rw [← hq' hδ,hq,one_mul]
  refine ⟨A,hA,?_,hh⟩
  have h₀ := hh.self_of_nhds (by simpa using hγ)
  simpa only [hv',add_sub_cancel_right] using h₀

end HeunSpectralTrees.Geometry
