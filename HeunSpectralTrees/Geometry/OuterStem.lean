module

public import HeunSpectralTrees.Geometry.OuterTerminal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the outer holomorphic function before the approaching rays -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s : ℝ} {V R : AnnularPair → ℂ}

def outerLift (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (θ : ℝ) (V R : AnnularPair → ℂ)
    (b z : ℂ) := outerCoordinate k m P ξ θ V R (b,z-ξ)

theorem outerLift_regular {b z : ℂ} (hk : 0 < k) (hn : m+n=k+1) (hp : P.eval ξ ≠ 0)
    (h : Q = (X-C ξ)^m * P) (hd : phase θ ^ n = unitDirection (P.eval ξ))
    (ha : AnnularDomain k m (collisionUnit k P ξ) V R ρ r)
    (ho : OuterDomain θ ρ r (b,z-ξ)) :
    AnalyticAt ℂ (outerLift k m P ξ θ V R b) z ∧
      deriv (outerLift k m P ξ θ V R b) z =
        fiberRate (outerCoordinate k m P ξ θ V R) (b,z-ξ) ∧
      deriv (outerLift k m P ξ θ V R b) z ^ k = (z-(ξ+b))/Q.eval z := by
  obtain ⟨hu,hf⟩ := outerCoordinate_regular ha ho
  have hr := analytic_at_slice hu
  have h₁ : deriv (outerLift k m P ξ θ V R b) z =
      fiberRate (outerCoordinate k m P ξ θ V R) (b,z-ξ) := by
    have h₂ := (hr.differentiableAt.hasDerivAt.comp
      (h := fun z : ℂ => z-ξ) z ((hasDerivAt_id' z).sub_const ξ)).deriv
    rw [mul_one] at h₂
    exact h₂
  refine ⟨hr.comp (f := fun z : ℂ => z-ξ) (analyticAt_id.sub analyticAt_const),h₁,?_⟩
  rw [h₁,hf,outerRate_pow hk hn hp h hd _ ho.ne_zero,add_sub_cancel,sub_sub]

theorem moving_fixed_velocity (hδ : IsShortestRay k Q ξ δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) (hs : 0 < s)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hG : Tendsto G l (𝓝 δ)) :
    Tendsto (fun i => deriv (G i) s) l (𝓝 (deriv δ s)) := by
  obtain ⟨a,ha⟩ := exists_root_labels hd
  have he := rootPolynomial_of_monic hQ ha
  subst Q
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin hb).const_add ξ
  rw [add_zero] at ht
  exact moving_ray_velocity (p := (a,ξ)) (X := fun i => (a,ξ+u i))
    hδ hk hM hs (tendsto_const_nhds.prodMk_nhds ht) hG hg tendsto_const_nhds


structure OuterStem (k m : ℕ) (Q P : Polynomial ℂ) (ξ : ℂ) (δ : ℝ → ℂ)
    (θ ρ r : ℝ) (V R : AnnularPair → ℂ) (A : ℂ → ℂ) (s B : ℝ) : Prop where
  holomorphic : AnalyticAt ℂ A 0
  value : Complex.exp (A 0) = terminalCoefficient δ
  time : s ∈ Ioo 0 B
  window : ∀ x ∈ Ioc 0 B, OuterDomain θ ρ r (0,δ x-ξ)
  velocity : outerRate k m P ξ θ 0 (δ s-ξ) * deriv δ s = 1
  terminal : ∀ᶠ q in 𝓝 ((0:ℂ),δ), IsShortestRay k Q (ξ+q.1) q.2 →
    Complex.exp (A q.1 + outerCoordinate k m P ξ θ V R (q.1,q.2 s-ξ) - (s:ℂ)) =
      terminalCoefficient q.2

theorem IsShortestRay.outer_stem (hδ : IsShortestRay k Q ξ δ)
    (hk : 0 < k) (hm : m < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (ht : initialDirection ξ δ = phase θ) (hρ : 0 < ρ) (hr : 1 < r)
    (ha : AnnularDomain k m (collisionUnit k P ξ) V R ρ r) :
    ∃ A s B, OuterStem k m Q P ξ δ θ ρ r V R A s B := by
  have hu : Tendsto (fun s => δ s-ξ) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hδ.tendsto_start.sub_const ξ,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using
      sub_ne_zero.mpr (hδ.regular hk hd hM hs).1
  have hv := hδ.initial_direction hk hd hQ hM
  rw [ht] at hv
  obtain ⟨B,hB,hw⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (outerDomain_atZero hρ hr hu hv)
  obtain ⟨s,hs,hvel,A,hA,h₀,hend⟩ :=
    ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 B from Ioo_mem_nhdsGT hB).and
    ((hδ.outer_calibration hk hm hd hQ hM h hp ht).and
    (hδ.outer_exit hk hm hd hQ hM h hp ht hρ hr ha))).exists
  exact ⟨A,s,B,hA,h₀,hs,fun _ hx => hw hx,hvel,hend⟩

end HeunSpectralTrees.Geometry
