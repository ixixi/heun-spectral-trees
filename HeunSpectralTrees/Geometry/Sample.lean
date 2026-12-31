module

public import HeunSpectralTrees.Geometry.SampleHistory
public import HeunSpectralTrees.Geometry.ConePower
public import HeunSpectralTrees.Geometry.UniformPower
public import HeunSpectralTrees.Geometry.MovingEval
import Mathlib.Tactic.Linarith

/-! # Analytic continuation of points sampled in arclength time -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Filter Polynomial Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {s : ℝ}

abbrev RayAt (p : Marked k) (γ : ℝ → ℂ) :=
  IsShortestRay k (rootPolynomial p.1) p.2 γ

/-- The continued point can be reached within the same cost. All minimizing
rays near the specified ray pass through it at the original time. -/
def AnalyticSample (p : Marked k) (γ : ℝ → ℂ) (s : ℝ) : Prop :=
  ∃ g : Marked k → ℂ, AnalyticAt ℂ g p ∧ g p = γ s ∧ SampleHistory p γ s g ∧
    (∀ᶠ q in 𝓝 p, distanceTo k (rootPolynomial q.1) q.2 q.2 {g q} ≤ s) ∧
    ∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 → q.2 s = g q.1

theorem eventually_one_power {X : Type*} {L : Filter X} {f : X → ℂ}
    {z w : ℂ} (hk : 0 < k) (h : Tendsto f L (𝓝 z)) :
    ∀ᶠ x in L, f x ^ k = w → f x = z := by
  let A := {u : ℂ | u ^ k = w ∧ u ≠ z}
  have hf : A.Finite := (nthRootsFinset k w).finite_toSet.subset
    (fun u hu => (mem_nthRootsFinset hk _).mpr hu.1)
  filter_upwards [h.eventually (hf.isClosed.isOpen_compl.mem_nhds
    (show z ∈ Aᶜ from fun hz => hz.2 rfl))] with x hx he
  exact by_contradiction fun hn => hx ⟨he,hn⟩

theorem eventually_short_initial (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    {P : Marked k × ℂ → Prop} (h : ∀ᶠ q in 𝓝 (p,p.2), P q) :
    ∃ τ > (0:ℝ), ∀ᶠ q in 𝓝 p, ∀ δ, RayAt q δ → ∀ s ∈ Icc 0 τ, P (q,δ s) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U,hU,V,hV,h₀⟩ := eventually_prod_iff.mp h
  obtain ⟨r,hr,hr'⟩ := eventually_nhds_iff_ball.mp hV
  obtain ⟨τ,hτ,ht⟩ := uniform_start hk hm p.2 hr
  refine ⟨τ,hτ,?_⟩
  filter_upwards [hU,ht] with q hq hh δ hd s hs
  exact h₀ hq (hr' _ (hh δ hd _ hs))

theorem eventually_small_power (hk : 0 < k)
    {P : Marked k × ℂ → Prop} (h : ∀ᶠ q in 𝓝 (p,(0:ℂ)), P q) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝 p, ∀ z : ℂ, z^(k+1) = (s:ℂ)^k →
      ∀ r : ℝ, r ∈ Icc 0 1 → P (q,(r:ℂ)*z) := by
  rw [nhds_prod_eq] at h
  obtain ⟨U,hU,V,hV,h₀⟩ := eventually_prod_iff.mp h
  obtain ⟨ε,hε,hε'⟩ := eventually_nhds_iff_ball.mp hV
  have ht := (departureScale_zero hk).norm
  rw [norm_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hε)] with s hs hs'
  filter_upwards [hU] with q hq z hz r hr
  have hnorm : ‖z‖ = ‖(departureScale k s:ℂ)‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.succ_ne_zero k)).mp
      (by rw [← norm_pow,← norm_pow,departureScale_pow k hs,hz])
  apply h₀ hq
  apply hε'
  rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt (hnorm.trans_lt hs')

end HeunSpectralTrees.Geometry
