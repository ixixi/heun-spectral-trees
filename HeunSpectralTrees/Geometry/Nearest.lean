module

public import HeunSpectralTrees.Geometry.ScaledTrial
public import HeunSpectralTrees.Main.TipTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Every limiting winner has a smallest signed angular distance -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


open Real Planar

theorem angular_strict (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    {a b : ℝ} (ha : a ∈ Icc (-π) π) (hb : |b| < |a|) :
    heightFactor k m * cos (collisionExponent k m * a) <
      heightFactor k m * cos (collisionExponent k m * b) := by
  have hα := collisionExponent_pos hk hm
  have h₁ := mul_lt_mul_of_pos_left hb hα
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mpr ha) hα.le
  have h₃ := mul_le_mul_of_nonneg_right (root_exponent_le k hm') pi_pos.le
  rw [one_mul] at h₃
  have h₄ := cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hα.le (abs_nonneg b))
    (h₂.trans h₃) h₁
  apply mul_lt_mul_of_pos_left _ (heightFactor_pos hk hm)
  rw [← Real.cos_abs,abs_mul,abs_of_pos hα,← Real.cos_abs (collisionExponent k m * b),
    abs_mul,abs_of_pos hα]
  exact h₄

theorem SignedLimit.nearest [l.NeBot] (hl : SignedLimit k m P ξ l u G δ γ a v)
    (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-Polynomial.C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i)) (hm' : 0 < m)
    (hδ : IsShortestRay k Q ξ δ) (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 v)) :
    TipNearest k Q ξ v δ a := by
  refine ⟨hδ,hl.2.2.1,hl.2.2.2.1,?_⟩
  intro η hη b _ he
  by_contra! hb'
  have hnv : ‖v‖ = 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq hv.norm tendsto_const_nhds
    filter_upwards [hb.eventually self_mem_nhdsWithin] with i hi
    rw [← phase_arg hi,phase_one]

  have hb₀ : b ∈ Ioo (-π) π := abs_lt.mp (hb'.trans_le (abs_le.mpr hl.2.2.1))
  obtain ⟨h₁,h₂⟩ := relative_phase_limit hb hv hnv hb₀
  have h₃ := hl.height hk hm hd hQ hM h hp hb hg hm' hδ hv
  have h₄ := angular_strict hk hm hm' hl.2.2.1 hb'
  obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr h₄)
  have h₅ := (((Real.continuous_cos.tendsto _).comp (h₁.const_mul (collisionExponent k m))).const_mul (heightFactor k m)).sub_const ε
  have h₆ := hη.scaled_trial hk hm hm' hd hQ hM h hp hε
  have h₇ := h₃.eventually_lt h₅ (by linarith)
  obtain ⟨i,hi,harg,he',hi'⟩ := ((hb.eventually h₆).and
    ((h₁.eventually (isOpen_Ioo.mem_nhds hb₀)).and (h₂.and h₇))).exists
  exact hi'.not_ge (hi _ (Ioo_subset_Icc_self harg) (he.trans he'))

end HeunSpectralTrees.Geometry
