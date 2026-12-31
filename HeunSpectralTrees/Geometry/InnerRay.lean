module

public import HeunSpectralTrees.Geometry.InnerLimit
public import HeunSpectralTrees.Geometry.MovingEval
public import HeunSpectralTrees.Geometry.PlaneRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Blowing up a ray at a collision -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q P : Polynomial ℂ} {ξ b : ℂ} {γ : ℝ → ℂ}

def innerRay (k m : ℕ) (P : Polynomial ℂ) (ξ b : ℂ) (γ : ℝ → ℂ) (s : ℝ) : ℂ :=
  (γ (collisionScale k m P ξ b * s)-ξ)/b

theorem innerRay_start (m : ℕ) (hp : P.eval ξ ≠ 0) (hb : b ≠ 0)
    (hγ : IsShortestRay k Q (ξ+b) γ) {s : ℝ} (hs : s ≤ 0) :
    innerRay k m P ξ b γ s = 1 := by
  rw [innerRay,hγ.1 _ (mul_nonpos_of_nonneg_of_nonpos
    (collisionScale_pos k m hp hb).le hs),add_sub_cancel_left,div_self hb]

theorem innerRay_distance (m : ℕ) (hp : P.eval ξ ≠ 0) (hb : b ≠ 0)
    (hγ : IsShortestRay k Q (ξ+b) γ) (r s : ℝ) :
    rescaledDistance k m Q P ξ b (innerRay k m P ξ b γ r) (innerRay k m P ξ b γ s) =
      |max 0 s - max 0 r| := by
  have hc := collisionScale_pos k m hp hb
  have he (u : ℝ) : ξ+b*innerRay k m P ξ b γ u =
      γ (collisionScale k m P ξ b*u) := by
    rw [innerRay,mul_div_cancel₀ _ hb,add_sub_cancel]
  unfold rescaledDistance
  rw [he,he,hγ.real_time,div_eq_iff hc.ne',mul_comm |max 0 s - max 0 r|]
  let C := collisionScale k m P ξ b
  have hm (x) : max 0 (C*x) = C * max 0 x := by
    rw [mul_max_of_nonneg _ _ hc.le,mul_zero]
  have hh : |C| * |max 0 s - max 0 r| = |C * (max 0 s - max 0 r)| := (abs_mul _ _).symm
  rw [abs_of_pos hc,mul_sub] at hh
  rw [hm,hm,hh]

theorem innerRay_bounded (hk : 0 < k) (hm : m < k)
    (hQ : Q ≠ 0) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0) (s : ℝ) :
    ∀ᶠ b in 𝓝[≠] (0:ℂ), ∀ γ, IsShortestRay k Q (ξ+b) γ →
      innerDistance k m 1 (innerRay k m P ξ b γ s) ≤ 2 * max 0 s := by
  let R := 2 * max 0 s + 1
  have hr : 0 < R := by unfold R; linarith [le_max_left 0 s]
  filter_upwards [inner_lower hk hm hQ hM h hp hr (half_pos zero_lt_one)
    (half_lt_self zero_lt_one),self_mem_nhdsWithin] with b he hb γ hγ
  have h₁ : innerDistance k m 1 1 ≤ R := by rw [innerDistance,distanceTo_self]; exact hr.le
  have h₂ := he _ (innerRay k m P ξ b γ s) h₁
  have hd := innerRay_distance m hp hb hγ 0 s
  rw [innerRay_start m hp hb hγ le_rfl,max_self,sub_zero,
    abs_of_nonneg (le_max_left _ _)] at hd
  rw [hd] at h₂
  have h₃ := min_le_iff.mp (show min R (innerDistance k m 1 (innerRay k m P ξ b γ s))
      ≤ 2 * max 0 s by linarith)
  exact h₃.resolve_left (not_le.mpr (lt_add_one _))

theorem innerRay_compact (hk : 0 < k) (hm : m < k)
    (hQ : Q ≠ 0) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    {ι : Type*} (l : Ultrafilter ι) {u : ι → ℂ} {G : ι → ℝ → ℂ}
    (hb : Tendsto u l (𝓝[≠] 0)) (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i)) :
    ∃ δ : ℝ → ℂ, Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 δ) := by
  have h₁ (s : ℝ) :
      ∃ z : ℂ, Tendsto (fun i => innerRay k m P ξ (u i) (G i) s) l (𝓝 z) := by
    let f := fun i => innerRay k m P ξ (u i) (G i) s
    have h₂ : ∀ᶠ i in l, innerDistance k m 1 (f i) ≤ 2 * max 0 s := by
      filter_upwards [hg,hb.eventually (innerRay_bounded hk hm hQ hM h hp s)]
        with i hi h' using h' _ hi
    obtain ⟨z,_,hz⟩ := (inner_ball_compact hk hm (2 * max 0 s)).ultrafilter_le_nhds
      (l.map f) (le_principal_iff.mpr h₂)
    exact ⟨z,hz⟩
  choose δ hδ using h₁
  exact ⟨δ,tendsto_pi_nhds.mpr hδ⟩

end HeunSpectralTrees.Geometry
