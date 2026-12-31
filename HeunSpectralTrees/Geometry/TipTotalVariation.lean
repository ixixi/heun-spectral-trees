module

public import HeunSpectralTrees.Geometry.TipCircleScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Total variation of the terminal angle at a leading root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}

open scoped Real Asymptotics
variable {B r x y : ℝ} {U : Set ℝ} {A : ℝ → ℝ}

/-- Variation sums taken over regular angular subintervals. Their total
length is at most one full turn. Overlap is permitted, so this family
also controls every subdivision of the regular part of a circle. -/
def tipVariationSums (k : ℕ) (Q : Polynomial ℂ) (ξ : ℂ) (r : ℝ) : Set ℝ :=
  {s | ∃ (n : ℕ) (U : Fin n → Set ℝ) (A : Fin n → ℝ → ℝ) (x y : Fin n → ℝ),
    (∀ i, IsOpen (U i) ∧ Convex ℝ (U i) ∧ x i ∈ U i ∧ y i ∈ U i ∧
      (∀ θ ∈ U i, ¬ IsTie k Q (ξ+(r:ℂ)*phase θ)) ∧ TerminalLift k Q ξ r (U i) (A i)) ∧
      (∑ i, |y i - x i|) ≤ 2*π ∧ s = ∑ i, |A i (y i) - A i (x i)|}

def tipVariationEnvelope (k : ℕ) (Q : Polynomial ℂ) (ξ : ℂ) (r : ℝ) :=
  sSup (tipVariationSums k Q ξ r)

theorem tipVariationSums_zero (k : ℕ) (Q : Polynomial ℂ) (ξ : ℂ) (r : ℝ) :
    0 ∈ tipVariationSums k Q ξ r := by
  refine ⟨0,fun _ => ∅,fun _ _ => 0,fun _ => 0,fun _ => 0,fun i => Fin.elim0 i,?_,?_⟩
  · simpa using Real.two_pi_pos.le
  · simp

theorem CircleRate.sum_bound (hc : CircleRate k Q ξ r B) (H : RootInput k m Q P ξ)
    (hb : 0 < B) : ∀ s ∈ tipVariationSums k Q ξ r, s ≤ 2*π*B := by
  rintro s ⟨n,U,A,x,y,h,h₁,rfl⟩
  have hh (i : Fin n) : |A i (y i)-A i (x i)| ≤ |y i-x i| * B := by
    obtain ⟨ho,hc',hx,hy,ht,hA⟩ := h i
    have hd := fun θ hθ => hc.lift_derivative H (ht θ hθ) hA (ho.mem_nhds hθ)
    have he := hc'.norm_image_sub_le_of_norm_deriv_le (fun θ hθ => (hd θ hθ).1)
      (fun θ hθ => (hd θ hθ).2) hx hy
    rwa [Real.norm_eq_abs,Real.norm_eq_abs,mul_comm] at he
  exact (Finset.sum_le_sum (fun i _ => hh i)).trans
    (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h₁ hb.le)

theorem RootInput.total_variation (H : RootInput k m Q P ξ) :
    (∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
      (∀ U : Set ℝ, IsOpen U → Convex ℝ U → U.Nonempty →
        (∀ θ ∈ U, ¬ IsTie k Q (ξ+(r:ℂ)*phase θ)) → ∃ A, TerminalLift k Q ξ r U A) ∧
      (∀ s ∈ tipVariationSums k Q ξ r, s ≤ tipVariationEnvelope k Q ξ r) ∧
      tipVariationEnvelope k Q ξ r ≤
        2*π*tipAngularBound k m P ξ * tipVariationScale k m r) ∧
    tipVariationEnvelope k Q ξ =O[𝓝[>] 0] tipVariationScale k m ∧
    Tendsto (tipVariationEnvelope k Q ξ) (𝓝[>] 0) (𝓝 0) := by
  let C := 2*π*tipAngularBound k m P ξ
  have ht : 0 < C := mul_pos Real.two_pi_pos (div_pos (tipRate_pos _ _)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr H.hp) _))
  have hb (r : ℝ) (h : 0 < tipAngularBound k m P ξ * tipVariationScale k m r ∧
      CircleRate k Q ξ r (tipAngularBound k m P ξ * tipVariationScale k m r)) :
      (∀ s ∈ tipVariationSums k Q ξ r, s ≤ tipVariationEnvelope k Q ξ r) ∧
      tipVariationEnvelope k Q ξ r ≤ C * tipVariationScale k m r := by
    have hs := h.2.sum_bound H h.1
    refine ⟨fun _ hx => le_csSup ⟨_,fun _ hy => hs _ hy⟩ hx,?_⟩
    unfold C
    rw [mul_assoc]
    exact csSup_le ⟨0,tipVariationSums_zero _ _ _ _⟩ hs
  have he : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ),
      0 ≤ tipVariationEnvelope k Q ξ r ∧ tipVariationEnvelope k Q ξ r ≤ C * tipVariationScale k m r :=
    H.circle_rate.mono fun r hr => ⟨(hb r hr).1 0 (tipVariationSums_zero _ _ _ _),(hb r hr).2⟩
  refine ⟨H.circle_rate.mono fun r hr =>
    ⟨fun _ ho hc hn ht => hr.2.lift H hc ho hn ht,hb r hr⟩,Asymptotics.isBigO_iff.mpr ⟨C,?_⟩,?_⟩
  · filter_upwards [he] with r hr
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr.1]
    exact hr.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) ht.le)
  · have h := (tipVariationScale_zero H.hk H.hm).const_mul C
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (he.mono fun _ hr => hr.1) (he.mono fun _ hr => hr.2)

end HeunSpectralTrees.Geometry
