module

public import HeunSpectralTrees.Geometry.StemPass
public import HeunSpectralTrees.Geometry.InnerLiftTime
public import HeunSpectralTrees.Geometry.MatchLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Eliminating the arclength coefficient at two overlapping samples -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B M K : ℝ} {V R : AnnularPair → ℂ} {A D C F : ℂ → ℂ}
    {b L : ℂ}

def rootValue (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (θ : ℝ)
    (A D C : ℂ → ℂ) (b L : ℂ) :=
  A b - branchScale k m P ξ θ * (Complex.exp ((collisionExponent k m:ℂ)*L) * (D b - L*C b))

def rootBranch (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (θ a : ℝ)
    (A D C : ℂ → ℂ) (b : ℂ) :=
  rootValue k m P ξ θ A D C b (rayLog (θ-a) b)

theorem double_exp {d z w : ℂ}
    (h₁ : Complex.exp (d+z) = w) (h₂ : Complex.exp (d+2*z) = w) :
    Complex.exp d = w := by
  have he : Complex.exp (d+z) * Complex.exp z = Complex.exp (d+z) := by
    rw [← Complex.exp_add,show d+z+z = d+2*z by ring,h₂,h₁]
  have hz := mul_left_cancel₀ (Complex.exp_ne_zero _) (he.trans (mul_one _).symm)
  rwa [Complex.exp_add,hz,mul_one] at h₁

def OverlapAt (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ)
    (θ r : ℝ) (V R : AnnularPair → ℂ) (A : ℂ → ℂ) (b L : ℂ) (γ : ℝ → ℂ) (M : ℝ) : Prop :=
  let t := collisionScale k m P ξ b*M
  let w := innerRay k m P ξ b γ M
  Complex.exp (A b + outerLift k m P ξ θ V R b (γ t) - (t:ℂ)) = terminalCoefficient γ ∧
  w ∈ exteriorSlit r ∧ rayLog θ (γ t-ξ) = L + Complex.log w

theorem OverlapAt.evaluate (hO : OverlapAt k m P ξ θ r V R A b L γ M)
    {c : ℂ} (hw : innerRay k m P ξ b γ M ∈ ball 0 K)
    (hmatch : ∀ w ∈ exteriorSlit r ∩ ball (0:ℂ) K,
      Complex.exp ((collisionExponent k m:ℂ)*L) * F w =
        annularValue (collisionExponent k m) V R b (L+Complex.log w) +
          Complex.exp ((collisionExponent k m:ℂ)*L) * (D b - L*C b))
    (hlinear : innerLift k m P ξ θ b L F (γ (collisionScale k m P ξ b*M)) =
      (↑(collisionScale k m P ξ b*M):ℂ)*c) :
    Complex.exp (rootValue k m P ξ θ A D C b L +
      (↑(collisionScale k m P ξ b*M):ℂ)*(c-1)) = terminalCoefficient γ := by
  obtain ⟨he,hz,hlog⟩ := hO
  have hh := hmatch _ ⟨hz,hw⟩
  rw [← hlog] at hh
  unfold innerRay at hh
  unfold innerLift at hlinear
  rw [hh,mul_add] at hlinear
  rw [← he]
  congr 1
  unfold rootValue outerLift outerCoordinate
  linear_combination -hlinear

theorem matched_action (hγ : IsShortestRay k Q (ξ+b) γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) (hn : m+n=k+1) (hp : P.eval ξ ≠ 0)
    (h : Q = (X-Polynomial.C ξ)^m * P) (ht : phase θ ^ n = unitDirection (P.eval ξ))
    (hL : Complex.exp L = b)
    (hmatch : MatchesInterior k m (collisionUnit k P ξ) V R D C r K b)
    (hM' : 0 < M) (hW : ∀ s ∈ Ioc 0 (3*M), innerRay k m P ξ b γ s ∈ innerPatch K)
    (h₁ : OverlapAt k m P ξ θ r V R A b L γ M)
    (h₂ : OverlapAt k m P ξ θ r V R A b L γ (2*M)) :
    Complex.exp (rootValue k m P ξ θ A D C b L) = terminalCoefficient γ := by
  obtain ⟨F,hF,h₀,hmatch⟩ := hmatch
  obtain ⟨c,hc⟩ := hγ.lift_time hk hd hQ hM hn hp h ht hL hF h₀ (by positivity) hW
  have hσ := collisionScale_pos k m hp (hL.symm.trans_ne (Complex.exp_ne_zero _))
  have hv (s) (hs : s ∈ Ioo 0 (3*M)) (ho : OverlapAt k m P ξ θ r V R A b L γ s) :=
    ho.evaluate (hW _ (Ioo_subset_Ioc_self hs)).2 (hmatch L hL)
      (hc _ ⟨mul_pos hσ hs.1,mul_lt_mul_of_pos_left hs.2 hσ⟩)
  refine double_exp (hv _ ⟨hM',by linarith⟩ h₁) ?_
  rw [← hv _ ⟨by linarith,by linarith⟩ h₂]
  congr 1
  push_cast
  ring

end HeunSpectralTrees.Geometry
