module

public import HeunSpectralTrees.Geometry.BranchRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The exact antipodal period and its annular residue -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


open Real

theorem rayLog_shift (θ : ℝ) (b : ℂ) :
    rayLog (θ-(-π)) b = rayLog (θ-π) b + angularRate := by
  rw [rayLog,rayLog,phase_sub,phase_sub,phase_pi,phase_neg_pi,angularRate]
  push_cast
  ring

theorem rootBranch_shift (hα : collisionExponent k m = 1)
    (θ : ℝ) (A D C : ℂ → ℂ) (hb : b ≠ 0) :
    rootBranch k m P ξ θ π A D C b - rootBranch k m P ξ θ (-π) A D C b =
      -angularRate * (branchScale k m P ξ θ * (b*C b)) := by
  unfold rootBranch rootValue
  rw [hα,Complex.ofReal_one,one_mul,one_mul,exp_rayLog _ hb,exp_rayLog _ hb,rayLog_shift]
  ring

theorem exp_angularRate : Complex.exp angularRate = 1 := phase_full_turn

theorem annularValue_shift (V R : AnnularPair → ℂ) (b L : ℂ) :
    annularValue 1 V R b (L+angularRate) - annularValue 1 V R b L =
      angularRate * annularResidue 1 R b L := by
  have he : annularPoint b (L+angularRate) = annularPoint b L := by
    simp only [annularPoint,Complex.exp_neg,Complex.exp_add,exp_angularRate,mul_one]
  unfold annularValue annularResidue
  rw [he,Complex.ofReal_one,one_mul,one_mul,Complex.exp_add,exp_angularRate,mul_one]
  ring

theorem MatchesInterior.residue {K : ℝ} {w : ℂ} {H : ℂ → ℂ}
    (hx : MatchesInterior k m H V R D C r K b) (hα : collisionExponent k m = 1)
    (hw : w ∈ exteriorSlit r ∩ ball (0:ℂ) K) (hL : Complex.exp L = b) :
    annularResidue 1 R b (L+Complex.log w) = b*C b := by
  obtain ⟨F,_,_,hf⟩ := hx
  have h₁ := hf L hL w hw
  have h₂ := hf (L+angularRate) (by rw [Complex.exp_add,hL,exp_angularRate,mul_one]) w hw
  rw [hα,Complex.ofReal_one,one_mul,hL] at h₁
  rw [hα,Complex.ofReal_one,one_mul,Complex.exp_add,hL,exp_angularRate,mul_one,
    add_right_comm L angularRate (Complex.log w)] at h₂
  apply mul_left_cancel₀ angularRate_ne
  rw [← annularValue_shift V R]
  linear_combination h₁ - h₂

end HeunSpectralTrees.Geometry
