module

public import HeunSpectralTrees.Selection.SectorRotation
import Mathlib.Tactic.Linarith

/-!
# Joining two points of the same exterior sector
-/

@[expose] public section

open Polynomial Filter Topology Set
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {ι : Type*} {Γ : ι → ℝ → ℂ}
    {w w' z z' : ℂ} {R d : ℝ} {U : ℂ → ℂ}

theorem sector_arc (hR : 0 < R)
    (hc : ∀ z, R < ‖z‖ → ContinuousAt U z)
    (he : ∀ z, R < ‖z‖ → (U z ∈ rayComplement Γ ↔ ∀ i,
      unitDirection z ≠ terminalDirection (Γ i)))
    (hz : R < ‖z‖) (hz' : R < ‖z'‖)
    (hzw : U z ∈ connectedComponentIn (rayComplement Γ) w)
    (hzw' : U z' ∈ connectedComponentIn (rayComplement Γ) w')
    (hd : phase d * unitDirection z = unitDirection z')
    (h : ∀ u ∈ Icc (0:ℝ) 1, ∀ l, phase (u*d) * unitDirection z ≠ terminalDirection (Γ l)) :
    w' ∈ connectedComponentIn (rayComplement Γ) w := by
  let r := fun u : ℝ ↦ (1-u)*‖z‖ + u*‖z'‖
  let v := fun u : ℝ ↦ phase (u*d) * unitDirection z
  let g := fun u : ℝ ↦ (r u:ℂ)*v u
  have hr (u) (hu : u ∈ Icc (0:ℝ) 1) : R < r u :=
    convex_Ioi (𝕜 := ℝ) R hz hz' (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)
  have hv (u) : ‖v u‖ = 1 := by
    rw [show v u = phase (u*d) * unitDirection z from rfl,norm_mul,phase_one,
      direction_norm_one (norm_pos_iff.mp (hR.trans hz)),one_mul]
  have hg (u) (hu : u ∈ Icc (0:ℝ) 1) : R < ‖g u‖ := by
    unfold g
    rw [norm_mul,hv,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hR.trans (hr u hu))]
    exact hr u hu
  have hgc : Continuous g := by
    unfold g r v
    exact (by fun_prop : Continuous (fun u : ℝ ↦ (((1-u)*‖z‖+u*‖z'‖:ℝ):ℂ))).mul
      ((continuous_phase.comp (continuous_id.mul continuous_const)).mul continuous_const)
  have hcc := isPreconnected_Icc.image (U ∘ g)
    (fun u hu ↦ ((hc _ (hg u hu)).comp hgc.continuousAt).continuousWithinAt)
  have hi : (U ∘ g) '' Icc 0 1 ⊆ rayComplement Γ := by
    rintro _ ⟨u,hu,rfl⟩
    rw [Function.comp_apply,he _ (hg _ hu)]
    unfold g
    rw [direction_real_mul _ (hR.trans (hr u hu)),unitDirection,hv,Complex.ofReal_one,div_one]
    exact h u hu
  have h₀ : U z ∈ (U ∘ g) '' Icc 0 1 := by
    refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    simp [g,r,v,phase,unitDirection,mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (hR.trans hz).ne')]
  have h₁ : U z' ∈ (U ∘ g) '' Icc 0 1 := by
    refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    simp only [Function.comp_apply,g,r,v,one_mul,hd,sub_self,zero_mul,zero_add]
    rw [unitDirection,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hR.trans hz').ne')]
  rw [connectedComponentIn_eq hzw,connectedComponentIn_eq (hcc.subset_connectedComponentIn h₀ hi h₁),
    ← connectedComponentIn_eq hzw']
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,hzw'⟩)

end HeunSpectralTrees.Selection
