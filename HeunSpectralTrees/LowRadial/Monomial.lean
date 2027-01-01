module

public import HeunSpectralTrees.LowRadial.MomentChart
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! # First variation in a monomial direction -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k d : ℕ}

def unitMode (i : Fin (d+1)) : Fin (d+1) → ℂ := Pi.single i 1

def modeDensity (X : Fin (k+1) → ℂ) (n : ℕ) (z : ℂ) :=
  ((n:ℂ)+1) * z^n + ((k:ℂ)⁻¹*z^n +
    ∑ j, (-((k:ℂ)⁻¹)) * powerChord n (X j) z)

theorem move_mode (i : Fin (d+1)) (u z : ℂ) :
    move (u • unitMode i) z = z + u * z^(i.val+1) := by
  simp [move_expansion,unitMode,Pi.single_apply]

theorem deriv_power_step (a b : ℂ) :
    HasDerivAt (fun t : ℂ => (1+t*b)^a) (a*b) 0 := by
  have hs : 1+(0:ℂ)*b ∈ slitPlane := by simp [slitPlane]
  simpa using! (((hasDerivAt_id' (0:ℂ)).mul_const b).const_add 1).cpow_const (c := a) hs

theorem deriv_mode (X : Fin (k+1) → ℂ) (i : Fin (d+1)) (z : ℂ) :
    HasDerivAt (fun t : ℂ => densityChange X (t • unitMode i) z) (modeDensity X i.val z) 0 := by
  have hf (j : Fin (k+1)) := deriv_power_step (-((k:ℂ)⁻¹)) (powerChord i.val (X j) z)
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) fun j _ => hf j
  have hg := (deriv_power_step ((k:ℂ)⁻¹) (z^i.val)).mul hp
  have hs := ((((hasDerivAt_id' (0:ℂ)).mul_const ((i.val:ℂ)+1)).mul_const (z^i.val)).const_add 1)
  simpa [densityChange,multiplier,factorAtZero,factorAtTip,speed,modeDensity,
    unitMode,Pi.single_apply] using! hs.mul hg

theorem mode_action (X : Fin (k+1) → ℂ) (i : Fin (d+1)) (z : ℂ) :
    armDerivative (integrand X 0) 0 z (unitMode i) = modeDensity X i.val z := by
  have hs : Safe X (0 : Fin (d+1) → ℂ) z := by simp [Safe,factorAtZero,factorAtTip,slitPlane]
  have hd := armDerivative_spec (integrand_analytic 0 hs)
  have h : HasDerivAt (fun t : ℂ => t • unitMode i) (unitMode i) 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).smul_const (unitMode i)
  have h' := hd.comp_hasDerivAt_of_eq (0:ℂ) h (by simp)
  simp only [Function.comp_def,integrand,pow_zero,mul_one] at h'
  exact h'.unique (deriv_mode X i z)

theorem moment_mode (X : Fin (k+1) → ℂ) (a : Arm) (i : Fin (d+1)) :
    fderiv ℂ (fun c => transported X a c 0) 0 (unitMode i) = a.eval (modeDensity X i.val) := by
  rw [(moment_response X a d 0).2]
  simp_rw [mode_action]

end
end HeunSpectralTrees.LowRadial
