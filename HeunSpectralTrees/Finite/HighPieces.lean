module

public import HeunSpectralTrees.Finite.HighCoordinates
public import HeunSpectralTrees.Finite.HighPatch
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-! # Smooth extensions of the individual strips to the moving seams -/

namespace HeunSpectralTrees.Finite.High

open Real Set Velocity Filter Topology

noncomputable section

variable {k : ℕ}

def AnalyticStrips (F : Fin (k+1) → ℂ → ℂ) :=
  ∀ i χ, ∀ φ ∈ Icc (0:ℝ) (2*π/k), AnalyticAt ℂ (F i) ((χ:ℝ)+Complex.I*φ)

theorem AnalyticStrips.cauchy {F : Fin (k+1) → ℂ → ℂ} (hf : AnalyticStrips F) (r : Radii k) :
    Cauchy r.sectors.clock (r.pullback F) :=
  r.cauchy_pullback fun i χ φ hφ => (hf i χ φ (Ioo_subset_Icc_self hφ)).differentiableAt

namespace Radii

variable (r : Radii k) (e : Equiv.Perm (Fin (k+1))) (a : ℂ)
    {F : Fin (k+1) → ℂ → ℂ} {G : ℝ → ℝ → ℂ}

def band (i : Fin (k+1)) := (angleInv r.sectors.clock e i) ⁻¹' Icc (0:ℝ) (2*π/k)

theorem closed_band (i : Fin (k+1)) : IsClosed (r.band e i) :=
  isClosed_Icc.preimage (smooth_angleInv _ _ _).continuous

def sectorValue (F : Fin (k+1) → ℂ → ℂ) (i : Fin (k+1)) (p : ℝ × ℝ) :=
  (↑(exp p.1):ℂ)*a*r.pullback F (e i) (r.sectors.clock.s p.1)
    (angleInv r.sectors.clock e i p)

theorem smooth_value (hf : AnalyticStrips F) (i : Fin (k+1)) {p : ℝ × ℝ}
    (hp : p ∈ r.band e i) : ContDiffAt ℝ 1 (r.sectorValue e a F i) p := by
  let xs := fun t => r.coordinate (e i) (r.sectors.clock.s t)
  let arg : ℝ × ℝ → ℂ := fun z => (xs z.1:ℂ)+Complex.I*angleInv r.sectors.clock e i z
  have he : ContDiff ℝ 1 (fun z : ℝ × ℝ => (↑(exp z.1):ℂ)*a) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_fst)).mul contDiff_const
  have hs : ContDiff ℝ 1 xs := r.smooth_coordinate _
  have hg : ContDiff ℝ 1 arg :=
    (Complex.ofRealCLM.contDiff.comp (hs.comp contDiff_fst)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (smooth_angleInv _ _ _)))
  have hd : AnalyticAt ℝ (F (e i)) (arg p) := (hf (e i) (xs p.1) _ hp).restrictScalars
  exact he.contDiffAt.mul (hd.contDiffAt.comp p hg.contDiffAt)

def ChartValues (F : Fin (k+1) → ℂ → ℂ) (G : ℝ → ℝ → ℂ) :=
  ∀ i t φ, φ ∈ Icc (0:ℝ) (2*π/k) →
    G t (theta r.sectors.clock e i φ t) =
      (↑(exp t):ℂ)*a*r.pullback F (e i) (r.sectors.clock.s t) φ

theorem value_on_band (hv : r.ChartValues e a F G) (i : Fin (k+1)) :
    EqOn (Function.uncurry G) (r.sectorValue e a F i) (r.band e i) := by
  intro p hp
  have h := hv i p.1 (angleInv _ _ i p) hp
  rw [theta_angleInv] at h
  exact h

theorem smooth_interior (hf : AnalyticStrips F) (hv : r.ChartValues e a F G)
    (i : Fin (k+1)) (t φ : ℝ) (hφ : φ ∈ Ioo (0:ℝ) (2*π/k)) :
    ContDiffAt ℝ 1 (Function.uncurry G) (t,theta r.sectors.clock e i φ t) := by
  have hn : r.band e i ∈ 𝓝 (t,theta r.sectors.clock e i φ t) := by
    refine (smooth_angleInv _ _ _).continuous.continuousAt.preimage_mem_nhds ?_
    rw [angleInv_theta]
    exact Icc_mem_nhds hφ.1 hφ.2
  exact (r.smooth_value e a hf i (mem_of_mem_nhds hn)).congr_of_eventuallyEq
    (Eventually.mono hn fun _ hp => r.value_on_band e a hv i hp)

end Radii
end
end HeunSpectralTrees.Finite.High
