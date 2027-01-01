module

public import HeunSpectralTrees.Finite.HighPiecewise
public import HeunSpectralTrees.Finite.HighSectorCover

@[expose] public section

/-! # Construction of the transport equation from strip data -/

namespace HeunSpectralTrees.Finite.High

open Velocity Real Set Topology Filter

noncomputable section

variable {k : ℕ} {x : Sectors k}

abbrev StripField (k : ℕ) := Fin (k+1) → ℝ → ℝ → ℂ

structure SectorMap (x : Sectors k) (e : Equiv.Perm (Fin (k+1))) (a : ℂ)
    (f : StripField k) (G : ℝ → ℝ → ℂ) : Prop where
  lip : LocallyLipschitz (Function.uncurry G)
  periodic : ∀ t, Function.Periodic (G t) (2*π)
  value : ∀ i t φ, φ ∈ Icc (0:ℝ) (2*π/k) →
    G t (theta x e i φ t) = (↑(exp t):ℂ)*a*f (e i) (x.s t) φ
  smooth : ∀ i t φ, φ ∈ Ioo (0:ℝ) (2*π/k) →
    ContDiffAt ℝ 1 (Function.uncurry G) (t,theta x e i φ t)

def Cauchy (x : Sectors k) (f : StripField k) : Prop :=
  ∀ j t φ, φ ∈ Ioo (0:ℝ) (2*π/k) → ∃ z : ℂ,
    HasDerivAt (fun s => f j s φ) z (x.s t) ∧
    HasDerivAt (f j (x.s t)) (Complex.I*x.ρ j t*z) φ

variable {i : Fin (k+1)} {G : ℝ → ℝ → ℂ} {a : ℂ} {f : StripField k}

theorem SectorMap.piecewise (h : SectorMap x (order i) a f G) (hf : Cauchy x f) :
    PiecewiseField (trace x i) G := by
  refine ⟨h.lip,h.periodic,?_⟩
  intro t
  obtain ⟨C,hC⟩ := sector_cover x (order i) t
  refine ⟨C,?_⟩
  intro y hy hcy
  obtain ⟨j,φ,hφ,rfl⟩ := hC y hy hcy
  have hsm := h.smooth j t φ hφ
  refine ⟨hsm,?_⟩
  obtain ⟨z,hz,hz'⟩ := hf (order i j) t φ hφ
  let c : ℂ := exp t*a*z*↑(x.s t*x.p t)
  have ht : HasDerivAt (fun s => G s (theta x (order i) j φ s))
      (G t (theta x (order i) j φ t)+c) t := by
    simp_rw [h.value j _ _ (Ioo_subset_Icc_self hφ)]
    have hf' := hz.scomp t (x.ds t)
    rw [Complex.real_smul] at hf'
    convert (((Real.hasDerivAt_exp t).ofReal_comp.mul_const a).fun_mul hf') using 1
    · rfl
    unfold c Sectors.p
    simp only [Function.comp_apply]
    ring
  have ha : HasDerivAt (fun y => G t (theta x (order i) j y t))
      (Complex.I*c*↑(x.ρ (order i j) t/(x.s t*x.p t))) φ := by
    have hd := hz'.const_mul ((↑(exp t):ℂ)*a)
    have he : (↑(exp t):ℂ)*a*(Complex.I*↑(x.ρ (order i j) t)*z) =
        Complex.I*c*↑(x.ρ (order i j) t/(x.s t*x.p t)) := by
      have hn := Complex.ofReal_ne_zero.mpr (mul_pos (x.hs t) (x.hp t)).ne'
      rw [Complex.ofReal_div]
      unfold c
      field_simp
    rw [← he]
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hφ.1 hφ.2] with y hy
    exact h.value j t y (Ioo_subset_Icc_self hy)
  obtain ⟨hd,ht'⟩ := sector_transport x (order i) j hφ rfl (hsm.differentiableAt (by simp)) ht ha
  rw [evolve,hd.deriv]
  exact ht'

end
end HeunSpectralTrees.Finite.High
