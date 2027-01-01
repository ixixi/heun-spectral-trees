module

public import HeunSpectralTrees.Finite.HighField
public import HeunSpectralTrees.Finite.HighSpatial
public import HeunSpectralTrees.Spatial.Fourier

@[expose] public section

/-! # Applying the norm of the Fourier remainder and the two phase bounds -/

namespace HeunSpectralTrees.Finite.High

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {r : Fin 6} {v : Trace x j l}

structure Expansion (f : SectorField v) (g : MeanMode f.levels) where
  c : ℝ → ℤ → ℂ
  zero : ∀ t, c t 0 = g.g t
  first : ∀ t, c t 1 = f.levels.m t
  energy : ∀ t, HasSum (fun n : ℤ => (n:ℝ)*((n:ℝ)-1)*‖c t n‖^2) (f.levels.E t)
  series : ∀ t θ : ℝ, HasSum (fun n : ℤ => c t n*Complex.exp (-Complex.I*(n:ℂ)*(θ:ℂ))) (f.G t θ)

namespace SectorField

variable (f : SectorField v) (g : MeanMode f.levels) (e : Expansion f g)

theorem remainder_right (t : ℝ) :
    f.right.remainder g t = Spatial.errorMean (Phase.width x j t) (e.c t) (f.G t) := by
  rw [Spatial.errorMean,e.zero,e.first]
  rfl

theorem remainder_left (t : ℝ) :
    f.left.remainder g t = Spatial.errorMean (-Phase.width x l t) (e.c t) (f.G t) := by
  rw [Spatial.errorMean,e.zero,e.first]
  rfl

include e in
theorem spatial (hj : j ≠ l) (hr : (constants r).HasOrder k)
    (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ∃ W, SpatialEstimate f.right f.left g hr p q W := by
  refine ⟨_,spatial_estimate f.right f.left g hj hr hp hp' hq hq' ?_⟩
  intro t
  rw [f.remainder_right g e,f.remainder_left g e]
  exact Spatial.W_fourier x ⟨j,p,hp,hp'⟩ ⟨l,q,hq,hq'⟩ hj t (e.energy t) (e.series t)

include e in
theorem fourier_close (hj : j ≠ l) (hr : (constants r).HasOrder k)
    (hv : Verified r (constants r).initial) :
    (nominal x.hk).Close f.right.observed f.left.observed :=
  f.close hj hr hv g (f.spatial g e hj hr)

end SectorField
end HeunSpectralTrees.Finite.High
