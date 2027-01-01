module

public import HeunSpectralTrees.Finite.HighSeam
public import HeunSpectralTrees.Finite.HighSurface

@[expose] public section

/-! # Positive normalization of the measured axis periods -/

namespace HeunSpectralTrees.Finite.High

open Real MeasureTheory

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l i : Fin (k+1)} {v : Trace x j l}

def Sectors.normalizer (x : Sectors k) (i : Fin (k+1)) :=
  x.factor*sin (π/k)/((π/k)*x.m i)

theorem Sectors.normalizer_pos (x : Sectors k) (i : Fin (k+1)) : 0 < x.normalizer i := by
  have hk : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by have := x.hk; omega)
  have ha : 0 < π/k := by positivity
  exact div_pos (mul_pos x.factor_pos (sin_pos_of_pos_of_lt_pi ha (div_lt_self pi_pos hk)))
    (mul_pos ha (x.m_pos i))

theorem AxisArc.observation (a : AxisArc v i) (u : Transported v) {f I : ℂ}
    (he : (a.sign:ℂ)*(a.toSeam u-a.fromSeam u) =
      f*(-2*Complex.I*(sin (π/k):ℂ)*I)) :
    (∫ t, a.charge u t) = f*((x.normalizer i:ℂ)*I) := by
  have h := a.average_identity u
  rw [he] at h
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (div_pos (x.m_pos i) x.factor_pos).ne')
  rw [h,Sectors.normalizer]
  push_cast
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast x.hk0.ne'
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hm := Complex.ofReal_ne_zero.mpr (x.m_pos i).ne'
  have hF := Complex.ofReal_ne_zero.mpr x.factor_pos.ne'
  have hI : Complex.I*Complex.I = -1 := Complex.I_mul_I
  rw [show Complex.I*(k:ℂ)/(2*π)*(f*(-2*Complex.I*(Complex.sin ((π:ℂ)/k))*I)) =
    -(Complex.I*Complex.I)*(k:ℂ)/π*f*(Complex.sin ((π:ℂ)/k))*I by ring,hI]
  field_simp

theorem SurfaceBand.observed_right (s : SurfaceBand v) :
    s.sector.right.observed = ∫ t, v.right.charge s.field t := rfl

theorem SurfaceBand.observed_left (s : SurfaceBand v) :
    s.sector.left.observed = ∫ t, v.left.charge s.field t := rfl

end
end HeunSpectralTrees.Finite.High
