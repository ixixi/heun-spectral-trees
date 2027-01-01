module

public import HeunSpectralTrees.Finite.HighDifferentiate
public import HeunSpectralTrees.Finite.HighBand

@[expose] public section

/-! # Projecting the transport equation onto an arbitrary frequency -/

namespace HeunSpectralTrees.Finite.High.Transported

open Real MeasureTheory Spatial.Circle

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l} (u : Transported v)

def mode (n : ℤ) (t : ℝ) := coeff (u.G t) n

def interaction (n : ℤ) (t : ℝ) := Slice.coupled (v.v t) (u.d t) n

def residual (t : ℝ) := Slice.residual (v.v t) (u.G t) (u.d t)

theorem linear (t : ℝ) (n : ℤ) :
    coeff (evolve v u.G u.d t) n =
      coeff (u.G t) n+u.interaction n t-Complex.I*coeff (u.d t) n := by
  let B := fun w => phaseFactor n (2*π*w)
  let T := fun w : ℝ => 2*π*w
  have hc : Continuous T := by unfold T; fun_prop
  have hb : Continuous B := (phaseFactor_cont n).comp hc
  have h₁ : IntervalIntegrable (fun w => u.G t (T w)*B w) volume 0 1 := (((u.cont t).comp hc).mul hb).intervalIntegrable (μ := volume) 0 1
  have hᵥ : Continuous (fun w => (v.v t (T w):ℂ)) :=
    Complex.continuous_ofReal.comp ((v.transport t).cont.comp hc)
  have h₂ : IntervalIntegrable (fun w => (v.v t (T w):ℂ)*u.d t (T w)*B w) volume 0 1 := ((u.angle_int t).continuousOn_mul hᵥ.continuousOn).mul_continuousOn hb.continuousOn
  have h₃ : IntervalIntegrable (fun w => Complex.I*(u.d t (T w)*B w)) volume 0 1 := ((u.angle_int t).mul_continuousOn hb.continuousOn).const_mul Complex.I
  change _ = (∫ w in (0:ℝ)..1, u.G t (T w)*B w)+
    (∫ w in (0:ℝ)..1, (v.v t (T w):ℂ)*u.d t (T w)*B w)-
    Complex.I*(∫ w in (0:ℝ)..1, u.d t (T w)*B w)
  rw [← intervalIntegral.integral_add h₁ h₂,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₁.add h₂) h₃]
  unfold coeff
  apply intervalIntegral.integral_congr
  intro w _
  unfold evolve B T phaseFactor
  ring

theorem dmode (t : ℝ) (n : ℤ) :
    HasDerivAt (u.mode n) ((1-(n:ℂ))*u.mode n t+u.interaction n t) t := by
  have h := u.dcoeff t n
  rw [u.linear,(u.slice t).derivative] at h
  convert h using 1
  · rfl
  unfold mode
  linear_combination -(n:ℂ)*coeff (u.G t) n*Complex.I_sq

theorem dmean (t : ℝ) :
    HasDerivAt (u.mode 0) (u.mode 0 t+u.interaction 0 t) t := by
  simpa using u.dmode t 0

theorem dfirst (t : ℝ) :
    HasDerivAt (u.mode 1)
      (-Complex.I*(Phase.velocityMean (v.v t):ℂ)*u.mode 1 t+u.residual t) t := by
  simpa [mode,residual,Slice.residual,interaction] using u.dmode t 1

end
end HeunSpectralTrees.Finite.High.Transported
