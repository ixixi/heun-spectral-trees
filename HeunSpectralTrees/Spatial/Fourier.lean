module

public import HeunSpectralTrees.Spatial.Remainder

@[expose] public section

/-! # Subtracting the two moving modes from an angular average -/

namespace HeunSpectralTrees.Spatial

open MeasureTheory Real Phase Finite.High

noncomputable section

def harmonic (n : ℤ) (θ : ℝ) := Complex.exp (-Complex.I * (n:ℂ) * (θ:ℂ))

def errorMean (v : ℝ) (c : ℤ → ℂ) (g : ℝ → ℂ) :=
  angularMean v g - c 0 - c 1 * angularMean v (fun θ => Complex.exp (-Complex.I * θ))

theorem harmonic_norm (n : ℤ) (θ : ℝ) : ‖harmonic n θ‖ = 1 := by
  have he : -Complex.I*(n:ℂ)*(θ:ℂ) = ((-(n:ℝ)*θ : ℝ):ℂ) * Complex.I := by
    push_cast
    ring
  rw [harmonic,he,Complex.norm_exp_ofReal_mul_I]

theorem harmonic_mean (v : ℝ) (n : ℤ) :
    angularMean v (harmonic n) = wave (-(n:ℝ)*(2*π*v)) := by
  unfold harmonic
  simpa only [Complex.ofReal_intCast] using arc_mode v (n:ℝ)

theorem termwise (v : ℝ) {c : ℤ → ℂ} {g : ℝ → ℂ}
    (hg : ∀ θ, HasSum (fun n : ℤ => c n * harmonic n θ) (g θ)) :
    HasSum (fun n => c n * wave (-(n:ℝ)*(2*π*v))) (angularMean v g) := by
  have h₀ : HasSum c (g 0) := by simpa [harmonic] using hg 0
  have hm (n : ℤ) : Continuous (fun t : ℝ => c n * harmonic n (2*π*v*t)) := by
    unfold harmonic
    fun_prop
  have h : HasSum (fun n : ℤ => ∫ t in (0:ℝ)..1, c n * harmonic n (2*π*v*t))
      (angularMean v g) := by
    unfold angularMean
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ‖c n‖) (fun n => (hm n).aestronglyMeasurable) ?_
      (ae_of_all _ fun _ _ => h₀.summable.norm) intervalIntegrable_const
      (ae_of_all _ fun t _ => hg (2*π*v*t))
    intro n
    exact ae_of_all _ fun _ _ => by rw [norm_mul,harmonic_norm,mul_one]
  have he (n : ℤ) : (∫ t in (0:ℝ)..1, c n * harmonic n (2*π*v*t)) =
      c n * wave (-(n:ℝ)*(2*π*v)) := by
    rw [intervalIntegral.integral_const_mul,← harmonic_mean]
    rfl
  simpa only [he] using h

theorem rest_sum (v : ℝ) {c : ℤ → ℂ} {g : ℝ → ℂ}
    (hg : ∀ θ, HasSum (fun n : ℤ => c n * harmonic n θ) (g θ)) :
    HasSum (rest v c) (errorMean v c g) := by
  have h := ((termwise v hg).sub (hasSum_ite_eq (0:ℤ) (c 0))).sub
    (hasSum_ite_eq (1:ℤ) (c 1 * angularMean v (fun θ => Complex.exp (-Complex.I * θ))))
  have he : rest v c = fun n => c n * wave (-(n:ℝ)*(2*π*v))
      - (if n=0 then c 0 else 0)
      - (if n=1 then c 1 * angularMean v (fun θ => Complex.exp (-Complex.I * θ)) else 0) := by
    funext n
    by_cases hn : n=0 ∨ n=1
    · rcases hn with h|h <;> subst n
      · simp [rest,wave]
      · rw [wave_eq]
        simp [rest]
    simp [rest,(not_or.mp hn).1,(not_or.mp hn).2]
  rw [he]
  exact h

theorem W_fourier {k : ℕ} (x : Sectors k) (a b : Choice k)
    (hj : a.j ≠ b.j) (t : ℝ) {c : ℤ → ℂ} {g : ℝ → ℂ} {E : ℝ}
    (hc : HasSum (fun n : ℤ => (n:ℝ)*((n:ℝ)-1)*‖c n‖^2) E)
    (hg : ∀ θ : ℝ, HasSum (fun n : ℤ => c n * Complex.exp (-Complex.I * (n:ℂ) * (θ:ℂ))) (g θ)) :
    ‖weighted (a.l*x.weight a.j t) (b.l*x.weight b.j t)
       (errorMean (width x a.j t) c g) (errorMean (-(width x b.j t)) c g)‖ ≤
      W x a b t * Real.sqrt E :=
  W_remainder x a b hj t hc (rest_sum _ hg) (rest_sum _ hg)

end
end HeunSpectralTrees.Spatial
