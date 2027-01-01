module

public import HeunSpectralTrees.Spatial.CircleLaws

@[expose] public section

/-! # Integration across finitely many seams of a period -/

namespace HeunSpectralTrees.Spatial.Circle

open MeasureTheory Real Set

noncomputable section

theorem fundamental {f d : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (s : Finset ℝ)
    (hf : Continuous f) (hi : IntervalIntegrable d volume a b)
    (hd : ∀ θ ∈ Ioo a b, θ ∉ s → HasDerivAt f (d θ) θ) :
    (∫ θ in a..b, d θ) = f b - f a := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf.continuousOn
      (fun θ hθ => hd θ hθ (by simp)) hi
  | @insert c s _ ih =>
    by_cases h : c ∈ Ioo a b
    · have h₁ : IntervalIntegrable d volume a c := hi.mono_set (by
        rw [uIcc_of_le hab,uIcc_of_le h.1.le]
        exact Icc_subset_Icc le_rfl h.2.le)
      have h₂ : IntervalIntegrable d volume c b := hi.mono_set (by
        rw [uIcc_of_le hab,uIcc_of_le h.2.le]
        exact Icc_subset_Icc h.1.le le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
        ih h.1.le h₁ (fun θ hθ hs => hd θ ⟨hθ.1,hθ.2.trans h.2⟩
          (by simp [hs,hθ.2.ne])),
        ih h.2.le h₂ (fun θ hθ hs => hd θ ⟨h.1.trans hθ.1,hθ.2⟩
          (by simp [hs,hθ.1.ne']))]
      abel
    · refine ih hab hi (fun θ hθ hs => hd θ hθ ?_)
      exact fun h' => (Finset.mem_insert.mp h').elim
        (fun e => h (e ▸ hθ)) hs

theorem coeff_derivative {f d : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) (hi : Regular d) (s : Finset ℝ)
    (hd : ∀ θ ∈ Ioo 0 (2*π), θ ∉ s → HasDerivAt f (d θ) θ) (n : ℤ) :
    coeff d n = -Complex.I*(n:ℂ)*coeff f n := by
  let z := Complex.I*(n:ℂ)
  let e := fun θ : ℝ => Complex.exp (z*θ)
  have he : Continuous e := by unfold e; fun_prop
  have h₀ : e 0 = 1 := by simp [e]
  have h₁ : e (2*π) = 1 := by
    unfold e z
    rw [← Complex.exp_int_mul_two_pi_mul_I n]
    push_cast
    congr 1
    ring
  have h₂ : IntervalIntegrable d volume 0 (2*π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le period_pos.le]
    unfold Regular at hi
    exact hi.integrable (by norm_num)
  have h₃ := h₂.mul_continuousOn he.continuousOn
  have h₄ : IntervalIntegrable (fun θ => f θ * e θ) volume 0 (2*π) :=  (hf.mul he).intervalIntegrable (μ := volume) 0 (2*π)
  have h := fundamental period_pos.le s (hf.mul he) (h₃.add (h₄.const_mul z)) (by
    intro θ hθ hn
    have hE : HasDerivAt e (z * e θ) θ := by
      have h' := ((hasDerivAt_id' θ).ofReal_comp.const_mul z).cexp
      convert h' using 1
      unfold e
      simp
      ring
    convert (hd θ hθ hn).mul hE using 1
    ring)
  have hb : f (2*π) = f 0 := by simpa only [zero_add] using hp 0
  simp only [Pi.mul_apply,hb,h₀,h₁,mul_one,sub_self] at h
  rw [intervalIntegral.integral_add h₃ (h₄.const_mul z),
    intervalIntegral.integral_const_mul] at h
  rw [coeff_length,coeff_length]
  change (2*π)⁻¹ • (∫ θ in (0:ℝ)..2*π, d θ*e θ) =
    -Complex.I*(n:ℂ)*((2*π)⁻¹ • ∫ θ in (0:ℝ)..2*π, f θ*e θ)
  rw [eq_neg_of_add_eq_zero_left h,Complex.real_smul,Complex.real_smul]
  unfold z
  ring

end
end HeunSpectralTrees.Spatial.Circle
