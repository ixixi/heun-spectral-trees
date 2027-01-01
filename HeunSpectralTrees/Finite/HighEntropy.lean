module

public import HeunSpectralTrees.Finite.HighFinal

@[expose] public section

/-! # The log-displacement identity and the total energy

U is the angular average of the real log displacement and V the
average of its angular derivative times the imaginary displacement.
H denotes the sum of squared angular gradients and M the mixed term.
-/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {s : ℝ → Profile k}

theorem entropy (h : Dynamics s) (e : Ends s) {U V M H : ℝ → ℝ} {D : ℝ}
    (hU : ∀ x, HasDerivAt U (M x) x) (hV : ∀ x, HasDerivAt V (M x-H x) x)
    (hUb : Tendsto U atBot (𝓝 0)) (hUt : Tendsto U atTop (𝓝 D))
    (hVb : Tendsto V atBot (𝓝 0)) (hVt : Tendsto V atTop (𝓝 0))
    (hH : ∀ x, 0 ≤ H x)
    (hM : ∀ x, 2*|M x| ≤ H x + C^2*logDensity s x) :
    Integrable H ∧ Integrable M ∧ D = (∫ x, H x) ∧ D = (∫ x, M x) ∧
      D ≤ C^2*(∫ x, logDensity s x) := by
  have hd (x : ℝ) : HasDerivAt (U-V) (H x) x := by
    simpa using (hU x).sub (hV x)
  obtain ⟨hiH,hx⟩ := nonneg_primitive hd hH (hUb.sub hVb) (hUt.sub hVt)
  simp only [sub_zero] at hx
  have hi := (logDensity_integral h e).1.const_mul (C^2)
  have hm : AEStronglyMeasurable M volume := by
    have he : M = deriv U := funext fun x => (hU x).deriv.symm
    rw [he]
    exact (measurable_deriv U).aestronglyMeasurable
  have hiM := (hiH.add hi).mono' hm (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,Pi.add_apply]
    linarith only [hM x,abs_nonneg (M x)])
  have hy := integral_of_hasDerivAt_of_tendsto hU hiM hUb hUt
  rw [sub_zero] at hy
  refine ⟨hiH,hiM,hx.symm,hy.symm,?_⟩
  have hle : ∀ x, 2*M x ≤ (H+(fun t => C^2*logDensity s t)) x := by
    intro x
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)).trans (hM x)
  have hr := integral_mono (hiM.const_mul 2) (hiH.add hi) hle
  rw [integral_add' hiH hi,integral_const_mul,integral_const_mul,hy,hx] at hr
  linarith only [hr]

theorem total_energy {A E : ℝ → ℝ} {D : ℝ}
    (hA : ∀ x, HasDerivAt A (-2*E x) x) (hE : ∀ x, 0 ≤ E x)
    (hAb : Tendsto A atBot (𝓝 1)) (hAt : Tendsto A atTop (𝓝 (Real.exp (-2*D))))
    (hD : D ≤ C^2*(∫ x, logDensity s x)) :
    Integrable E ∧ (∫ x, E x) = (1-Real.exp (-2*D))/2 ∧
    (∫ x, E x) ≤ (1-Real.exp (-2*(C^2*(∫ x, logDensity s x))))/2 := by
  have hd (x : ℝ) : HasDerivAt (fun t => (-1/2)*A t) (E x) x := by
    convert (hA x).const_mul (-1/2) using 1
    ring
  obtain ⟨hi,he⟩ := nonneg_primitive hd hE (hAb.const_mul (-1/2)) (hAt.const_mul (-1/2))
  exact ⟨hi,by linarith only [he],by
    linarith only [he,Real.exp_le_exp.mpr (show -2*(C^2*(∫ x, logDensity s x)) ≤ -2*D by
      linarith only [hD])]⟩

end
end HeunSpectralTrees.Finite.High
