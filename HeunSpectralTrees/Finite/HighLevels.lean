module

public import HeunSpectralTrees.Finite.HighEntropy
public import HeunSpectralTrees.Finite.HighFlow
public import HeunSpectralTrees.Finite.HighTail

@[expose] public section

/-! # Consequences of the mode and log identities on the whole cylinder -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {s : ℝ → Profile k}

/-- Scalar identities to be obtained by angular integration. -/
structure LogData (s : ℝ → Profile k) where
  U : ℝ → ℝ
  V : ℝ → ℝ
  H : ℝ → ℝ
  M : ℝ → ℝ
  D : ℝ
  dU : ∀ x, HasDerivAt U (M x) x
  dV : ∀ x, HasDerivAt V (M x-H x) x
  Ub : Tendsto U atBot (𝓝 0)
  Ut : Tendsto U atTop (𝓝 D)
  Vb : Tendsto V atBot (𝓝 0)
  Vt : Tendsto V atTop (𝓝 0)
  H_nonneg : ∀ x, 0 ≤ H x
  mixed : ∀ x, 2*|M x| ≤ H x + (s x).sigma^2

theorem LogData.upper (u : LogData s) (h : Dynamics s) (e : Ends s) :
    u.D ≤ C^2*(∫ x, logDensity s x) := by
  have hσ : ∀ x, 2*|u.M x| ≤ u.H x + C^2*logDensity s x := by
    intro x
    refine (u.mixed x).trans (le_of_eq ?_)
    unfold Profile.sigma logDensity
    ring
  exact (entropy h e u.dU u.dV u.Ub u.Ut u.Vb u.Vt u.H_nonneg hσ).2.2.2.2

structure Levels (s : ℝ → Profile k) where
  log : LogData s
  A : ℝ → ℝ
  E : ℝ → ℝ
  m : ℝ → ℂ
  v₀ : ℝ → ℝ
  res : ℝ → ℂ
  mEnd : ℂ
  E_nonneg : ∀ x, 0 ≤ E x
  dA : ∀ x, HasDerivAt A (-2*E x) x
  Ab : Tendsto A atBot (𝓝 1)
  At : Tendsto A atTop (𝓝 (Real.exp (-2*log.D)))
  mb : Tendsto m atBot (𝓝 1)
  mt : Tendsto m atTop (𝓝 mEnd)
  m_sq : ∀ x, ‖m x‖^2 ≤ A x+E x/2
  dm : ∀ x, HasDerivAt m (-Complex.I*(v₀ x:ℂ)*m x+res x) x
  res_le : ∀ x, ‖res x‖ ≤ (s x).sigma*Real.sqrt (E x)

namespace Levels

variable (u : Levels s)

theorem anti : Antitone u.A :=
  antitone_of_hasDerivAt_nonpos u.dA fun x => mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) (u.E_nonneg x)

theorem area_pos (a : ℝ) : 0 < u.A a :=
  (Real.exp_pos _).trans_le (le_of_tendsto u.At
    ((eventually_ge_atTop a).mono fun _ h => u.anti h))

theorem area_le (a : ℝ) : u.A a ≤ 1 :=
  ge_of_tendsto u.Ab ((eventually_le_atBot a).mono fun _ h => u.anti h)

theorem measurable_A : Measurable u.A :=
  (continuous_iff_continuousAt.mpr fun t => (u.dA t).continuousAt).measurable

theorem measurable_E : Measurable u.E := by
  have he : u.E = (fun t => -deriv u.A t/2) := by
    funext t
    rw [(u.dA t).deriv]
    ring
  rw [he]
  exact (measurable_deriv _).neg.div_const _

theorem total (h : Dynamics s) (e : Ends s) :
    Integrable u.E ∧ (∫ x, u.E x) ≤ (1-Real.exp (-2*(C^2*(∫ x, logDensity s x))))/2 :=
  let h₁ := total_energy u.dA u.E_nonneg u.Ab u.At (u.log.upper h e)
  ⟨h₁.1,h₁.2.2⟩

end Levels
end
end HeunSpectralTrees.Finite.High
