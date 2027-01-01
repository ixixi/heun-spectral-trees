module

public import HeunSpectralTrees.Velocity.Normalize
public import HeunSpectralTrees.Velocity.LogLift

@[expose] public section

/-! # The normalized logarithm on the cylinder and its energy identities -/

namespace HeunSpectralTrees.Velocity
open Complex Real Set Filter Topology Finite.High MeasureTheory
noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l}
variable {u : Transported v} {c : ℂ}

/-- Real and imaginary displacements assembled into a single periodic logarithm. -/
def displacement {V : ℝ → ℝ → ℝ} (d : LogBand V) (t y : ℝ) := (d.f t y:ℂ)+(d.g t y:ℂ)*I

theorem normalized_logBand (hn : ∀ t y, u.G t y ≠ 0) (h₀ : u.End atBot 1)
    (h : u.End atTop c) (hc : c ≠ 0) :
    ∃ (d : LogBand v.v) (K : ℂ), d.D = -Real.log ‖c‖ ∧ Complex.exp K = c ∧
      (∀ t y, Complex.exp (-displacement d t y - (y:ℂ)*I) = u.G t y) ∧
      (∀ t, Function.Periodic (displacement d t) (2*π)) ∧
      TendstoUniformlyOn (fun t w => displacement d t (2*π*w)) 0 atBot (Icc 0 1) ∧
      TendstoUniformlyOn (fun t w => displacement d t (2*π*w)) (fun _ => -K) atTop (Icc 0 1) ∧
      ∀ t y, ‖u.G t y‖ = Real.exp (-d.f t y) := by
  obtain ⟨a⟩ := branch_exists u hn
  obtain ⟨b,hb⟩ := normalized_branch a h₀
  obtain ⟨K,hK,hc'⟩ := limit_log b (Or.inl rfl) h hc
  refine ⟨liftedLog h₀ h hc b,K,rfl,hK,?_⟩
  have e : displacement (liftedLog h₀ h hc b) = disp b := by
    funext t y
    exact re_add_im _
  rw [e]
  refine ⟨?_,disp_periodic b h₀,hb,hc',disp_norm b⟩
  intro t y
  unfold disp
  rw [show -(-b.W t y - (y:ℂ)*I) - (y:ℂ)*I = b.W t y by ring,b.eq]

theorem integrated (v : Trace x j l) (h : LogBand v.v) :
    Integrable (energy h.a h.b) ∧ Integrable (cross v.v h.a) ∧
    h.D = (∫ t, energy h.a h.b t) ∧ h.D = (∫ t, cross v.v h.a t) ∧
    h.D ≤ Finite.High.C^2*(∫ t, logDensity x.mass.profile t) := by
  let d := logData x v h
  refine entropy x.mass.dynamics x.mass.ends d.dU d.dV d.Ub d.Ut d.Vb d.Vt d.H_nonneg ?_
  intro t
  apply (d.mixed t).trans
  unfold Profile.sigma logDensity
  change _ ≤ d.H t + _
  exact le_of_eq (by ring)

end
end HeunSpectralTrees.Velocity
