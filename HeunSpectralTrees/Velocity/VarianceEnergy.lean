module

public import HeunSpectralTrees.Velocity.TrueVariance

@[expose] public section

/-! # Logarithmic displacement bounded by integrated velocity variance -/

namespace HeunSpectralTrees.Velocity
open Real Set Filter Topology Finite.High MeasureTheory
noncomputable section

variable {k : ℕ} (x : Sectors k) (e : Equiv.Perm (Fin (k+1)))

theorem variance_limit :
    Integrable (varianceAt x e) ∧
    (∫ t, varianceAt x e t) ≤ C^2*(∫ t, logDensity x.mass.profile t) := by
  have hi := (logDensity_integral x.mass.dynamics x.mass.ends).1.const_mul (C^2)
  have hm (t : ℝ) : varianceAt x e t ≤ C^2 * logDensity x.mass.profile t := by
    apply (bounds x (orderedTrace x e) t).2.trans
    unfold Profile.sigma logDensity
    exact le_of_eq (by ring)
  have hv := hi.mono' (variance_cont x e).aestronglyMeasurable (ae_of_all _ fun t => by
    have hp : 0 ≤ varianceAt x e t :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg hp]
    exact hm t)
  exact ⟨hv,(integral_mono hv hi hm).trans_eq (integral_const_mul ..)⟩

theorem exact_variance_bound (d : LogBand (velocity x e)) :
    d.D ≤ ∫ t, varianceAt x e t := by
  obtain ⟨hiH,hiM,hH,hM,_⟩ := integrated (orderedTrace x e) d
  have hi := (variance_limit x e).1
  have hle (t : ℝ) : 2*cross (velocity x e) d.a t ≤ (energy d.a d.b + varianceAt x e) t :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (show (0:ℝ) ≤ 2 by norm_num)).trans
      (mixed d.hf d.hg (velocity_transport x e t).cont (Phase.velocityMean (velocity x e t)))
  have hr := integral_mono (hiM.const_mul 2) (hiH.add hi) hle
  rw [integral_add' hiH hi,integral_const_mul,← hM,← hH] at hr
  linarith only [hr]

theorem cylinder_variance (l : Fin (k+1)) {u : Transported (trace x l)}
    (hn : ∀ t y, u.G t y ≠ 0) (h₀ : u.End atBot 1) {c : ℂ} (h : u.End atTop c) (hc : c ≠ 0) :
    ∃ d : LogBand (trace x l).v, d.D = -Real.log ‖c‖ ∧
      Integrable (energy d.a d.b) ∧ Integrable (centeredCross (trace x l).v d.a) ∧
      Integrable (varianceAt x (order l)) ∧ d.D = (∫ t, energy d.a d.b t) ∧
      d.D = (∫ t, centeredCross (trace x l).v d.a t) ∧ d.D ≤ (∫ t, varianceAt x (order l) t) ∧
      (∫ t, varianceAt x (order l) t) ≤ C^2 * (∫ t, logDensity x.mass.profile t) := by
  obtain ⟨d,hD,h₁,h₂,h₃,h₄,_⟩ := cylinder_energy hn h₀ h hc
  obtain ⟨hi,he⟩ := variance_limit x (order l)
  exact ⟨d,hD,h₁,h₂,hi,h₃,h₄,exact_variance_bound x (order l) d,he⟩

end
end HeunSpectralTrees.Velocity
