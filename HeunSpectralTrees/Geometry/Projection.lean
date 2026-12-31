module

public import HeunSpectralTrees.Geometry.HalfPlane
public import HeunSpectralTrees.Geometry.AngularLimit
import Mathlib.Tactic.Linarith

/-! # Projections at either endpoint of a ray -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t a d : ℂ} {γ : ℝ → ℂ}

theorem project_norm (a z : ℂ) :
    (a * unitDirection z).re * ‖z‖ = (a*z).re := by
  by_cases hz : z = 0
  · simp [hz]
  rw [show (a * unitDirection z).re * ‖z‖ = (a * unitDirection z * (‖z‖:ℂ)).re by simp [Complex.mul_re], mul_assoc,unitDirection,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

theorem positive_projection {z a : ℂ} (h : 0 < (a * unitDirection z).re) :
    0 < (a*z).re := by
  have hn : z ≠ 0 := by
    intro he
    simp [unitDirection,he] at h
  rw [← project_norm]
  exact mul_pos h (norm_pos_iff.mpr hn)

theorem positive_projection_limit {f : ℝ → ℂ} {L : Filter ℝ}
    (hd : Tendsto (fun s => unitDirection (f s)) L (𝓝 d))
    (hp : 0 < (a*d).re) : ∀ᶠ r in L, 0 < (a*f r).re := by
  have h := (Complex.continuous_re.continuousAt.tendsto.comp (hd.const_mul a)).eventually (lt_mem_nhds hp)
  exact h.mono fun _ hz => positive_projection hz

theorem IsShortestRay.projection_limit (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hp : 0 < (a * terminalDirection γ).re) :
    Tendsto (fun s => (a * γ s).re) atTop atTop := by
  have ht := (hγ.terminal_directions hk hd hQ hm).2.1 0
  simp only [sub_zero] at ht
  have h := (Complex.continuous_re.continuousAt.tendsto.comp (ht.const_mul a)).pos_mul_atTop hp (hγ.escape hk hd hQ hm)
  simpa only [Function.comp_def,project_norm] using h

theorem lower_bound_of_atTop {f : ℝ → ℝ} (hc : Continuous f) (ht : Tendsto f atTop atTop) :
    ∃ c : ℝ, ∀ s ≥ 0, c ≤ f s := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 0))
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (le_max_left (0:ℝ) R)) hc.continuousOn
  refine ⟨min 0 (f x),fun s hs => ?_⟩
  rcases le_total R s with h|h
  · exact (min_le_left _ _).trans (hR _ h)
  · exact (min_le_right _ _).trans (hmin (show s ∈ Icc _ _ from ⟨hs,h.trans (le_max_right _ _)⟩))

end HeunSpectralTrees.Geometry
