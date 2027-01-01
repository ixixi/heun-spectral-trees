module

public import HeunSpectralTrees.LowRadial.Exterior

@[expose] public section

/-! # Uniform decay on the two ends of the logarithmic sector -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory
noncomputable section

variable {k : ℕ}

theorem eta_top (hk : 1 < k) (Q : Fin (k+1) → ℂ) (m : Fin (k+1)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ y ∈ sector Q m, ‖eta Q m ((x:ℂ)+(y:ℂ)*I)‖ ≤ ε := by
  obtain ⟨A,_,hA⟩ := width Q
  have h : Tendsto (fun x : ℝ => topConst k A * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (topConst k A)
  filter_upwards [eventually_ge_atTop (A+1),h.eventually (gt_mem_nhds he)] with x hx hu
  exact fun y _ => (eta_right hk hA m y hx).trans (le_of_lt hu)

theorem eta_bot (hk : 1 < k) (Q : Fin (k+1) → ℂ) (m : Fin (k+1)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atBot, ∀ y ∈ sector Q m, ‖eta Q m ((x:ℂ)+(y:ℂ)*I)‖ ≤ ε := by
  obtain ⟨A,_,hA⟩ := width Q
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm : Tendsto (fun x : ℝ => (k:ℝ)⁻¹*x) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos (inv_pos.mpr hp)).mpr tendsto_id
  have h : Tendsto (fun x : ℝ => Real.exp ((k:ℝ)⁻¹*x) * leftConst k) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hm).mul_const (leftConst k)
  filter_upwards [eventually_le_atBot (-(A+1)),h.eventually (gt_mem_nhds he)] with x hx hu
  exact fun y _ => (eta_left hA m y hx).trans (le_of_lt hu)

end
end HeunSpectralTrees.LowRadial
