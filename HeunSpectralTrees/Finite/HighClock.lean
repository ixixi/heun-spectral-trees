module

public import HeunSpectralTrees.Finite.HighOffset

@[expose] public section

/-! # Normalizing time on every sector simultaneously -/

namespace HeunSpectralTrees.Finite.High.Sectors

open Real Filter Topology

noncomputable section

variable {k : ℕ} (x : Sectors k)

def clock : Sectors k where
  hk := x.hk
  s t := x.s (t+x.shift)
  r := x.r
  ρ j t := x.ρ j (t+x.shift)
  hs _ := x.hs _
  hρ _ _ := x.hρ _ _
  hρ' _ _ := x.hρ' _ _
  ds t := by
    have h := (x.ds (t+x.shift)).comp t ((hasDerivAt_id' t).add_const x.shift)
    rw [mul_one] at h
    exact h
  dρ j t := by
    have h := (x.dρ j (t+x.shift)).comp t ((hasDerivAt_id' t).add_const x.shift)
    rw [mul_one] at h
    exact h
  sBot := x.sBot.comp (tendsto_atBot_add_const_right _ x.shift tendsto_id)
  sTop := x.sTop.comp (tendsto_atTop_add_const_right _ x.shift tendsto_id)
  ρBot j := (x.ρBot j).comp (tendsto_atBot_add_const_right _ x.shift tendsto_id)

theorem clock_offset (t : ℝ) : x.clock.offset t = x.offset (t+x.shift)-x.shift := by
  change t-log (x.s (t+x.shift))/P k = _
  unfold offset
  ring

theorem clock_error (t : ℝ) : 0 ≤ x.clock.offset t ∧
    x.clock.offset t ≤ x.clock.s t^k*x.K/(P k*(k:ℝ)) := by
  rw [x.clock_offset]
  exact x.offset_error _

theorem clock_bot : Tendsto (fun t => t-log (x.clock.s t)/P k) atBot (𝓝 0) := by
  change Tendsto x.clock.offset _ _
  have h := (x.offset_bot.comp
    (tendsto_atBot_add_const_right _ x.shift (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot))
      ).sub_const x.shift
  rw [sub_self] at h
  exact h.congr' (Eventually.of_forall fun t => (x.clock_offset t).symm)

end
end HeunSpectralTrees.Finite.High.Sectors
