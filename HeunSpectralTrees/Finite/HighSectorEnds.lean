module

public import HeunSpectralTrees.Finite.HighSector

@[expose] public section

/-! # The limiting sector speed -/

namespace HeunSpectralTrees.Finite.High.Sectors

open Filter Topology

noncomputable section

variable {k : ℕ} (x : Sectors k) (j : Fin (k+1))

theorem A_top : Tendsto (x.A j) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (x.u_top j)
    (fun t => (x.hA j t).le) (fun t => (x.A_lt_u j t).le)

theorem speed_le (t : ℝ) : x.ρ j t/x.r j ≤ 1 :=
  (div_le_one (x.hr j)).mpr (x.hρ' j t).le

theorem speed_lower (t : ℝ) : 1-x.A j t ≤ x.ρ j t/x.r j := by
  have hz := div_pos (x.hρ j t) (x.hr j)
  rw [A,sub_sub_cancel]
  simpa only [pow_one] using pow_le_pow_of_le_one hz.le (x.speed_le j t)
    (show 1 ≤ k from x.hk0)

theorem speed_top : Tendsto (fun t => x.ρ j t/x.r j) atTop (𝓝 1) := by
  have he : Tendsto (fun t => 1-x.A j t) atTop (𝓝 1) := by
    simpa using (x.A_top j).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds
    (x.speed_lower j) (x.speed_le j)

theorem ρ_top : Tendsto (x.ρ j) atTop (𝓝 (x.r j)) := by
  simpa [div_mul_cancel₀ _ (x.hr j).ne'] using (x.speed_top j).mul_const (x.r j)

end
end HeunSpectralTrees.Finite.High.Sectors
