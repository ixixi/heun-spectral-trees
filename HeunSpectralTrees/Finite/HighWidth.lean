module

public import HeunSpectralTrees.Finite.HighOrigin
public import HeunSpectralTrees.Finite.HighSectorEnds

@[expose] public section

/-! # The moving angular widths and the affine velocity on each sector -/

namespace HeunSpectralTrees.Finite.High.Sectors

open Filter Topology

noncomputable section

variable {k : ℕ} (x : Sectors k) (j : Fin (k+1))

def slope (t : ℝ) := x.b t-x.p t*x.A j t/x.u j t

theorem slope_bounds (t : ℝ) :
    -(x.p t-x.b t) ≤ x.slope j t ∧ x.slope j t ≤ x.b t := by
  have h := x.u_pos j t
  have hp := x.hp t
  have ha := x.hA j t
  have hb : x.p t*x.A j t/x.u j t ≤ x.p t :=
    (div_le_iff₀ h).mpr (mul_le_mul_of_nonneg_left (x.A_lt_u j t).le hp.le)
  unfold slope
  exact ⟨by linarith only [hb],sub_le_self _ (by positivity)⟩

theorem dwidth (t : ℝ) :
    HasDerivAt (Phase.width x j) (-x.slope j t*Phase.width x j t) t := by
  have hk := x.hkR
  have hp := x.hp t
  have hu := x.u_pos j t
  have hd := (x.du j t).fun_div ((x.dp t).const_mul (k:ℝ)) (mul_pos hk hp).ne'
  convert hd using 1
  · rfl
  · unfold slope Phase.width
    field_simp
    ring

theorem width_bot : Tendsto (Phase.width x j) atBot (𝓝 (1/((k:ℝ)+1))) := by
  have hk := x.hkR
  have he : (k:ℝ)*P k = (k:ℝ)+1 := mul_div_cancel₀ _ hk.ne'
  have hn : (k:ℝ)*P k ≠ 0 := by rw [he]; positivity
  rw [← he]
  exact (x.u_bot j).div (x.p_bot.const_mul (k:ℝ)) hn

theorem width_speed (t : ℝ) : Phase.width x j t = x.ρ j t/(∑ i, x.ρ i t) := by
  have hk := x.hkR
  have hs := x.hs t
  unfold Phase.width p meanSpeed u
  rw [mul_div_cancel₀ _ hk.ne',← Finset.sum_div,div_div_div_cancel_right₀ hs.ne']

theorem widths_sum (t : ℝ) : ∑ i, Phase.width x i t = 1 := by
  have h := Finset.sum_pos (s := Finset.univ) (fun i _ => x.hρ i t) Finset.univ_nonempty
  simp_rw [x.width_speed]
  rw [← Finset.sum_div,div_self h.ne']

theorem width_top : Tendsto (Phase.width x j) atTop (𝓝 (x.r j/(∑ i, x.r i))) := by
  have hh := Finset.sum_pos (s := Finset.univ) (fun i _ => x.hr i) Finset.univ_nonempty
  have he : Phase.width x j = fun t => x.ρ j t/(∑ i, x.ρ i t) := funext (x.width_speed j)
  rw [he]
  exact (x.ρ_top j).div (tendsto_finsetSum _ fun i _ => x.ρ_top i) hh.ne'

end
end HeunSpectralTrees.Finite.High.Sectors
