module

public import HeunSpectralTrees.Finite.HighInverse
public import HeunSpectralTrees.Finite.HighScale

@[expose] public section

/-! # Constructing all sector profiles from arbitrary positive radii -/

namespace HeunSpectralTrees.Finite.High

open Real Filter Topology

noncomputable section

structure Radii (k : ℕ) where
  hk : 5 ≤ k
  r : Fin (k+1) → ℝ
  hr : ∀ i, 0 < r i

namespace Radii

open Strip

variable {k : ℕ} (x : Radii k)

include x in
theorem hk0 : 0 < k := lt_of_lt_of_le (by decide : (0:ℕ) < 5) x.hk

include x in
theorem hkR : (0:ℝ) < k := by exact_mod_cast x.hk0

def v (y : ℝ) := (∑ i, radial x.hk0 (x.hr i) y/exp y)/(k:ℝ)

theorem positive (y : ℝ) : 0 < x.v y :=
  div_pos (Finset.sum_pos (fun i _ => div_pos (radial_pos x.hk0 (x.hr i) y)
    (exp_pos y)) Finset.univ_nonempty) x.hkR

theorem bounded (y : ℝ) : x.v y ≤ P k := by
  apply div_le_div_of_nonneg_right _ x.hkR.le
  calc
    _ ≤ ∑ _ : Fin (k+1), (1:ℝ) := Finset.sum_le_sum fun i _ =>
      (div_le_one (exp_pos y)).mpr (radial_le x.hk0 (x.hr i) y)
    _ = _ := by simp

theorem continuous : Continuous x.v := by
  have hc (i : Fin (k+1)) : Continuous (radial x.hk0 (x.hr i)) :=
    continuous_iff_continuousAt.mpr fun y => (dradial x.hk0 (x.hr i) y).continuousAt
  unfold v
  exact (continuous_finsetSum _ (fun i _ =>
    (hc i).div continuous_exp (fun _ => (exp_pos _).ne'))).div_const _

def scale : Scale := ⟨x.v,P k,x.positive,x.bounded,x.continuous⟩

def logS (t : ℝ) := x.scale.iso.symm t

def s (t : ℝ) := exp (x.logS t)

def ρ (i : Fin (k+1)) (t : ℝ) := radial x.hk0 (x.hr i) (x.logS t)

theorem dlogS (t : ℝ) : HasDerivAt x.logS (meanSpeed x.s x.ρ t) t := x.scale.inverse t

theorem ds (t : ℝ) : HasDerivAt x.s (x.s t*meanSpeed x.s x.ρ t) t := (x.dlogS t).exp

theorem dρ (i : Fin (k+1)) (t : ℝ) :
    HasDerivAt (x.ρ i) ((1-(x.ρ i t/x.r i)^k)*(x.s t*meanSpeed x.s x.ρ t)) t := by
  rw [← mul_assoc]
  exact (dradial x.hk0 (x.hr i) (x.logS t)).comp t (x.dlogS t)

theorem logS_bot : Tendsto x.logS atBot atBot := x.scale.iso.symm.tendsto_atBot

theorem logS_top : Tendsto x.logS atTop atTop := x.scale.iso.symm.tendsto_atTop

def sectors : Sectors k where
  hk := x.hk
  s := x.s
  r := x.r
  ρ := x.ρ
  hs _ := exp_pos _
  hρ i _ := radial_pos _ (x.hr i) _
  hρ' i _ := radial_lt _ (x.hr i) _
  ds := x.ds
  dρ := x.dρ
  sBot := tendsto_exp_atBot.comp x.logS_bot
  sTop := tendsto_exp_atTop.comp x.logS_top
  ρBot i := (radial_bot x.hk0 (x.hr i)).comp x.logS_bot

def ofLengths (hk : 5 ≤ k) (ℓ : Fin (k+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j) : Radii k where
  hk := hk
  r i := ℓ i*sin (π/k)/(π/k)
  hr i := by
    have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have ha : 0 < π/k := by positivity
    exact div_pos (mul_pos (hℓ i) (sin_pos_of_pos_of_lt_pi ha (div_lt_self pi_pos hk'))) ha

end Radii
end
end HeunSpectralTrees.Finite.High
