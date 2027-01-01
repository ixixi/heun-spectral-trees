module

public import HeunSpectralTrees.Finite.HighClock

@[expose] public section

/-! # Identifying the real strip formula in the normalized logarithmic coordinate -/

namespace HeunSpectralTrees.Finite.High

open Real Filter Topology

noncomputable section

theorem Strip.speed_eq {k : ℕ} (hk : 0 < k) (r t : ℝ) :
    speed k r t = r*(1+exp (-(k:ℝ)*t))^(-(1:ℝ)/k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h : 1+exp (-(k:ℝ)*t) = (1+exp (k*t))/exp (k*t) := by
    rw [neg_mul,exp_neg,add_div,div_self (exp_pos _).ne',one_div,add_comm]
  rw [speed,rpow_def_of_pos (by positivity),h,
    log_div (by positivity) (exp_pos _).ne',log_exp,potential]
  congr 2
  field_simp
  ring

namespace Radii

open Strip

variable {k : ℕ} (x : Radii k)

def sectorChi (j : Fin (k+1)) (t : ℝ) :=
  chi x.hk0 (x.hr j) (x.logS (t+x.sectors.shift))

theorem sectorChi_length (j : Fin (k+1)) (t : ℝ) :
    arclength k (x.r j) (x.sectorChi j t) = x.sectors.clock.s t :=
  length_chi x.hk0 (x.hr j) _

theorem sectorChi_speed (j : Fin (k+1)) (t : ℝ) :
    x.sectors.clock.ρ j t = x.r j*(1+exp (-(k:ℝ)*x.sectorChi j t))^(-(1:ℝ)/k) :=
  speed_eq x.hk0 (x.r j) _

theorem sectorChi_deriv (j : Fin (k+1)) (t : ℝ) :
    HasDerivAt (x.sectorChi j)
      (x.sectors.clock.s t*x.sectors.clock.p t/x.sectors.clock.ρ j t) t := by
  have h := (x.dlogS (t+x.sectors.shift)).comp t ((hasDerivAt_id' t).add_const x.sectors.shift)
  rw [mul_one] at h
  rw [mul_div_right_comm]
  exact (dchi x.hk0 (x.hr j) _).comp t h

end Radii
end
end HeunSpectralTrees.Finite.High
