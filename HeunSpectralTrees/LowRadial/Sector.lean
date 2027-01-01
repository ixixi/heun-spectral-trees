module

public import HeunSpectralTrees.LowRadial.Ordered
public import HeunSpectralTrees.Finite.LowExchange

@[expose] public section

/-! # Closed sectors in the logarithmic coordinate -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low
open scoped Real
noncomputable section

variable {k : ℕ}

def lo (Q : Fin (k+1) → ℂ) (m : Fin (k+1)) := (Q m).im

def hi (Q : Fin (k+1) → ℂ) (m : Fin (k+1)) :=
  (Q (m+1)).im + if m = Fin.last k then 2*π else 0

def sector (Q : Fin (k+1) → ℂ) (m : Fin (k+1)) := Icc (lo Q m) (hi Q m)

def bank (Q : Fin (k+1) → ℂ) (m j : Fin (k+1)) (y : ℝ) :=
  (y - (Q j).im + (if m < j then 2*π else 0) - π)/2

def factor (Q : Fin (k+1) → ℂ) (m j : Fin (k+1)) (z : ℂ) :=
  let a := (bank Q m j z.im : ℂ)*I
  exp (a*(-((k:ℂ)⁻¹))) * (exp (-a)*(1-exp (z-Q j)))^(-((k:ℂ)⁻¹))

def eta (Q : Fin (k+1) → ℂ) (m : Fin (k+1)) (z : ℂ) :=
  phase k (-(2*((m.val:ℤ)+1))) * exp (z/(k:ℂ)) * ∏ j, factor Q m j z

def g (Q : Fin (k+1) → ℂ) (m : Fin (k+1)) (x : ℝ) :=
  eta Q m ((x:ℂ)+(lo Q m:ℂ)*I)

def f (Q : Fin (k+1) → ℂ) (m : Fin (k+1)) (x : ℝ) :=
  eta Q (m-1) ((x:ℂ)+(hi Q (m-1):ℂ)*I)

theorem sector_gap (Q : Fin (k+1) → ℂ) (m : Fin (k+1)) :
    hi Q m - lo Q m = gap Q m := by
  unfold hi lo gap
  ring

theorem sector_nonempty {Q : Fin (k+1) → ℂ} (hQ : Good Q) (m : Fin (k+1)) :
    lo Q m ≤ hi Q m := by
  rw [← sub_nonneg,sector_gap]
  exact (hQ.bounds m).1

end
end HeunSpectralTrees.LowRadial
