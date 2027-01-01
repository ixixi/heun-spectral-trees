module

public import HeunSpectralTrees.Finite.LowSectorAngles
public import HeunSpectralTrees.LowContact.StrictForm

@[expose] public section

/-! # Branch values of the rational factors in the normalized frame -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion LowContact.Motion.Broken Set MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

def bearing (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) : ℝ :=
  let w := width b i q
  ![-(w 2+w 1+w 0),-(w 2+w 1),-w 2,0,w 3] j

def stock (b : Bool) (i : Label) (q : ListOfLogs) (j l : Label) (t : ℝ) :=
  view b (sheet q (index b i j) (index b i l) t)

def body (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) (t : ℝ) :=
  site b i q j * liftPow ((t:ℂ)*site b i q j) (bearing b i q j) (4:ℝ)⁻¹ *
    ∏ l, stock b i q j l t

def value (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) :=
  ∫ t in core, body b i q j t

variable {b : Bool} {i j l : Label} {q : ListOfLogs} {t : ℝ}

theorem site_ratio : site b i q j / site b i q l =
    view b (tips q (index b i j) / tips q (index b i l)) := by
  rw [site,site,← map_div₀,div_div_div_cancel_right₀ (tips_ne q _)]

theorem stock_argument :
    view b (LowRadial.side q (index b i j) (index b i l) t) =
      1-(t:ℂ)*site b i q j / site b i q l := by
  rw [mul_div_assoc,site_ratio,LowRadial.side,Complex.exp_sub,map_sub,map_one,map_mul,view_real]
  rfl

end
end HeunSpectralTrees.Finite.Low.Five
