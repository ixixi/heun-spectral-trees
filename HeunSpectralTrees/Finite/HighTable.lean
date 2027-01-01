module

public import HeunSpectralTrees.Finite.HighTarget
public import HeunSpectralTrees.Finite.HighTangent
public import HeunSpectralTrees.Finite.HighPrimitive
public import HeunSpectralTrees.Spatial.Price

@[expose] public section

/-! # Rational quantities before and after rounding in the final table -/

namespace HeunSpectralTrees.Finite.High

noncomputable section

def lambdaLo : ℝ := 71194418633240327025337698176197/152233332395553588867187500000000
def lambdaHi : ℝ := 75940713208789778307498067261666027/162382221221923828125000000000000000

set_option maxHeartbeats 1000000 in
theorem expPartials_exact : expPartial 15 = lambdaLo ∧ expPartial 16 = lambdaHi := by
  norm_num [expPartial,lambdaLo,lambdaHi,Finset.sum_range_succ,Nat.factorial]

def errorUpper (r : Fin 6) : ℝ :=
  let c := constants r
  let p := P c.first
  c.f₁ p+c.f₂ p + (c.d:ℝ)/1000 + B*(1/2-88/100*lambdaLo) +
    4/27*(B*C^2*lambdaHi)*p + Spatial.rowPrice r

structure Report where
  space : ℕ
  error : ℕ
  target : ℕ
  gap : ℕ

def report : Fin 6 → Report
  | 0 => ⟨392842,4932165,4961936,29771⟩
  | 1 => ⟨422431,5091663,5290931,199269⟩
  | 2 => ⟨459001,5289059,5668318,379259⟩
  | 3 => ⟨501756,5580764,5931695,350932⟩
  | 4 => ⟨565365,5532697,6106213,573516⟩
  | 5 => ⟨920000,6041229,6235861,194633⟩

def roundedUp (x : ℝ) (n : ℕ) : Prop :=
  ((n:ℝ)-1)/1000000 < x ∧ x ≤ (n:ℝ)/1000000

def roundedDown (x : ℝ) (n : ℕ) : Prop :=
  (n:ℝ)/1000000 ≤ x ∧ x < ((n:ℝ)+1)/1000000

def TableEntry (r : Fin 6) : Prop :=
  let t := targetLower (constants r).first
  roundedUp (Spatial.rowPrice r) (report r).space ∧
  roundedUp (errorUpper r) (report r).error ∧
  roundedDown t (report r).target ∧
  roundedDown (t-errorUpper r) (report r).gap ∧
  (2:ℝ)/100 < ((report r).gap:ℝ)/1000000

set_option maxHeartbeats 2500000 in
theorem table_entries (r : Fin 6) : TableEntry r := by
  obtain ⟨r,hr⟩ := r
  interval_cases r <;>
    norm_num [TableEntry,roundedUp,roundedDown,report,errorUpper,constants,
      Coefficients.f₁,Coefficients.f₂,quadratic,P,Spatial.rowPrice,B,C,lambdaLo,lambdaHi,
      targetLower,piLower,piUpper,sincLower,argumentUpper]

end
end HeunSpectralTrees.Finite.High
