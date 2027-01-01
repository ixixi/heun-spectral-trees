module

public import HeunSpectralTrees.Finite.LowAxis
public import HeunSpectralTrees.LowRadial.Pullback
public import HeunSpectralTrees.LowRadial.Continuity
public import HeunSpectralTrees.LowRadial.Conclusion

@[expose] public section

/-! # Angular signs for the actual ordered radial integrals -/

namespace HeunSpectralTrees.LowRadial
open Set HeunSpectralTrees.Finite HeunSpectralTrees.Finite.Low
noncomputable section

variable {k : ℕ}

theorem period_crossings (hk : 1 < k) :
    CrossingFormula (k := k) periods := by
  intro Q hQ s b o hb hr ho hs
  have ha := axis_data hk _ (lineX_inj hQ hr) (lineX_nonzero _ _ _)
  refine ⟨positiveWeights Q s o,negativeWeights Q s o,scale Q s,
    fun i _ => positiveWeights_pos hs ha i,fun i _ => negativeWeights_pos hs ha i,
    axis_weight_identity ho hs ha,scale_ne _ _,?_⟩
  intro p
  by_cases h : p.val < o.m
  · exact plus_formula hQ ho hs hb hr ha h
  exact minus_formula hQ ho hs hb hr ha h

theorem radial_clockwise (hk : k = 3 ∨ k = 4)
    (ha : ∀ Q : Fin (k+1) → ℂ, Good Q → ClosedArea (periods Q))
    (Q : Fin (k+1) → ℂ) (hQ : Good Q) : Clockwise (periods Q) :=
  angular_actual hk (periods_continuous (by omega)) (smooth_periods (by omega)) ha
    (period_crossings (by omega)) Q hQ

theorem exchange_clockwise (hk : k = 4)
    (ha : ∀ Q : Fin (k+1) → ℂ, Good Q → ClosedArea (periods Q))
    (Q : Fin (k+1) → ℂ) (hQ : Good Q) (f : Bool) (i : Fin (k+1)) :
    Clockwise (moveAt f i (periods Q)) :=
  angular_exchanged hk (periods_continuous (by omega)) (smooth_periods (by omega)) ha
    (period_crossings (by omega)) Q hQ f i

end
end HeunSpectralTrees.LowRadial
