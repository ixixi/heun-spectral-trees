module

public import HeunSpectralTrees.Finite.LowEquations

@[expose] public section

/-! # Identification with the period on each clear radius -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion LowContact.Motion.Broken Set Complex MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

variable {b : Bool} {i : Label} {q : ListOfLogs}

def Clear (Q P : ℂ) := Separate Q P ∨ ‖Q‖ ≤ ‖P‖

theorem permute_prod (f : Label → ℂ) (a c d e r : Label)
    (h : Function.Injective (![a,c,d,e,r] : Label → Label)) :
    ∏ j, f j = f a*f c*f d*f e*f r := by
  let σ := Equiv.ofBijective _ (_root_.Finite.injective_iff_bijective.mp h)
  rw [← Equiv.prod_comp σ f]
  rw [show (Finset.univ : Finset Label) = {0,1,2,3,4} from by decide +kernel]
  simp only [Finset.prod_insert (by decide : (0 : Label) ∉ ({1,2,3,4} : Finset Label)),
    Finset.prod_insert (by decide : (1 : Label) ∉ ({2,3,4} : Finset Label)),
    Finset.prod_insert (by decide : (2 : Label) ∉ ({3,4} : Finset Label)),
    Finset.prod_insert (by decide : (3 : Label) ∉ ({4} : Finset Label)),
    Finset.prod_singleton,mul_assoc]
  rfl

theorem value_clear (hg : Good q) (a c d e r : Label)
    (h : Function.Injective (![a,c,d,e,r] : Label → Label))
    (hc : Clear (site b i q a) (site b i q c))
    (hd : Clear (site b i q a) (site b i q d))
    (he : Clear (site b i q a) (site b i q e))
    (hr : Clear (site b i q a) (site b i q r)) :
    value b i q a = ∫ t, fourDensity (site b i q a) (bearing b i q a) (site b i q c)
      (site b i q d) (site b i q e) (site b i q r) t ∂pieceMeasure := by
  unfold value pieceMeasure
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro t ht
  rw [body,permute_prod _ a c d e r h,stock_clear hg ht (Or.inr le_rfl),
    stock_clear hg ht hc,stock_clear hg ht hd,stock_clear hg ht he,stock_clear hg ht hr,
    mul_div_cancel_right₀ _ (site_ne b i q a),fourDensity]
  simp only [mul_assoc]

theorem separated {P Q : ℂ} {x y : ℝ} (hp : Phase P x) (hq : Phase Q y)
    (h : -2 < x-y) (h' : x-y < 2) (hn : x ≠ y) : Clear P Q :=
  Or.inl (hp.separate hq h h' hn)

end
end HeunSpectralTrees.Finite.Low.Five
