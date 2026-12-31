module
public import HeunSpectralTrees.LowContact.Inset
public import HeunSpectralTrees.LowContact.Kernel
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith

/-! # Integrating a primitive along an inset edge -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set Metric MeasureTheory Filter
open scoped Topology

def edgeForm (f : ℂ → ℂ) (w p q : ℂ) (r t : ℝ) :=
  (inside w r q-inside w r p) * f (inside w r (side p q t))

variable {s : Set ℂ} {w p q : ℂ} {r : ℝ} {f F : ℂ → ℂ}

theorem primitive (hs : Convex ℝ s) (hf : DifferentiableOn ℂ f (interior s)) :
    ∃ F, ∀ z ∈ interior s, HasDerivAt F (f z) z := by
  obtain ⟨F,hF⟩ := hs.interior.exists_forall_hasDerivWithinAt hf
  exact ⟨F,fun z hz => (hF z hz).hasDerivAt (isOpen_interior.mem_nhds hz)⟩

theorem continuous_edge (hs : Convex ℝ s) (hw : w ∈ interior s) (hp : p ∈ s) (hq : q ∈ s)
    (hf : DifferentiableOn ℂ f (interior s)) (hr : r ∈ Ioc (0:ℝ) (1/2)) :
    ContinuousOn (edgeForm f w p q r) (Icc 0 1) := by
  exact continuousOn_const.mul (hf.continuousOn.comp
    (f := fun t : ℝ => inside w r (side p q t)) (by unfold inside side;fun_prop)
    (fun _ ht => inside_mem hs hw (side_mem hs hp hq ht) hr.1 (by linarith [hr.2])))

theorem integral_edge (hs : Convex ℝ s) (hw : w ∈ interior s) (hp : p ∈ s) (hq : q ∈ s)
    (hf : DifferentiableOn ℂ f (interior s)) (hr : r ∈ Ioc (0:ℝ) (1/2))
    (hF : ∀ z ∈ interior s, HasDerivAt F (f z) z) :
    (∫ t, edgeForm f w p q r t ∂pieceMeasure) = F (inside w r q)-F (inside w r p) := by
  let g := fun t : ℝ => F (side (inside w r p) (inside w r q) t)
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt g (edgeForm f w p q r t) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    let a := inside w r p
    let b := inside w r q
    have ht' : side a b t ∈ interior s := by
      unfold a b
      rw [side_inset]
      exact inside_mem hs hw (side_mem hs hp hq ht) hr.1 (by linarith [hr.2])
    have hb : HasDerivAt (fun z : ℂ => a+z*(b-a)) (b-a) (t:ℂ) := by
      simpa using (((hasDerivAt_id' (t:ℂ)).mul_const (b-a)).const_add a)
    have h := ((hF _ ht').comp (t:ℂ) hb).comp_ofReal
    rw [edgeForm,← side_inset,mul_comm]
    exact h
  have hi : IntervalIntegrable (edgeForm f w p q r) volume 0 1 :=
    (continuous_edge hs hw hp hq hf hr).intervalIntegrable_of_Icc zero_le_one
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at he
  simpa [pieceMeasure,g,side] using he

end HeunSpectralTrees.LowContact
