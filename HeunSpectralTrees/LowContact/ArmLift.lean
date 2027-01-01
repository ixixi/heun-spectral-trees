module

public import HeunSpectralTrees.LowContact.VariableTips
public import HeunSpectralTrees.LowRadial.Safety

@[expose] public section

/-! # The lifted star of moving arcs and its weighted moments -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial


variable {k : ℕ} {X : ℝ → Fin (k+1) → ℂ} {arms : ℝ → Fin (k+1) → Arm}
  {V Y : ℝ → Fin (k+1) → ℝ → ℂ} {t : ℝ} {j : Fin (k+1)}

structure LiftedStar (X : ℝ → Fin (k+1) → ℂ) (arms : ℝ → Fin (k+1) → Arm)
    (V Y : ℝ → Fin (k+1) → ℝ → ℂ) : Prop where
  cont : ∀ j, ContinuousOn (fun p : ℝ × ℝ => (arms p.1 j).curve p.2) (unit ×ˢ unit)
  lift : ∀ j, ContinuousOn (fun p : ℝ × ℝ => Y p.1 j p.2) (unit ×ˢ core)
  start : ∀ t ∈ unit, ∀ j, (arms t j).curve 0 = 0
  finish : ∀ t ∈ unit, ∀ j, (arms t j).curve 1 = X t j
  deriv : ∀ t ∈ unit, ∀ j, ∀ s ∈ core, HasDerivAt (arms t j).curve (V t j s) s
  sheet : ∀ t ∈ unit, ∀ j, ∀ s ∈ core, Y t j s ^ k = ratio (X t) ((arms t j).curve s)
  nonzero : ∀ t ∈ unit, ∀ j, ∀ s ∈ core, Y t j s ≠ 0
  weight : ∀ t ∈ unit, ∀ j, ∀ s ∈ core, (arms t j).weight s = V t j s * Y t j s

def lifted (arm : Arm) (v y : ℝ → ℂ) : Arc :=
  ⟨arm.curve,v,fun s => if s ∈ core then y s else 0⟩

theorem lifted_flow (h : LiftedStar X arms V Y) (ht : t ∈ unit) (j : Fin (k+1)) :
    Admissible k (ratio (X t)) (X t j) (lifted (arms t j) (V t j) (Y t j)) := by
  refine ⟨(arms t j).continuous,h.start _ ht j,h.finish _ ht j,by simp [lifted,core],
    by simp [lifted,core],?_,h.deriv _ ht j,?_,?_,?_⟩
  · have hy : ContinuousOn (Y t j) core := (h.lift j).comp
      (f := fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs => ⟨ht,hs⟩)
    exact hy.congr fun _ hs => ite_eq_left hs
  · intro s hs
    simpa only [lifted,ite_eq_left hs] using h.sheet t ht j s hs
  · intro s hs
    simpa only [lifted,ite_eq_left hs] using h.nonzero t ht j s hs
  · apply (arms t j).integrable.congr_fun _ measurableSet_Ioo
    intro s hs
    exact (h.weight t ht j s hs).trans (by simp only [lifted,ite_eq_left hs])

theorem lifted_value (h : LiftedStar X arms V Y) (ht : t ∈ unit) (j : Fin (k+1)) (n : ℕ) :
    (lifted (arms t j) (V t j) (Y t j)).value n = (arms t j).moment n := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [Arc.density,lifted,ite_eq_left hs,h.weight _ ht j _ hs]

end HeunSpectralTrees.LowContact.Motion
