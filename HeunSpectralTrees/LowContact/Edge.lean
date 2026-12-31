module
public import HeunSpectralTrees.LowContact.EdgeBound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Boundary values of primitive differences -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set MeasureTheory Filter
open scoped Topology

def Edge (F : ℂ → ℂ) (w p q V : ℂ) :=
  Tendsto (fun r : ℝ => F (inside w r q)-F (inside w r p)) (𝓝[>] 0) (𝓝 V)

variable {s : Set ℂ} {p q w v a b c : ℂ} {f F : ℂ → ℂ} {R : Finset ℂ} {K : ℝ}

theorem Edge.add (h : Edge F w p q a) (h' : Edge F w q v b) : Edge F w p v (a+b) := by
  unfold Edge at *
  exact (h.add h').congr' (Eventually.of_forall fun _ => by ring)

theorem Edge.eq (h : Edge F w p q a) (h' : Edge F w p q b) : a=b :=
  tendsto_nhds_unique h h'

theorem Edge.triangle (h : Edge F w p q a) (h' : Edge F w q v b) (h'' : Edge F w p v c) :
    b=c-a := by
  rw [← (h.add h').eq h'']
  ring

theorem inside_limit (w z : ℂ) : Tendsto (fun r : ℝ => inside w r z) (𝓝[>] 0) (𝓝 z) := by
  have h : ContinuousAt (fun r : ℝ => inside w r z) 0 := by unfold inside;fun_prop
  simpa [inside] using (h.continuousWithinAt (s := Ioi (0:ℝ))).tendsto

theorem edge_limit {g : ℝ → ℂ}
    (hs : Convex ℝ s) (hw : w ∈ interior s) (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q)
    (hR : ∀ P ∈ R, P ∉ interior s) (hedge : ∀ t ∈ Ioo (0:ℝ) 1, side p q t ∉ R)
    (hK : 0 ≤ K) (hbound : ∀ z ∈ interior s, ‖f z‖^4 * distances R z ≤ K*‖z‖)
    (hf : DifferentiableOn ℂ f (interior s)) (hF : ∀ z ∈ interior s, HasDerivAt F (f z) z)
    (hg : ∀ t ∈ Ioo (0:ℝ) 1,
      Tendsto (fun r : ℝ => (q-p)*f (inside w r (side p q t))) (𝓝[>] 0) (𝓝 (g t))) :
    Edge F w p q (∫ t, g t ∂pieceMeasure) := by
  obtain ⟨C,hC⟩ := uniform_edge_bound hs hw hp hq hpq hR hedge hK hbound
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) (1/2) :=
    (nhdsGT_basis_Ioc _).mem_of_mem (by norm_num)
  have hm : ∀ᶠ r in 𝓝[>] (0:ℝ), AEStronglyMeasurable (edgeForm f w p q r) pieceMeasure :=
    hr.mono fun r h => ((continuous_edge hs hw hp hq hf h).mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo
  have hb : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᵐ t ∂pieceMeasure, ‖edgeForm f w p q r t‖ ≤ C * weight t :=
    hr.mono fun r h => on_piece.mono fun t ht => hC r h t ht
  have hl : ∀ᵐ t ∂pieceMeasure, Tendsto (fun r => edgeForm f w p q r t) (𝓝[>] 0) (𝓝 (g t)) := by
    filter_upwards [on_piece] with t ht
    have h : Tendsto (fun r : ℝ => (↑(1-r):ℂ)) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((show ContinuousAt (fun r : ℝ => (↑(1-r):ℂ)) 0 by fun_prop).continuousWithinAt
        (s := Ioi (0:ℝ))).tendsto
    rw [← one_mul (g t)]
    exact (h.mul (hg _ ht)).congr' (Eventually.of_forall fun _ => by unfold edgeForm inside;ring)
  exact (tendsto_integral_filter_of_dominated_convergence _ hm hb
    (weight_integrable.const_mul _) hl).congr' (hr.mono fun _ h => integral_edge hs hw hp hq hf h hF)

end HeunSpectralTrees.LowContact
