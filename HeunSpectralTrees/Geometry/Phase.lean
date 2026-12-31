module

public import HeunSpectralTrees.Geometry.Turn
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Ring

/-! # Continuous angular coordinates and limiting angles -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Set Filter
open scoped Topology

def phase (a : ℝ) : ℂ := Complex.exp ((a:ℂ) * Complex.I)

theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

theorem phase_sub (a b : ℝ) : phase (a-b) = phase a / phase b := by
  rw [phase,Complex.ofReal_sub,sub_mul,Complex.exp_sub]
  rfl

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem phase_arg {z : ℂ} (hz : z ≠ 0) : phase z.arg = unitDirection z := by
  rw [unitDirection,eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I _

theorem phase_one (a : ℝ) : ‖phase a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_const {X : Type*} [TopologicalSpace X] {s : Set X} {A : X → ℝ}
    {z : ℂ} (hs : IsPreconnected s) (ha : ContinuousOn A s)
    (he : ∀ x ∈ s, phase (A x) = z) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    A x = A y := by
  apply Circle.isCoveringMap_exp.constOn_of_comp hs ha _ hx hy
  intro u hu v hv
  exact Subtype.ext ((he u hu).trans (he v hv).symm)

theorem phase_lift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {f : X → ℂ} (hs : Convex ℝ s) (ho : IsOpen s) (hn : s.Nonempty)
    (hf : ContinuousOn f s) (hz : ∀ x ∈ s, f x ≠ 0) :
    ∃ A : X → ℝ, ContinuousOn A s ∧ ∀ x ∈ s, unitDirection (f x) = phase (A x) := by
  have := hs.contractibleSpace hn
  have hsc : IsSimplyConnected s := by unfold IsSimplyConnected; infer_instance
  obtain ⟨g,hc,hg⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc ho hf
    (by rintro ⟨x,hx,he⟩; exact hz x hx he)
  refine ⟨fun x => (g x).im,Complex.continuous_im.comp_continuousOn hc,?_⟩
  intro x hx
  have he : Complex.exp (g x) = f x := hg hx
  rw [← he,unitDirection,Complex.norm_exp,Complex.ofReal_exp,← Complex.exp_sub,phase]
  congr 1
  exact Complex.ext (by simp) (by simp)

theorem phase_limit {L : Filter ℝ} [L.NeBot] {s : Set ℝ}
    (hl : ∀ U ∈ L, ∃ V ∈ L, IsPreconnected V ∧ V ⊆ U)
    (hs : s ∈ L) {A : ℝ → ℝ} (ha : ContinuousOn A s)
    {z : ℂ} (hz : ‖z‖ = 1) (he : Tendsto (fun r => phase (A r)) L (𝓝 z)) :
    ∃ b : ℝ, Tendsto A L (𝓝 b) ∧ phase b = z := by
  have hne := norm_pos_iff.mp (show 0 < ‖z‖ by rw [hz]; exact zero_lt_one)
  let g := fun r => phase (A r) / z
  have hg : Tendsto g L (𝓝 1) := by
    simpa only [div_self hne] using he.div_const z
  have o : (1:ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  obtain ⟨V,hv,hp,hr⟩ := hl _ (inter_mem hs
    (hg (Complex.isOpen_slitPlane.mem_nhds o)))
  have hc : ContinuousOn (fun r => (g r).arg) V :=
    Complex.continuousOn_arg.comp
      ((continuous_phase.comp_continuousOn (ha.mono (fun r h => (hr h).1))).div_const _)
      (fun r h => (hr h).2)
  have hh : ∀ r ∈ V, phase (A r - (g r).arg) = z := by
    intro r _
    have hgn : ‖g r‖ = 1 := by unfold g; rw [norm_div,phase_one,hz,div_one]
    rw [phase_sub,phase_arg (norm_ne_zero_iff.mp (by rw [hgn]; exact one_ne_zero)),
        unitDirection,hgn,Complex.ofReal_one,div_one]
    exact div_div_cancel₀ (b := z) (Complex.exp_ne_zero ((A r:ℂ)*Complex.I))
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem hv
  let b := A x - (g x).arg
  have hu : Tendsto (fun r => (g r).arg) L (𝓝 0) := by
    simpa only [Function.comp_def, Complex.arg_one] using (Complex.continuousAt_arg o).tendsto.comp hg
  refine ⟨b,?_,?_⟩
  · have ht : Tendsto (fun r => b + (g r).arg) L (𝓝 b) := by
      simpa using hu.const_add b
    refine ht.congr' ?_
    filter_upwards [hv] with r h
    exact (eq_sub_iff_add_eq.mp
      (phase_const hp ((ha.mono fun i h => (hr h).1).sub hc) hh hx h))
  · exact hh x hx

end HeunSpectralTrees.Geometry
