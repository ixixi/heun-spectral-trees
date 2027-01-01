module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Reduction to compact parameter sets in the real line -/

namespace HeunSpectralTrees.LowRadial
open Set Filter Topology
open scoped OnePoint
noncomputable section

theorem continuous_of_real_probes {D E : Type*} [TopologicalSpace D] [FirstCountableTopology D]
    [TopologicalSpace E] {f : D → E}
    (h : ∀ g : ℝ → D, ∀ S : Set ℝ, IsCompact S → ContinuousOn g S → ContinuousOn (f ∘ g) S) :
    Continuous f := by
  classical
  let a := OnePoint.continuousMapMkNat (fun n : ℕ => (1:ℝ)/(n+1)) 0
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hi : Function.Injective a := by
    intro i j he
    induction i using OnePoint.rec <;> induction j using OnePoint.rec
    · rfl
    · rename_i n
      change 0 = (1:ℝ)/(n+1) at he
      exact (ne_of_lt (by positivity : (0:ℝ) < 1/(n+1)) he).elim
    · rename_i n
      change (1:ℝ)/(n+1) = 0 at he
      exact (ne_of_gt (by positivity : (0:ℝ) < 1/(n+1)) he).elim
    · rename_i n m
      change (1:ℝ)/(n+1) = (1:ℝ)/(m+1) at he
      simp only [one_div,inv_inj,add_left_inj,Nat.cast_inj] at he
      rw [he]
  have hi' := a.continuous.isClosedEmbedding hi
  have hh := Function.leftInverse_invFun hi
  have hc : ContinuousOn (Function.invFun a) (range a) := by
    apply hi'.isInducing.continuousOn_iff.mpr
    refine continuousOn_id.congr ?_
    rintro _ ⟨i,rfl⟩
    exact congrArg a (hh i)
  apply continuous_iff_seqContinuous.mpr
  intro u d hu
  let b := OnePoint.continuousMapMkNat u d hu
  have hp := h (b ∘ Function.invFun a) (range a) (isCompact_range a.continuous)
    (b.continuous.comp_continuousOn hc)
  have hf : Continuous (f ∘ b) := by
    refine (hp.comp_continuous a.continuous (fun i => mem_range_self i)).congr ?_
    exact fun i => congrArg (f ∘ b) (hh i)
  exact (OnePoint.continuous_iff_from_nat (f ∘ b)).mp hf

end
end HeunSpectralTrees.LowRadial
