module

public import HeunSpectralTrees.WidthClosure.Closed
public import Mathlib.Topology.Sequences

/-! # Closedness and continuity for prescribed distinct end positions -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection

variable {k : ℕ} {D E : Type*} [TopologicalSpace D] [SequentialSpace D]
    [TopologicalSpace E] {A : D → Fin (k+1) → ℂ}
    {g : (Fin (k+1) → ℂ) → E} {f : D → E}

def Realizes (A : D → Fin (k+1) → ℂ) (d : D) (X : Fin (k+1) → ℂ) : Prop :=
  X ∈ normalizedTies k ∧ ∀ i, A d i ∈ rayEnds X

omit [SequentialSpace D] in
theorem realizing_subseq (hk : 2 ≤ k) (ha : Continuous A)
    (hi : ∀ d, Function.Injective (A d)) {d : D} {y : ℕ → D}
    (hy : Tendsto y atTop (𝓝 d)) {X : ℕ → Fin (k+1) → ℂ}
    (hx : ∀ n, Realizes A (y n) (X n)) :
    ∃ Y, Realizes A d Y ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (X ∘ φ) atTop (𝓝 Y) := by
  have h (n : ℕ) (i : Fin (k+1)) : ∃ γ, RayAt (X n,(0:ℂ)) γ ∧
      terminalCoefficient γ = A (y n) i := (hx n).2 i
  choose Γ hr he using h
  have ht (n) : Function.Injective (Γ n) := by
    intro i j hij
    apply hi (y n)
    rw [← he,← he,hij]
  have hu (i) : Tendsto (fun n => terminalCoefficient (Γ n i)) atTop (𝓝 (A d i)) :=
    (tendsto_pi_nhds.mp ((ha.tendsto d).comp hy) i).congr (fun n => (he n i).symm)
  obtain ⟨Y,hY,hφ,Δ,hd,hb⟩ :=
    normalized_subseq hk (fun n => (hx n).1) hr ht hu (hi d)
  exact ⟨Y,⟨hY,fun i => ⟨Δ i,hd i,hb i⟩⟩,hφ⟩

theorem closed_ends (hk : 2 ≤ k) (ha : Continuous A)
    (hi : ∀ d, Function.Injective (A d)) :
    IsClosed {d | ∃ X ∈ normalizedTies k, ∀ i, A d i ∈ rayEnds X} := by
  apply IsSeqClosed.isClosed
  intro y d h hy
  choose X hx using (show ∀ n, ∃ X, Realizes A (y n) X from h)
  obtain ⟨Y,hY,_⟩ := realizing_subseq hk ha hi hy hx
  exact ⟨Y,hY⟩

theorem continuous_invariant (hk : 2 ≤ k) (ha : Continuous A)
    (hi : ∀ d, Function.Injective (A d)) (he : ∀ d, ∃ X, Realizes A d X)
    (hg : ContinuousOn g (normalizedTies k))
    (hf : ∀ d X, Realizes A d X → g X = f d) : Continuous f := by
  refine continuous_iff_isClosed.mpr fun s hs => IsSeqClosed.isClosed ?_
  intro y d h hy
  choose X hx using fun n => he (y n)
  obtain ⟨Y,hY,φ,_,ht⟩ := realizing_subseq hk ha hi hy hx
  change f d ∈ s
  rw [← hf d _ hY]
  have h' : Tendsto (X ∘ φ) atTop (𝓝[normalizedTies k] Y) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => (hx (φ n)).1⟩
  exact hs.mem_of_tendsto ((hg _ hY.1).tendsto.comp h') (Eventually.of_forall fun n =>
    (show g (X (φ n)) ∈ s from (hf _ _ (hx (φ n))).symm ▸ (show f (y (φ n)) ∈ s from h _)))

end HeunSpectralTrees.WidthClosure
