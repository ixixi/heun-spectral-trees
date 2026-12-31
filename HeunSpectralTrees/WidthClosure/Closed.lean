module

public import HeunSpectralTrees.WidthClosure.Restore
public import HeunSpectralTrees.WidthClosure.Size

/-! # Sequential closure over pairwise distinct terminal coefficients -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric

variable {k : ℕ} {X : ℕ → Fin (k+1) → ℂ} {Y : Fin (k+1) → ℂ}
    {Γ : ℕ → Fin (k+1) → ℝ → ℂ} {b : Fin (k+1) → ℂ}

theorem normalized_limit (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hY : Tendsto X atTop (𝓝 Y)) (hr : ∀ n i, RayAt (X n,(0:ℂ)) (Γ n i))
    (hi : ∀ n, Function.Injective (Γ n))
    (hb : ∀ i, Tendsto (fun n => terminalCoefficient (Γ n i)) atTop (𝓝 (b i)))
    (hbi : Function.Injective b) :
    Y ∈ normalizedTies k ∧ ∃ Δ : Fin (k+1) → ℝ → ℂ,
      (∀ i, RayAt (Y,(0:ℂ)) (Δ i)) ∧ ∀ i, terminalCoefficient (Δ i) = b i := by
  have hm := no_large_collision hk hX hY hr hi hb hbi
  have ht (i) : ∃ γ, RayAt (Y,(0:ℂ)) γ ∧ terminalCoefficient γ = b i :=
    end_at_limit hk hY hm (fun n => hr n i) (hb i)
  choose Δ hd he using ht
  have hh : Function.Injective Δ := by
    intro i j hij
    apply hbi
    rw [← he,← he,hij]
  have h := full_seams hk hm hd hh
  exact ⟨⟨h.1,h.2,marked_at_limit hk hX hY hm⟩,Δ,hd,he⟩

theorem normalized_subseq (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hr : ∀ n i, RayAt (X n,(0:ℂ)) (Γ n i)) (hi : ∀ n, Function.Injective (Γ n))
    (hb : ∀ i, Tendsto (fun n => terminalCoefficient (Γ n i)) atTop (𝓝 (b i)))
    (hbi : Function.Injective b) :
    ∃ Y ∈ normalizedTies k, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (X ∘ φ) atTop (𝓝 Y)) ∧
      ∃ Δ : Fin (k+1) → ℝ → ℂ, (∀ i, RayAt (Y,(0:ℂ)) (Δ i)) ∧
        ∀ i, terminalCoefficient (Δ i) = b i := by
  obtain ⟨C,hC⟩ := normalized_bound hk
  obtain ⟨Y,_,φ,hφ,hY⟩ := (isCompact_closedBall (0 : Fin (k+1) → ℂ) C).tendsto_subseq
    (x := X) (fun n => mem_closedBall_zero_iff.mpr (hC _ (hX n)))
  have h := normalized_limit hk (fun n => hX (φ n)) hY (fun n => hr (φ n))
    (fun n => hi (φ n)) (fun i => (hb i).comp hφ.tendsto_atTop) hbi
  exact ⟨Y,h.1,⟨φ,hφ,hY⟩,h.2⟩

end HeunSpectralTrees.WidthClosure
