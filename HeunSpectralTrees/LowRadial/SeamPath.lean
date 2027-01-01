module

public import HeunSpectralTrees.LowRadial.MovingSeam

@[expose] public section

/-! # Motion of fully tied rays with ordered terminal coefficients -/

namespace HeunSpectralTrees.LowRadial
open Set Filter Topology Geometry Selection WidthClosure LowContact.Motion
noncomputable section

variable {k : ℕ} {D : Type*} [TopologicalSpace D] [FirstCountableTopology D]
    {A X : D → Fin (k+1) → ℂ} {Γ : D → Fin (k+1) → ℝ → ℂ}

theorem continuous_seams (hk : 2 ≤ k) (ha : Continuous A) (hi : ∀ y, Function.Injective (A y))
    (hx : ∀ y, Realizes A y (X y))
    (hu : ∀ y Y, Realizes A y Y → rootPolynomial Y = rootPolynomial (X y))
    (hr : ∀ y i, RayAt (X y,(0:ℂ)) (Γ y i))
    (he : ∀ y i, terminalCoefficient (Γ y i) = A y i)
    (i : Fin (k+1)) : Continuous (fun p : D × ℝ => Γ p.1 i p.2) := by
  refine continuous_iff_isClosed.mpr fun K hK => IsSeqClosed.isClosed ?_
  intro y p hy hp
  let a := fun n => (y n).1
  let u := fun n => (y n).2
  have ht : Tendsto a atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hp
  have hv : Tendsto u atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hp
  obtain ⟨Y,hY,φ,hφ,hc⟩ := realizing_subseq hk ha hi ht (fun n => hx (a n))
  have hm := WidthClosure.regular hk hY.1
  have hγ : RayAt (Y,(0:ℂ)) (Γ p.1 i) := by
    change IsShortestRay k (rootPolynomial Y) 0 (Γ p.1 i)
    rw [hu _ _ hY]
    exact hr _ _
  have hb : Tendsto (fun n => terminalCoefficient (Γ (a (φ n)) i)) atTop
      (𝓝 (terminalCoefficient (Γ p.1 i))) := by
    simp only [he]
    exact (tendsto_pi_nhds.mp ((ha.tendsto _).comp ht) i).comp hφ.tendsto_atTop
  exact seam_closed hk hc hm hγ (fun n => hr (a (φ n)) i) hb
    (hv.comp hφ.tendsto_atTop) hK (fun n => hy (φ n))

end
end HeunSpectralTrees.LowRadial
