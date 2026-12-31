module

public import HeunSpectralTrees.WidthClosure.TieChamber

/-! # Local coordinates for a prescribed motion of distinct terminal coefficients -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection

variable {k : ℕ} {D ι : Type*} [TopologicalSpace D]
    {A : D → Fin (k+1) → ℂ} {d : D} {X : Fin (k+1) → ℂ}

omit [TopologicalSpace D] in
theorem label_ends (h : Realizes A d X) (hi : Function.Injective (A d)) :
    ∃ σ : Fin (k+1) ≃ {γ // RayAt (X,(0:ℂ)) γ},
      ∀ i, terminalCoefficient (σ i).val = A d i := by
  have hh (i) : ∃ γ, RayAt (X,(0:ℂ)) γ ∧ terminalCoefficient γ = A d i := h.2 i
  choose γ hr he using hh
  let f : Fin (k+1) → {γ // RayAt (X,(0:ℂ)) γ} := fun i => ⟨γ i, hr i⟩
  have hf : Function.Injective f := by
    intro i j h'
    apply hi
    rw [← he,← he,show γ i = γ j from congrArg Subtype.val h']
  have hh' : Nat.card (Fin (k+1)) = Nat.card {γ // RayAt (X,(0:ℂ)) γ} :=
    (Nat.card_fin _).trans h.1.2.1.symm
  have : Finite {γ // RayAt (X,(0:ℂ)) γ} := Nat.finite_of_card_ne_zero (by rw [h.1.2.1];exact Nat.succ_ne_zero k)
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf,hh'⟩),he⟩

theorem log_motion [Fintype ι] (ha : Continuous A) (hn : ∀ y i, ‖A y i‖ = 1)
    (σ : Fin (k+1) ≃ ι) {p : ι → ℂ} (he : ∀ i, Complex.exp (p (σ i)) = A d i)
    (ht : ∀ i j, (p i).re = (p j).re) :
    ∃ q : D → ι → ℂ, q d = p ∧ (∀ᶠ y in 𝓝 d, ContinuousAt q y) ∧
      ∀ y, (∀ i j, (q y i).re = (q y j).re) ∧ ∀ i, Complex.exp (q y (σ i)) = A y i := by
  have hne (y : D) (i : Fin (k+1)) : A y i ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];exact one_ne_zero)
  let r (y : D) (i : ι) := A y (σ.symm i) / A d (σ.symm i)
  have hr (i) : Continuous (fun y => r y i) :=
    ((continuous_apply _).comp ha).div_const _
  have h1 (i) : r d i = 1 := div_self (hne _ _)
  let q (y : D) (i : ι) := p i + Complex.log (r y i)
  refine ⟨q,funext fun i => by simp [q,h1],?_,fun y => ⟨?_,?_⟩⟩
  · have hl : ∀ᶠ y in 𝓝 d, ∀ i, r y i ∈ Complex.slitPlane :=
      eventually_all.mpr fun i => (hr i).continuousAt
        (Complex.isOpen_slitPlane.mem_nhds (by rw [h1];exact Complex.one_mem_slitPlane))
    filter_upwards [hl] with y hy
    exact continuousAt_pi.mpr fun i =>
      continuousAt_const.add ((hr i).continuousAt.clog (hy i))
  · intro i j
    simp only [q,r,Complex.add_re,Complex.log_re,norm_div,hn,ht i j]
  · intro i
    simp only [q,r,σ.symm_apply_apply,Complex.exp_add,he]
    rw [Complex.exp_log (div_ne_zero (hne _ _) (hne _ _)),mul_div_cancel₀ _ (hne _ _)]

end HeunSpectralTrees.WidthClosure
