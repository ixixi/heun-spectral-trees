module
public import HeunSpectralTrees.LowContact.VariableTips
public import HeunSpectralTrees.LowContact.EndFrames

/-! # All moments of nearby lifts on the moving cyclic covers -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology


variable {ι : Type*} {L : Filter ι} {k : ℕ} {X : ι → Fin (k+1) → ℂ}
  {x : Fin (k+1) → ℂ} {a : Arc} {A B : ι → Arc} {j : Fin (k+1)}

theorem nearby_arcs (hk : 2 ≤ k) (hX : Tendsto X L (𝓝 x))
    (hx : ∀ j, x j ≠ 0) (hi : Function.Injective x)
    (ha : Admissible k (ratio x) (x j) a)
    (hA : Follows k L (fun i => ratio (X i)) (fun i => X i j) A a)
    (hB : Follows k L (fun i => ratio (X i)) (fun i => X i j) B a) :
    ∀ᶠ i in L, ∀ n, (A i).value n=(B i).value n := by
  obtain ⟨hr,hz⟩ := regular_points hX ha
  have hn : k ≠ 0 := by omega
  have hD : Tendsto (fun i => X i j) L (𝓝 (x j)) := (continuous_apply j).continuousAt.tendsto.comp hX
  refine nearby hn hA hB hr ?_
  intro s hs
  rcases hs.1.eq_or_lt with e|e
  · subst s
    have h : poly Finset.univ x 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      sub_ne_zero.mpr (hx i).symm
    refine start_charts hn hA hB ha.cont ha.start hD (hx j) (div_ne_zero one_ne_zero h)
      (coefficient_near hX _ h (differentiable_const _)) ?_
    intro i z
    rw [ratio,← mul_div_assoc,mul_one]
  rcases hs.2.eq_or_lt with e'|e'
  · subst s
    have h : poly (Finset.univ.erase j) x (x j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i m =>
      sub_ne_zero.mpr fun he => (Finset.mem_erase.mp m).1 (hi he.symm)
    exact finish_charts hk hA hB ha.cont ha.finish hD (hx j) (div_ne_zero (hx j) h)
      (coefficient_near hX _ h differentiable_id) (fun i => ratio_tip (X i) j)
  exact regular_charts hn hA hB ⟨e,e'⟩ ha.cont ha.lift (hz s ⟨e,e'⟩) (hr s ⟨e,e'⟩).1 (hr s ⟨e,e'⟩).2

end HeunSpectralTrees.LowContact.Motion
