module

public import HeunSpectralTrees.LowRadial.Safety

@[expose] public section

/-! # Uniform injectivity of the polynomial transport on every compact disk -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

theorem injective_near_zero (d : ℕ) {K : Set ℂ} (hK : IsCompact K) :
    ∀ᶠ c : Fin (d+1) → ℂ in 𝓝 0, InjOn (move c) K := by
  let W := {p : (Fin (d+1) → ℂ) × ℂ × ℂ | factorAtTip p.1 p.2.1 p.2.2 ≠ 0}
  have hw : IsOpen W := isOpen_ne_fun
    (show Continuous (fun p : (Fin (d+1) → ℂ) × ℂ × ℂ => factorAtTip p.1 p.2.1 p.2.2)
      by unfold factorAtTip powerChord; fun_prop) continuous_const
  have hi : ({0} : Set (Fin (d+1) → ℂ)) ×ˢ (K ×ˢ K) ⊆ W := by
    rintro ⟨c,x,z⟩ ⟨hc,_⟩
    change c = 0 at hc
    simp [W,hc,factorAtTip]
  obtain ⟨U,V,hU,_,hu,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton (hK.prod hK) hw hi
  refine eventually_of_mem (hU.mem_nhds (hu (mem_singleton _))) ?_
  intro c hc z hz x hx he
  have hne : factorAtTip c x z ≠ 0 :=
    hUV (show (c,x,z) ∈ U ×ˢ V from ⟨hc,hv ⟨hx,hz⟩⟩)
  have e := move_sub c x z
  rw [he,sub_self] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hne)

end Broken
end HeunSpectralTrees.LowContact.Motion
