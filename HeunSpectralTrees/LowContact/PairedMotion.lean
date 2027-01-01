module

public import HeunSpectralTrees.LowContact.PairedArms

@[expose] public section

/-! # Persistence of simultaneous identities through a moving contact -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k m : ℕ} {A : ℝ → Fin (k+1) → Arm} {X Q : ℝ → Fin (k+1) → ℂ}
  {S : Set ℝ} {t : ℝ}

theorem relation_near (hk : 1 < k) (hs : StarTransport X A) (hS : S ⊆ unit)
    (ht : t ∈ S) (hx : ContinuousWithinAt X unit t)
    (hq : ContinuousWithinAt Q S t) (hg : ∀ u ∈ S, Good (Q u))
    (e : Equiv.Perm (Fin (k+1))) (he : ∀ u ∈ S, ∀ j, X u (e j) = tips (Q u) j)
    (j : Fin (m+1) → Label k) (f : (Fin (m+1) → ℂ) →L[ℂ] ℂ) :
    ∀ᶠ u in 𝓝[S] t, Relation (A u) (Q u) j f ↔ Relation (A t) (Q t) j f := by
  have hd : Function.Injective (X t) := by
    intro i j h
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [he t ht,he t ht] at h
    exact congrArg e ((hg t ht).distinct h)
  have hn (i) : X t i ≠ 0 := by
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [he t ht]
    exact tips_ne _ _
  obtain ⟨c,hc,hm,ha⟩ := nearby_motion hs (hS ht) hx hd hn
  have hm' : ∀ᶠ u in 𝓝[S] t, ∀ i, move (c u) (X t (e i)) = tips (Q u) i :=
    eventually_of_mem self_mem_nhdsWithin fun u hu i => (hm u (e i)).trans (he u hu i)
  have hg' : ∀ᶠ u in 𝓝[S] t, Good (Q u) := eventually_of_mem self_mem_nhdsWithin hg
  have hc' := hc.mono_left (nhdsWithin_mono t hS)
  have hr := radial_transport hk (hg t ht) hq.tendsto hg' hc' e (he t ht) hm'
  let B (u : ℝ) := paired hk (A u) (Q u) ∘ j
  have hB (i : Fin (m+1)) : ∀ᶠ u in 𝓝[S] t, ∀ n,
      (B u i).moment n = transported (X t) (B t i) (c u) n := by
    filter_upwards [ha.filter_mono (nhdsWithin_mono t hS),hg',hr] with u hu hu' hu'' n
    simp only [B,Function.comp_apply]
    cases j i with
    | inl l => exact hu l n
    | inr l =>
      rw [paired_inr hk _ hu',paired_inr hk _ (hg t ht),radial_moment]
      exact hu'' l n
  filter_upwards [relations hc' hB f,hg'] with u hu hu'
  rw [relation_iff hk hu',relation_iff hk (hg t ht)]
  exact hu

theorem relation_on (hk : 1 < k) (hs : StarTransport X A) (hS : S ⊆ unit)
    (hcon : IsPreconnected S) (hx : ContinuousOn X unit)
    (hq : ContinuousOn Q S) (hg : ∀ u ∈ S, Good (Q u))
    (e : Equiv.Perm (Fin (k+1))) (he : ∀ u ∈ S, ∀ j, X u (e j) = tips (Q u) j)
    (j : Fin (m+1) → Label k) (f : (Fin (m+1) → ℂ) →L[ℂ] ℂ)
    {v : ℝ} (ht : t ∈ S) (hv : v ∈ S) :
    Relation (A t) (Q t) j f ↔ Relation (A v) (Q v) j f := by
  refine hcon.induction₂ (fun x y => Relation (A x) (Q x) j f ↔ Relation (A y) (Q y) j f)
    ?_ ?_ ?_ ht hv
  · intro x hx'
    exact (relation_near hk hs hS hx' (hx x (hS hx')) (hq x hx') hg e he j f).mono
      fun _ h => h.symm
  · exact fun _ _ _ _ _ _ h h' => h.trans h'
  exact fun _ _ _ _ h => h.symm

end Broken
end HeunSpectralTrees.LowContact.Motion
