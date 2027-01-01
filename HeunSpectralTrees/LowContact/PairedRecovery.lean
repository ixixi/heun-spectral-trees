module

public import HeunSpectralTrees.LowContact.Recovery
public import HeunSpectralTrees.LowContact.PairedMotion

@[expose] public section

/-! # From simultaneous moment identities to reciprocal-period identities -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k m : ℕ} {A : ℝ → Fin (k+1) → Arm} {X : ℝ → Fin (k+1) → ℂ}
  {V Y : ℝ → Fin (k+1) → ℝ → ℂ} {t : ℝ} {u Q : Fin (k+1) → ℂ}

theorem recovered_radial (hk : 1 < k) (hQ : Good Q) (i : Fin (k+1))
    (e : Equiv.Perm (Fin (k+1))) (he : ∀ i, u (e i)=tips Q i) :
    Recovered u (radialArm hk hQ i) := by
  have hp : poly Finset.univ u = poly Finset.univ (tips Q) := by
    funext z
    simp only [poly,← he]
    exact (Equiv.prod_comp e (fun i => z-u i)).symm
  rw [Recovered,hp]
  exact eta_moment hk (marks_finite Q i) (radial_track hk hQ i) (radial_integrable hk hQ i)

theorem relation_eta (hk : 1 < k) (h : LiftedStar X A V Y) (ht : t ∈ unit)
    (hi : ∀ i, HasEta (A t i)) (hQ : Good Q) (e : Equiv.Perm (Fin (k+1)))
    (he : ∀ i, X t (e i) = tips Q i)
    {j : Fin (m+1) → Label k} {f : (Fin (m+1) → ℂ) →L[ℂ] ℂ}
    (hl : Relation (A t) Q j f) : f (fun i => etaAt (A t) Q (j i)) = 0 := by
  have hn (i) : X t i ≠ 0 := by
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [he i]
    exact tips_ne _ _
  have hrec (i : Label k) : Recovered (X t) (paired hk (A t) Q i) := by
    cases i with
    | inl a => exact recovered_physical hk h ht a (hi a)
    | inr b => rw [paired_inr hk _ hQ]; exact recovered_radial hk hQ b e he
  have hx := recover_relation hn (fun i => hrec (j i)) ((relation_iff hk hQ _ j f).mp hl)
  simpa only [paired_eta hk hQ,Function.comp_apply] using hx

end Broken
end HeunSpectralTrees.LowContact.Motion
