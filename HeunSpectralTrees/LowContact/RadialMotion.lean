module

public import HeunSpectralTrees.LowContact.RadialValues
public import HeunSpectralTrees.LowContact.Across

@[expose] public section

/-! # Transport in a prescribed cyclic order of the radial cuts -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k d : ℕ} {ι : Type*} {L : Filter ι} {P : ι → Fin (k+1) → ℂ}
  {Q u : Fin (k+1) → ℂ} {C : ι → Fin (d+1) → ℂ}

theorem transported_perm (u : Fin (k+1) → ℂ) (e : Equiv.Perm (Fin (k+1)))
    (a : Arm) (c : Fin (d+1) → ℂ) (n : ℕ) :
    transported (u ∘ e) a c n = transported u a c n := by
  have he (z : ℂ) : multiplier (u ∘ e) c z = multiplier u c z :=
    congrArg (_ * ·) (Equiv.prod_comp e (fun j => factorAtTip c (u j) z ^ (-((k:ℂ)⁻¹))))
  simp only [transported,densityChange,he]

theorem radial_transport (hk : 1 < k) (hQ : Good Q) (hP : Tendsto P L (𝓝 Q))
    (hg : ∀ᶠ x in L, Good (P x)) (hc : Tendsto C L (𝓝 0)) (e : Equiv.Perm (Fin (k+1)))
    (he : ∀ i, u (e i) = tips Q i)
    (hm : ∀ᶠ x in L, ∀ i, move (C x) (u (e i)) = tips (P x) i) :
    ∀ᶠ x in L, ∀ i n, scalar (P x) * radialMoment (P x) i n =
      transported u (radialArm hk hQ i) (C x) n := by
  have heq : tips Q = u ∘ e := funext fun i => (he i).symm
  have hX : Tendsto (fun x => tips (P x)) L (𝓝 (tips Q)) :=
    tendsto_pi_nhds.mpr (fun i => (tendsto_pi_nhds.mp hP i).cexp)
  have he' : ∀ᶠ x in L, ∀ i, move (C x) (tips Q i) = tips (P x) i :=
    hm.mono fun x hx i => by rw [← he i,hx]
  refine eventually_all.mpr fun i => ?_
  have hh := one_sided hk hX (tips_ne Q) hQ.distinct (radial_track hk hQ i)
    (radial_clear (by omega) Q i) (radial_follows hk hQ hP hg i) hc he'
  filter_upwards [hh,hg] with x hx hx' n
  rw [← radial_moment hk hx',← transported_perm u e,← heq]
  exact hx n

end Broken
end HeunSpectralTrees.LowContact.Motion
