module

public import HeunSpectralTrees.LowContact.MarkedMoments
public import HeunSpectralTrees.LowContact.MarkedBend

@[expose] public section

/-! # One-sided continuation through a marked pole -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial


namespace Broken
variable {ι : Type*} {L : Filter ι} {k d : ℕ} {u : Fin (k+1) → ℂ}
  {X : ι → Fin (k+1) → ℂ} {j : Fin (k+1)} {a : Arc} {A : ι → Arc} {S : Set ℝ}
  {C : ι → Fin (d+1) → ℂ}

def arm (h : Track k (ratio u) (u j) S a) : Arm :=
  ⟨a.z,fun t => a.v t*a.y t,h.cont,h.int⟩

theorem transferred (h : Track k (ratio u) (u j) S a) (c : Fin (d+1) → ℂ) (n : ℕ) :
    (bend u a c).value n = transported u (arm h) c n := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  simp only [Arc.density,bend,arm,densityChange]
  ring

theorem one_sided (hk : 2 ≤ k) (hX : Tendsto X L (𝓝 u))
    (hu : ∀ i, u i ≠ 0) (hi : Function.Injective u)
    (ha : Track k (ratio u) (u j) S a) (hs : Clear S a)
    (hA : Follows k L (fun i => ratio (X i)) (fun i => X i j) A a S)
    (hc : Tendsto C L (𝓝 0)) (he : ∀ᶠ i in L, ∀ j, move (C i) (u j) = X i j) :
    ∀ᶠ i in L, ∀ n, (A i).value n = transported u (arm ha) (C i) n := by
  have hh := moments hk hX hu hi ha hs hA (bend_follows (by omega) ha hs.finite hc he)
  exact hh.mono fun _ h n => (h n).trans (transferred ha _ n)

end Broken

end HeunSpectralTrees.LowContact.Motion
