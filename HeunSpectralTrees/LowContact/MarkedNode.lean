module
public import HeunSpectralTrees.LowContact.MarkedFrames
import Mathlib.Tactic.Linarith

/-! # Local separation of the possible branch points -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology Interval
namespace Broken

variable {ι : Type*} {L : Filter ι} {k : ℕ} {Q G : ι → ℂ → ℂ} {D E : ι → ℂ}
  {A B : ι → Arc} {a : Arc} {x : ℝ} {p v : ℂ} {V : Set (ℂ × ℂ)} {d : ι → Patch} {S : Set ℝ}

theorem identify (hk : k ≠ 0) {x : Fin (k+1) → ℂ} {z y : ℂ}
    (hy : y=0) (he : y ^ k = ratio x z) : z=0 ∨ ∃ j, z=x j := by
  rw [hy,zero_pow hk,ratio] at he
  by_contra! hn
  exact div_ne_zero hn.1 (show poly Finset.univ x z ≠ 0 from
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hn.2 i)) he.symm

variable {X : ι → Fin (k+1) → ℂ} {u : Fin (k+1) → ℂ} {j l : Fin (k+1)}

theorem near_node (hk : k ≠ 0) (hX : Tendsto X L (𝓝 u))
    (hA : Follows k L (fun i => ratio (X i)) D A a S) (hx : x ∈ unit)
    (he : ∀ i, i ≠ l → a.z x ≠ u i) :
    ∀ᶠ t : ι × ℝ in L ×ˢ 𝓝[unit] x, Node k (ratio (X t.1)) (X t.1 l)
      ((A t.1).z t.2) ((A t.1).y t.2) := by
  have hh : ∀ᶠ t : ι × ℝ in L ×ˢ 𝓝[unit] x,
      ∀ i, i ≠ l → (A t.1).z t.2 ≠ X t.1 i := by
    refine eventually_all.mpr fun i => ?_
    by_cases e : i=l
    · exact Eventually.of_forall fun _ hi => False.elim (hi e)
    exact (((hA.path x hx).sub ((tendsto_pi_nhds.mp hX i).comp tendsto_fst)).eventually
      (eventually_ne_nhds (sub_ne_zero.mpr (he i e)))).mono fun _ hi _ => sub_ne_zero.mp hi
  filter_upwards [hh,tendsto_fst.eventually hA.valid,tendsto_snd.eventually
    (show ∀ᶠ s in 𝓝[unit] x, s ∈ unit from eventually_mem_nhdsWithin)] with t hi ha ht
  obtain ⟨_,_,ha⟩ := ha
  have he := ha.sheet _ ht
  by_cases hy : (A t.1).y t.2=0
  · refine Or.inl ⟨hy,?_⟩
    rcases identify hk hy he with h|⟨i,h⟩
    · exact Or.inl h
    exact Or.inr (by rw [h,show i=l from Classical.byContradiction fun e => hi i e h])
  exact Or.inr ⟨hy,he⟩

structure Clear (S : Set ℝ) (a : Arc) : Prop where
  finite : S.Finite
  zero : (0:ℝ) ∈ S
  one : (1:ℝ) ∈ S
  marked : ∀ x ∈ S, a.y x = 0

theorem Clear.inside (hs : Clear S a) (hx : x ∈ unit) (he : x ∉ S) : x ∈ core :=
  ⟨lt_of_le_of_ne hx.1 fun h => he (h ▸ hs.zero), lt_of_le_of_ne hx.2 fun h => he (h.symm ▸ hs.one)⟩


end Broken
end HeunSpectralTrees.LowContact.Motion
