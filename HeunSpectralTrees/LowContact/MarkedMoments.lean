module
public import HeunSpectralTrees.LowContact.MarkedCorrect
import Mathlib.Tactic.Linarith

/-! # A common neighborhood for all polynomial moments -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology Interval
namespace Broken

variable {ι : Type*} {L : Filter ι} {k : ℕ} {Q G : ι → ℂ → ℂ} {D E : ι → ℂ}
  {A B : ι → Arc} {a : Arc} {x : ℝ} {p v : ℂ} {V : Set (ℂ × ℂ)} {d : ι → Patch} {S : Set ℝ}


variable {X : ι → Fin (k+1) → ℂ} {u : Fin (k+1) → ℂ} {j : Fin (k+1)}

theorem moments (hk : 2 ≤ k) (hX : Tendsto X L (𝓝 u))
    (hu : ∀ i, u i ≠ 0) (hi : Function.Injective u)
    (ha : Track k (ratio u) (u j) S a) (hs : Clear S a)
    (hA : Follows k L (fun i => ratio (X i)) D A a S)
    (hB : Follows k L (fun i => ratio (X i)) D B a S) :
    ∀ᶠ i in L, ∀ n, (A i).value n=(B i).value n := by
  let aux := fun (x : ℝ) (hx : x ∈ unit) => correct hk hX hu hi ha hs hA hB hx
  let d (x : ℝ) := if h : x ∈ unit then (aux x h).choose else
    (aux 0 ⟨le_rfl,zero_le_one⟩).choose
  let g := fun (i : ι) (n : ℕ) x => gap (d x i) (A i) (B i) x n
  have hc x (hx : x ∈ unit) :
      (x ∉ S → ∀ᶠ i in L, ∀ n, g i n x = corrected k (ratio (X i)) (A i) (B i) x n) ∧
      ∀ᶠ y in 𝓝[unit] x, y ∉ S → ∀ᶠ i in L, ∀ n,
        g i n x = corrected k (ratio (X i)) (A i) (B i) y n := by
    simp only [g,d,dite_eq_left hx]
    exact (aux x hx).choose_spec
  have he : ∀ x ∈ unit, ∀ᶠ y in 𝓝[unit] x, ∀ᶠ i in L, ∀ n, g i n x=g i n y := by
    intro x hx
    filter_upwards [self_mem_nhdsWithin,(hc x hx).2,off_marks hs.finite x] with y hy hh e
    rcases e with e|e
    · subst y;exact Eventually.of_forall fun _ _ => rfl
    filter_upwards [hh e,(hc y hy).1 e] with i h h' n using (h n).trans (h' n).symm
  filter_upwards [propagate he,hA.valid,hB.valid] with i h ha' hb' n
  have h' := h n
  unfold g at h'
  obtain ⟨U,_,hu⟩ := ha'
  obtain ⟨V,_,hv⟩ := hb'
  have h₁ : Track k (ratio (X i)) (D i) (U ∪ V) (A i) := hu.enlarge subset_union_left
  have h₂ : Track k (ratio (X i)) (D i) (U ∪ V) (B i) := hv.enlarge subset_union_right
  rw [gap_zero h₁ h₂,gap_one h₁ h₂] at h'
  exact sub_eq_zero.mp h'.symm


end Broken
end HeunSpectralTrees.LowContact.Motion
