module
public import HeunSpectralTrees.LowContact.MarkedNode
import Mathlib.Tactic.Linarith

/-! # Choosing the pole that may occur near a subdivision point -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology Interval
namespace Broken

variable {ι : Type*} {L : Filter ι} {k : ℕ} {Q G : ι → ℂ → ℂ} {D E : ι → ℂ}
  {A B : ι → Arc} {a : Arc} {x : ℝ} {p v : ℂ} {V : Set (ℂ × ℂ)} {d : ι → Patch} {S : Set ℝ}


variable {X : ι → Fin (k+1) → ℂ} {u : Fin (k+1) → ℂ} {j : Fin (k+1)}

theorem base_near (hX : Tendsto X L (𝓝 u)) (ha : Track k (ratio u) (u j) S a)
    (hx : x ∈ core) (he : x ∉ S) :
    a.z x ≠ 0 ∧ a.y x ≠ 0 ∧ BaseNear L (fun i => ratio (X i)) (a.z x) (a.y x ^k) := by
  have hn := ha.nz x hx he
  have hh : ratio u (a.z x) ≠ 0 := by
    rw [← ha.sheet _ (Ioo_subset_Icc_self hx)];exact pow_ne_zero _ hn
  obtain ⟨hz,hp⟩ := ratio_nonzero hh
  refine ⟨hz,hn,?_⟩
  rw [ha.sheet _ (Ioo_subset_Icc_self hx)]
  exact coefficient_near hX _ hp differentiable_id

theorem choose_slot (hk : 2 ≤ k) (hX : Tendsto X L (𝓝 u))
    (hu : ∀ i, u i ≠ 0) (hi : Function.Injective u)
    (ha : Track k (ratio u) (u j) S a) (hs : Clear S a)
    (hA : Follows k L (fun i => ratio (X i)) D A a S)
    (hB : Follows k L (fun i => ratio (X i)) D B a S)
    (hx : x ∈ unit) :
    ∃ l, (∀ i, i ≠ l → a.z x ≠ u i) ∧
      LocalCharts k L (fun i => ratio (X i)) (fun i => X i l) A B a x := by
  have hn : k ≠ 0 := by omega
  by_cases e : x ∈ S
  · rcases identify hn (hs.marked x e) (ha.sheet x hx) with h|⟨l,h⟩
    · have hg : poly Finset.univ u 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
        sub_ne_zero.mpr (hu i).symm
      refine ⟨j,fun i _ => h.symm ▸ (hu i).symm,?_⟩
      refine start_charts hn hA hB ha.cont hx h (tendsto_pi_nhds.mp hX j) (hu j)
        (div_ne_zero one_ne_zero hg) (coefficient_near hX _ hg (differentiable_const _)) ?_
      intro i z
      rw [ratio,← mul_div_assoc,mul_one]
    have hg : poly (Finset.univ.erase l) u (u l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i m =>
      sub_ne_zero.mpr fun e => (Finset.mem_erase.mp m).1 (hi e.symm)
    exact ⟨l,fun i hi' e' => hi' (hi (e'.symm.trans h)),
      finish_charts hk hA hB ha.cont hx h (tendsto_pi_nhds.mp hX l) (hu l)
        (div_ne_zero (hu l) hg) (coefficient_near hX _ hg differentiable_id) (fun i => ratio_tip (X i) l)⟩
  obtain ⟨hz,hy,hg⟩ := base_near hX ha (hs.inside hx e) e
  have hp := (ratio_nonzero (x := u) (p := a.z x)
    (by rw [← ha.sheet _ hx];exact pow_ne_zero _ hy)).2
  exact ⟨j,fun i _ => sub_ne_zero.mp (Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)),
    regular_charts hn hA hB (hs.inside hx e) e ha.cont (ha.lift x (hs.inside hx e) hy) hz hy hg⟩


end Broken
end HeunSpectralTrees.LowContact.Motion
