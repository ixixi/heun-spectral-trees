module

public import HeunSpectralTrees.Finite.LowContacts
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-! # Continuation over the finite ordered set of contact times -/

namespace HeunSpectralTrees.Finite.Low

open Set

theorem finite_continuation {C : Set ℝ} (hc : C.Finite) (P : ℝ → Prop)
    (h₀ : P 0)
    (hnext : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → (u = 0 ∨ u ∈ C) →
      (∀ t ∈ Ioo u v, t ∉ C) → P u → P v) :
    ∀ t ∈ Icc (0:ℝ) 1, P t := by
  intro t ht
  let U := insert 0 (insert t C) ∩ Icc 0 t
  have hU : U.Finite := ((hc.insert t).insert 0).inter_of_left _
  have hz : 0 ∈ U := ⟨mem_insert _ _,le_rfl,ht.1⟩
  have ht' : t ∈ U := ⟨mem_insert_of_mem _ (mem_insert _ _),ht.1,le_rfl⟩
  by_contra hn
  obtain ⟨v,⟨hv,hv'⟩,hmin⟩ := (hU.sep (fun v => ¬ P v)).exists_minimal ⟨t,ht',hn⟩
  have hv₀ : 0 < v := lt_of_le_of_ne hv.2.1 fun e => hv' (e ▸ h₀)
  obtain ⟨u,⟨hu,huv⟩,hmax⟩ := (hU.sep (· < v)).exists_maximal ⟨0,hz,hv₀⟩
  have hpu : P u := by
    by_contra he
    exact (not_le.mpr huv) (hmin ⟨hu,he⟩ huv.le)
  apply hv' (hnext u v hu.2.1 huv (hv.2.2.trans ht.2) ?_ ?_ hpu)
  · rcases mem_insert_iff.mp hu.1 with he|he
    · exact Or.inl he
    exact Or.inr ((mem_insert_iff.mp he).resolve_left (huv.trans_le hv.2.2).ne)
  intro r hr hrc
  have hr' : r ∈ U := ⟨mem_insert_of_mem _ (mem_insert_of_mem _ hrc),
    hu.2.1.trans hr.1.le,hr.2.le.trans hv.2.2⟩
  exact (not_le.mpr hr.1) (hmax ⟨hr',hr.2⟩ hr.1.le)

def Contact {ι : Type*} (X : ι → ℝ → ℂ) (t : ℝ) :=
  ∃ i j, i ≠ j ∧ SameDirection (X i t) (X j t)

theorem analytic_continuation {ι : Type*} [Fintype ι] (X : ι → ℝ → ℂ)
    (hx : ∀ j, AnalyticOnNhd ℝ (X j) (Icc 0 1))
    (hn : ∀ j, ∀ t ∈ Icc 0 1, X j t ≠ 0)
    (hi : ∀ j l, j ≠ l → ¬ SameDirection (X j 0) (X l 0))
    (P : ℝ → Prop) (h₀ : P 0)
    (hnext : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → (u = 0 ∨ Contact X u) →
      (∀ t ∈ Ioo u v, ¬ Contact X t) → P u → P v) :
    ∀ t ∈ Icc (0:ℝ) 1, P t := by
  apply finite_continuation (finite_contacts X hx hn hi) P h₀
  intro u v hu huv hv hs he hp
  apply hnext u v hu huv hv (hs.imp_right And.right) _ hp
  intro t ht hc
  exact he t ht ⟨⟨hu.trans ht.1.le,ht.2.le.trans hv⟩,hc⟩

end HeunSpectralTrees.Finite.Low
