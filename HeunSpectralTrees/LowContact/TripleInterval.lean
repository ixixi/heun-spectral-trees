module

public import HeunSpectralTrees.LowContact.TripleOutside

@[expose] public section

/-! # A common interval of width less than four for the three lifts -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {Q : Fin (4+1) → ℂ} {i : Fin (4+1)}

theorem triple_interval (hQ : Good Q) (hg : ∀ j, LowRadial.gap Q j < π)
    (h : LowRadial.gap Q i = 0) (h' : LowRadial.gap Q (i+1) = 0) :
    ∃ l u : ℝ, u-l < 4 ∧ ∀ m, m=i ∨ m=i+1 ∨ m=i+1+1 →
      ∀ t ∈ core, l ≤ totalAngle Q m t ∧ totalAngle Q m t ≤ u := by
  obtain ⟨a,⟨a₁,a₂⟩,ha⟩ := tied_bound hQ h
  obtain ⟨b,⟨b₁,b₂⟩,hb⟩ := tied_bound hQ h'
  obtain ⟨c,⟨c₁,c₂⟩,hc⟩ := tie_outer hQ h h'
  obtain ⟨l,u,hw,hr⟩ := triple_outside hQ hg h h'
  refine ⟨a+b+c+l,a+b+c+3+u,by linarith,?_⟩
  intro m hm t ht
  obtain ⟨d₁,d₂⟩ := hr t ht m hm
  rw [totalAngle,cyclic_five _ i]
  rcases hm with rfl|rfl|rfl
  · obtain ⟨e₁,e₂⟩ := (ha t ht).1
    obtain ⟨f₁,f₂⟩ := (hc t ht).1
    rw [bank_self hQ m ht]
    constructor <;> linarith
  · obtain ⟨e₁,e₂⟩ := (ha t ht).2
    obtain ⟨f₁,f₂⟩ := (hb t ht).1
    rw [bank_self hQ (i+1) ht]
    constructor <;> linarith
  obtain ⟨e₁,e₂⟩ := (hc t ht).2
  obtain ⟨f₁,f₂⟩ := (hb t ht).2
  rw [bank_self hQ (i+1+1) ht]
  constructor <;> linarith

open Finite.Low

theorem phase_step {a b : ℝ} (hp : Prescribed none Q) (h : LowRadial.gap Q i = 0)
    (ha : Phase (normalizedW Q i) (a/4))
    (hb : Phase (normalizedW Q (i+1)) (b/4)) (hl : -4 < b-a) (hu : b-a < 4) :
    b-a = 2 := by
  have hd := hb.div ha
  rw [← sub_div] at hd
  have he := normalized_required (by decide) hp h
  simp only [Nat.cast_ofNat] at he
  exact phase_unique hd he (by norm_num) hl hu (by norm_num) (by norm_num)

theorem no_initial_triple (hQ : Good Q) (hg : ∀ j, LowRadial.gap Q j < π)
    (hp : Prescribed none Q) (h : LowRadial.gap Q i = 0) :
    LowRadial.gap Q (i+1) ≠ 0 := by
  intro h'
  obtain ⟨l,u,hw,hr⟩ := triple_interval hQ hg h h'
  have hw' : u-l < ((4:ℕ):ℝ) := by simpa using hw
  obtain ⟨a,ha,ha₁,ha₂⟩ := phase_interval (by decide) hQ hw' (hr i (.inl rfl))
  obtain ⟨b,hb,hb₁,hb₂⟩ := phase_interval (by decide) hQ hw' (hr (i+1) (.inr (.inl rfl)))
  obtain ⟨c,hc,hc₁,hc₂⟩ := phase_interval (by decide) hQ hw' (hr (i+1+1) (.inr (.inr rfl)))
  simp only [Nat.cast_ofNat] at ha hb hc
  have he := phase_step hp h ha hb (by linarith) (by linarith)
  have he' := phase_step hp h' hb hc (by linarith) (by linarith)
  linarith

end Broken
end HeunSpectralTrees.LowContact.Motion
