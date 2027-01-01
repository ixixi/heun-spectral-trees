module

public import HeunSpectralTrees.Finite.LowTracked

@[expose] public section

/-! # Unchanged and exchanged branches through the next contact -/

namespace HeunSpectralTrees.Finite.Low

open Set LowRadial LowContact.Motion LowContact.Motion.Broken
open scoped Real

noncomputable section

variable {k : ℕ} {A : ℝ → Fin (k+1) → Arm} {X Q : ℝ → Fin (k+1) → ℂ} {C : ℂ}
  {u v : ℝ} {i : Fin (k+1)} {b : Bool}

def Nearer (b : Bool) (q : Fin (k+1) → ℂ) (i : Fin (k+1)) : Prop :=
  if b then (q i).re < (q (i+1)).re else (q (i+1)).re < (q i).re

theorem nearer_case (hk : 0 < k) {q : Fin (k+1) → ℂ} (hq : Good q) (hz : gap q i = 0) :
    ∃ b, Nearer b q i := by
  have h : (q i).re ≠ (q (i+1)).re := by
    intro he
    have hr : (jump i).re = 0 := by unfold jump; split_ifs <;> simp
    have ha : q i = q (i+1) + jump i := by
      apply Complex.ext
      · rw [Complex.add_re,hr,add_zero,he]
      rw [Complex.add_im,jump_im]
      unfold LowRadial.gap at hz
      linarith
    apply next_ne hk i
    apply hq.distinct
    change Complex.exp (q (i+1)) = Complex.exp (q i)
    rw [ha,Complex.exp_add,jump_exp,mul_one]
  exact (lt_or_gt_of_ne h).elim (fun ht => ⟨true,ht⟩) (fun ht => ⟨false,ht⟩)

def SingleContact (k : ℕ) : Prop :=
  ∀ q : Fin (k+1) → ℂ, Good q → (∀ j, gap q j < π) → Prescribed none q →
    ∀ i, gap q i = 0 → k = 4 ∧ ∀ j, j ≠ i → 0 < gap q j

def Returns (k : ℕ) : Prop :=
  k = 4 → ∀ (Q : ℝ → Fin (k+1) → ℂ) (u v : ℝ) (i : Fin (k+1)) (b : Bool),
    u < v → Continuous Q → gap (Q u) i = 0 → Nearer b (Q u) i →
    Prescribed none (Q u) → (∀ j, j ≠ i → 0 < gap (Q u) j) →
    InOrderOn (fun t => swapLog (Q t) i) u v →
    (∀ t ∈ Icc u v, Good (swapLog (Q t) i) ∧ (∀ j, gap (swapLog (Q t) i) j < π) ∧
      Prescribed (some (b,i)) (swapLog (Q t) i)) →
    ContactAt (tips (Q v)) → gap (Q v) i = 0 ∧ Nearer b (Q v) i

namespace PathData

variable (h : PathData X Q A C)
include h

theorem exchanged {u v : ℝ} (hv : Icc u v ⊆ unit) (huv : u < v)
    (ho : InOrderOn (fun t => swapLog (Q t) i) u v) (ha : Primary (A u) (Q u) C)
    (hz : gap (Q u) i = 0) (hr : Nearer b (Q u) i) :
    ∀ t ∈ Icc u v, Good (swapLog (Q t) i) ∧ (∀ j, gap (swapLog (Q t) i) j < π) ∧
      Matches (some (b,i)) (A t) (swapLog (Q t) i) C := by
  let σ := Equiv.swap i (i+1)
  have he (t : ℝ) (ht : t ∈ Icc u v) (j : Fin (k+1)) :
      Complex.exp (swapLog (Q t) i j) = X t (σ j) :=
    (swapLog_exp _ _ _).trans (h.logs t (hv ht) _)
  have hg := ho.good σ he (fun t ht => h.hi t (hv ht)) (fun t ht => h.hull t (hv ht))
  have hm := (matches_swap h.index ha.1 hz b hr (A u) C).mp ha.2
  intro t ht
  exact ⟨hg t ht,tip_gap (h.hull t (hv ht)) σ (he t ht) (ho.nonneg t ht),
    (matches_on h.index h.hs hv isPreconnected_Icc h.hc
      (swapLog_continuous h.hq i).continuousOn hg σ (fun s hs j => (he s hs j).symm)
      (left_mem_Icc.mpr huv.le) ht).mp hm⟩

theorem step_exchange (ret : Returns k) (h4 : k = 4) (hv : Icc u v ⊆ unit)
    (huv : u < v) (ho : InOrderOn (fun t => swapLog (Q t) i) u v)
    (ha : Primary (A u) (Q u) C) (hz : gap (Q u) i = 0)
    (hp : ∀ j, j ≠ i → 0 < gap (Q u) j) (hr : Nearer b (Q u) i) :
    Branch (A v) (Q v) C ∧ (ContactAt (X v) → Primary (A v) (Q v) C) := by
  have hx := h.exchanged hv huv ho ha hz hr
  have ht := right_mem_Icc.mpr huv.le
  obtain ⟨hgv,_,hmv⟩ := hx v ht
  refine ⟨Or.inr ⟨h4,i,b,hgv,hmv⟩,fun hc => ?_⟩
  have hp' := h.prescribed (hv (left_mem_Icc.mpr huv.le)) ha.2
  have hcv : tips (Q v) = X v := funext (h.logs v (hv ht))
  obtain ⟨hz',hr'⟩ := ret h4 Q u v i b huv h.hq hz hr hp' hp ho
    (fun t ht => ⟨(hx t ht).1,(hx t ht).2.1,h.prescribed (hv ht) (hx t ht).2.2⟩)
    (by rwa [hcv])
  have hg := (h.sorted (hv ht) (fun j => (gap_at_contact hz' j) ▸ (hgv.bounds j).1)).1
  exact ⟨hg,(matches_swap h.index hg hz' b hr' _ _).mpr hmv⟩

end PathData
end
end HeunSpectralTrees.Finite.Low
