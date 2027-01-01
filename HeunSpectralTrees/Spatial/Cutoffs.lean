module

public import HeunSpectralTrees.Spatial.Tails
public import HeunSpectralTrees.Spatial.Separation

@[expose] public section

/-! # Objective for one cutoff and two ordered cutoffs -/

namespace HeunSpectralTrees.Spatial

open Set

noncomputable section

def normalized (k : ℕ) (e w : ℝ) := tail k e w / tailScale k w ^ 2

def cutValue (k : ℕ) (e A r v : ℝ) :=
  peak A (tailScale k v / tailScale k r) (normalized k e r) (normalized k e v)

/-- The replacement of the endpoint-shift term by a rational upper bound. -/
def shift (k : ℕ) := (3691:ℝ) / (1000*k^3)

def angularUpper (k : ℕ) :=
  let n := (k:ℝ)+1
  (300*n^3-986*n^2+500*n+2000)/(150*n^3)

structure CutBound (k : ℕ) (e A price : ℝ) : Prop where
  single : ∀ r ∈ Ico 0 ((k:ℝ)+1), A*normalized k e r + shift k ≤ 4*price
  double : ∀ r ∈ Ico 0 ((k:ℝ)+1), ∀ v ∈ Ico r ((k:ℝ)+1),
    cutValue k e A r v + shift k ≤ 4*price

variable {k : ℕ} {e A B U g V r v price : ℝ}

theorem normalized_nonneg (he : 0 ≤ e) (hr : r ∈ Ico 0 ((k:ℝ)+1)) :
    0 ≤ normalized k e r :=
  div_nonneg (tail_nonneg he ⟨hr.1,hr.2.le⟩) (sq_nonneg _)

theorem cutValue_mono (he : 0 ≤ e) (hr : r ∈ Ico 0 ((k:ℝ)+1))
    (hv : v ∈ Ico r ((k:ℝ)+1)) (h : A ≤ B) :
    cutValue k e A r v ≤ cutValue k e B r v := by
  have h₀ : v ∈ Ico 0 ((k:ℝ)+1) := ⟨hr.1.trans hv.1,hv.2⟩
  refine peak_mono h ?_ (normalized_nonneg he h₀)
  have h₁ := scale_pos hr.2
  have h₂ := scale_pos hv.2
  unfold normalized
  field_simp
  exact tail_anti he hr.1 hv.1 hv.2.le

theorem CutBound.mono (h : CutBound k e B price) (he : 0 ≤ e) (hA : A ≤ B) :
    CutBound k e A price where
  single r hr := (add_le_add_left (mul_le_mul_of_nonneg_right hA
    (normalized_nonneg he hr)) _).trans (h.single r hr)
  double r hr v hv := (add_le_add_left (cutValue_mono he hr hv hA) _).trans (h.double r hr v hv)

theorem of_envelope (he : 0 ≤ e) (ha : 0 ≤ A) (hu : 0 < U) (hv : 0 ≤ V)
    (hprice : A*U+V+shift k ≤ 4*price)
    (henv : ∀ w ∈ Ico 0 ((k:ℝ)+1), Envelope A U g V (tailScale k w) (tail k e w)) :
    CutBound k e A price := by
  constructor
  · intro r hr
    exact (add_le_add_left (peak_round ha hv (scale_pos hr.2) (henv r hr)) _).trans hprice
  · intro r hr v hw
    have h₀ : v ∈ Ico 0 ((k:ℝ)+1) := ⟨hr.1.trans hw.1,hw.2⟩
    have h := peak_bound ha hu (scale_pos hr.2) (scale_pos hw.2)
      (scale_le_one k h₀.1) (tail_nonneg he ⟨h₀.1,h₀.2.le⟩) (henv r hr) (henv v h₀)
    exact (add_le_add_left h _).trans hprice

end
end HeunSpectralTrees.Spatial
