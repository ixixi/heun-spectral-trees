module

public import HeunSpectralTrees.Finite.HighFourier
public import HeunSpectralTrees.Finite.HighTailBox

@[expose] public section

/-! # Adjacent-sector estimates imply the orientation of the full cycle -/

namespace HeunSpectralTrees.Finite.High

open scoped Real

variable {k : ℕ}

def Aligned (x : Sectors k) (I f : Fin (k+1) → ℂ) (d : Fin (k+1) → ℝ) : Prop :=
  ∀ i : Fin (k+1), ∃ v : Trace x (i+1) i, ∃ a : SectorField v, ∃ g : MeanMode a.levels,
    Nonempty (Expansion a g) ∧ a.right.observed = f i*((d (i+1):ℂ)*I (i+1)) ∧
      a.left.observed = f i*((d i:ℂ)*I i)

theorem high_of_fourier {x : Sectors k} {r : Fin 6}
    (hr : (constants r).HasOrder k) (hv : Verified r (constants r).initial)
    {S I f : Fin (k+1) → ℂ}
    (hs : ∀ j, S (j+1)-S j = -2*Complex.I*(↑(Real.sin (π/k)) : ℂ)*I j)
    (hf : ∀ i, f i ≠ 0) (step : ∀ i, f (i+1) = f i*frameStep k)
    {d : Fin (k+1) → ℝ} (hd : ∀ j, 0 < d j) (h : Aligned x I f d) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon S := by
  apply high_of_close x.hk hs hf step hd
  intro i
  obtain ⟨v,a,g,⟨e⟩,h₁,h₂⟩ := h i
  rw [← h₁,← h₂]
  apply a.fourier_close g e _ hr hv
  intro he
  have h01 := congrArg Fin.val (show (1:Fin (k+1)) = 0 from
    add_left_cancel (show i+1 = i+0 by simpa using he))
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by have := x.hk; omega)] at h01
  omega

theorem high_ge32_of_fourier {x : Sectors k} (hk : 32 ≤ k)
    {S I f : Fin (k+1) → ℂ}
    (hs : ∀ j, S (j+1)-S j = -2*Complex.I*(↑(Real.sin (π/k)) : ℂ)*I j)
    (hf : ∀ i, f i ≠ 0) (step : ∀ i, f (i+1) = f i*frameStep k)
    {d : Fin (k+1) → ℝ} (hd : ∀ j, 0 < d j) (h : Aligned x I f d) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon S :=
  high_of_fourier (last_order hk) Generated.row5_root hs hf step hd h

end HeunSpectralTrees.Finite.High
