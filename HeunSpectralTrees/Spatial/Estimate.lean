module

public import HeunSpectralTrees.Spatial.Fourier
public import HeunSpectralTrees.Spatial.Sharp

@[expose] public section

/-! # The spatial lemma, with the printed constants -/

namespace HeunSpectralTrees.Spatial

open Real Phase Finite.High MeasureTheory

noncomputable section

def printed : Fin 6 → ℝ
  | 0 => 392842/1000000
  | 1 => 422431/1000000
  | 2 => 459001/1000000
  | 3 => 501756/1000000
  | 4 => 565365/1000000
  | 5 => 920000/1000000

theorem printed_upper (r : Fin 6) : rowPrice r ≤ printed r := by
  obtain ⟨r,hr⟩ := r
  interval_cases r <;> norm_num [rowPrice,printed]

variable {k : ℕ} (x : Sectors k) (a b : Choice k)

theorem table_denominator (r : Fin 6) (t : ℝ) : denominator x r t =
    23/10 + 13/25*x.mass.R t*(x.mass.R t - x.mass.h t/2) +
      ((constants r).d:ℝ)/2000*(x.mass.profile t).G := by
  have h := x.mass.hR t
  change 23/10 + 13/25*(x.mass.R t)^2*(1-x.mass.h t/x.mass.R t/2) +
    ((constants r).d:ℝ)/1000*(x.mass.profile t).G/2 = _
  field_simp
  ring

variable (hj : a.j ≠ b.j)
include hj

theorem W_exact (t : ℝ) :
    IsLeast {L : ℝ | 0 ≤ L ∧ ∀ (c : ℤ → ℂ) (E : ℝ) (z : ℂ),
      HasSum (fourierEnergy c) E →
      HasSum (action (width x a.j t) (width x b.j t) (a.amount x t) (b.amount x t) c) z →
          ‖z‖ ≤ L*√E} (W x a b t) :=
  exact_norm _ _ (width_pos x a.j t) (width_pos x b.j t) (width_pair x a.j hj t)

theorem spatial (r : Fin 6) (hr : (constants r).HasOrder k) :
    (∀ t, W x a b t ≤ 1526/1000*x.p t*(x.mass.profile t).D) ∧
    Integrable (fun t => W x a b t^2 / denominator x r t) ∧
    (∫ t, W x a b t^2 / denominator x r t)/4 ≤ printed r := by
  have h := W_integral x a b hj r hr
  exact ⟨W_pointwise x a b hj r hr,h.1,h.2.trans (printed_upper r)⟩

end
end HeunSpectralTrees.Spatial
