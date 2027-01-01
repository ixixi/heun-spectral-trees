module

public import HeunSpectralTrees.LowRadial.Trace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # Positivity of every interval, including the final unbounded interval -/

namespace HeunSpectralTrees.LowRadial
open MeasureTheory Set Filter Topology
noncomputable section

variable {k : ℕ} {d : ℕ → ℝ} {u : ℝ → ℝ} {xs : List ℕ} {a : ℝ}

theorem density_pos {X : Fin (k+1) → ℝ} (hn : ∀ j, X j ≠ 0)
    {t : ℝ} (ht : t ≠ 0) (h : ∀ j, t ≠ X j) : 0 < axisDensity X t := by
  refine mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht) _) (Finset.prod_pos ?_)
  intro j _
  apply Real.rpow_pos_of_pos
  exact abs_pos.mpr (sub_ne_zero.mpr fun e => h j ((div_eq_one_iff_eq (hn j)).mp e.symm))

theorem density_ae {X : Fin (k+1) → ℝ} (hn : ∀ j, X j ≠ 0) :
    (∀ᵐ t ∂volume, 0 < axisDensity X t) ∧ ∀ᵐ t ∂volume, 0 < axisDensity X (-t) := by
  have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp)
  have hall (Y : Fin (k+1) → ℝ) : ∀ᵐ t ∂volume, ∀ j, t ≠ Y j :=
    ae_all_iff.mpr fun _ => ae_iff.mpr (by simp)
  constructor
  · filter_upwards [h0,hall X] with t ht h
    exact density_pos hn ht h
  · filter_upwards [h0,hall (-X)] with t ht h
    exact density_pos hn (neg_ne_zero.mpr ht) fun j e => h j (neg_eq_iff_eq_neg.mp e)

theorem open_integral_pos (hu : Integrable u) (hp : ∀ᵐ t ∂volume, 0 < u t)
    {s : Set ℝ} (ho : IsOpen s) (hne : s.Nonempty) : 0 < ∫ t in s, u t := by
  have ha : ∀ᵐ t ∂volume.restrict s, 0 < u t := ae_restrict_of_ae hp
  rw [integral_pos_iff_support_of_nonneg_ae (ha.mono fun _ h => h.le) hu.integrableOn]
  have he : Function.support u =ᵐ[volume.restrict s] univ := by
    filter_upwards [ha] with t ht
    simp [Function.mem_support,ht.ne']
  rw [measure_congr he,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact ho.measure_pos volume hne

theorem lengths_pos (h : Increasing d a xs) (hu : Integrable u)
    (hp : ∀ᵐ t ∂volume, 0 < u t) (j : ℕ) : 0 < lengths d u a xs j := by
  induction xs generalizing a j with
  | nil =>
    rw [lengths]
    exact open_integral_pos hu hp isOpen_Ioi nonempty_Ioi
  | cons z zs ih =>
    cases j with
    | zero =>
      rw [lengths]
      exact open_integral_pos hu hp isOpen_Ioo (nonempty_Ioo.mpr h.cons.1)
    | succ j =>
      rw [lengths]
      exact ih h.cons.2 j

end
end HeunSpectralTrees.LowRadial
