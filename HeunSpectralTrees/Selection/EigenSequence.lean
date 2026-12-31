module

public import HeunSpectralTrees.Band.Scaling
public import HeunSpectralTrees.Selection.Balance

/-!
# Lifting moving characteristic roots to eigenpolynomials of exact degree
-/

@[expose] public noncomputable section

open Polynomial Filter Topology

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {A : ℕ → Operator k} {B : Operator k} {N : ℕ → ℕ} {t : ℕ → ℂ}

theorem tendsto_separationCost
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l))) :
    Tendsto (fun i ↦ (A i).separationCost) atTop (𝓝 B.separationCost) := by
  refine tendsto_finsetSum _ fun j hj ↦ ?_
  exact (Complex.continuous_re.continuousAt.tendsto.comp
    (ha j (Finset.mem_of_mem_erase hj) (j+1) le_rfl)).abs

theorem eventually_exact
    (hN : Tendsto N atTop atTop)
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l))) :
    ∀ᶠ i in atTop, (A i).lambda (N i) ≠ 0 ∧
      ∀ m < N i, ((A i).lambda m).re < ((A i).lambda (N i)).re := by
  have hcost := (tendsto_separationCost ha).eventually_le_const
    (lt_add_one B.separationCost)
  filter_upwards [hcost, hN.eventually
    (Operator.uniform_separation (k := k) (B.separationCost+1))] with i hi hi'
  exact hi' _ hi

theorem exists_eigen_sequence
    (hN : Tendsto N atTop atTop)
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (ht : ∀ᶠ i in atTop, ((A i).matrix (N i)).charpoly.IsRoot (t i)) :
    ∃ S : ℕ → ℂ[X], (∀ᶠ i in atTop, (S i).natDegree = N i) ∧
      ∀ᶠ i in atTop, (A i).differential (S i) =
        (A i).lambda (S i).natDegree • ((X - C (t i)) * S i) := by
  classical
  let P (i : ℕ) (p : ℂ[X]) := p ≠ 0 ∧ p.natDegree = N i ∧
    (A i).differential p = (A i).lambda (N i) • ((X - C (t i)) * p)
  have hex : ∀ᶠ i in atTop, ∃ p, P i p := by
    filter_upwards [eventually_exact hN ha, ht] with i hi hi'
    exact ((A i).charpoly_root_iff_exact hi.1 hi.2 _).mp hi'
  let S (i : ℕ) := if h : ∃ p, P i p then h.choose else 0
  have hs : ∀ᶠ i in atTop, P i (S i) := by
    filter_upwards [hex] with i hi
    simp only [S, dite_eq_left hi]
    exact hi.choose_spec
  refine ⟨S, hs.mono fun _ hi ↦ hi.2.1, ?_⟩
  filter_upwards [hs] with i hi
  rw [hi.2.1]
  exact hi.2.2

theorem lambda_normalized
    (hN : Tendsto N atTop atTop)
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l))) :
    Tendsto (fun i ↦ (A i).lambda (N i) / (N i : ℂ)^k) atTop (𝓝 1) := by
  refine Operator.lambda_tendsto hN fun j hj ↦ ?_
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
  exact ⟨_,ha j (Finset.mem_Icc.mpr ⟨hj₁,hj₂.le⟩) (j+1) le_rfl⟩

end HeunSpectralTrees.Selection
