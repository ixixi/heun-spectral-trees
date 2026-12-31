module

public import HeunSpectralTrees.Selection.ScaledRoots
public import Mathlib.Topology.Order.Compact

/-!
# Escape and finite limits of extremal zeros
-/

@[expose] public noncomputable section

open Polynomial Filter Topology

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {A : ℕ → Operator k} {B : Operator k}
  {S : ℕ → ℂ[X]} {z b t : ℕ → ℂ} {w a : ℂ}

theorem tendsto_moving_eval {p : ℕ → ℂ[X]} {q : ℂ[X]} {d : ℕ}
    (hp : ∀ i, (p i).natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hc : ∀ l ≤ d, Tendsto (fun i ↦ (p i).coeff l) atTop (𝓝 (q.coeff l)))
    (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun i ↦ (p i).eval (z i)) atTop (𝓝 (q.eval w)) := by
  have h (f : ℂ[X]) (hf : f.natDegree ≤ d) (x : ℂ) :
      f.eval x = ∑ l ∈ Finset.range (d+1), f.coeff l * x^l := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf)]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  simp_rw [h _ (hp _), h _ hq]
  exact tendsto_finsetSum _ fun l hl ↦
    (hc l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).mul (hz.pow _)

theorem tendsto_lower_sum {q : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (hc : ∀ j ∈ Finset.Icc 1 k, Tendsto (fun i ↦ q i j) atTop (𝓝 (c j))) :
    Tendsto (fun i ↦ ∑ j ∈ (Finset.Icc 1 k).erase k,
      q i j * rootCost (S i).natDegree j k) atTop (𝓝 0) := by
  have hzero : (∑ _j ∈ (Finset.Icc 1 k).erase k, (0 : ℝ)) = 0 := by simp
  rw [← hzero]
  refine tendsto_finsetSum _ fun j hj ↦ ?_
  have hj' := Finset.mem_of_mem_erase hj
  have hjk := lt_of_le_of_ne (Finset.mem_Icc.mp hj').2 (Finset.ne_of_mem_erase hj)
  simpa only [mul_zero] using (hc j hj').mul (tendsto_rootCost hd hjk)

theorem extremal_no_escape
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) = b i • ((X - C (t i)) * S i))
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (hr : ∀ i, (S i).eval (z i) = 0)
    (hm : ∀ i, (S i).rootSet ℂ ⊆ Metric.closedBall 0 ‖z i‖)
    (hz : Tendsto (fun i ↦ ‖z i‖) atTop atTop) : False := by
  have hc (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :=
    (tendsto_scaled_eval (fun i ↦ (A i).degree_le j hj) (ha j hj) hz).norm
  have hk := hc k (Finset.mem_Icc.mpr ⟨B.pos, le_rfl⟩)
  rw [B.top_coeff, norm_one] at hk
  apply not_le.mpr (zero_lt_one : (0 : ℝ) < 1)
  refine le_of_tendsto_of_tendsto hk (tendsto_lower_sum hd hc) ?_
  filter_upwards [hd.eventually (eventually_ge_atTop k), he,
    hz.eventually (eventually_gt_atTop 0)] with i hi he' hi'
  exact extremal_scaled_bound hi he' (hr i) (norm_pos_iff.mp hi') (hm i)

/-- The bound is uniform in i on a tail. No control of the moving right hand
side b or of the eigenvalue t is needed. -/
theorem roots_eventually_bounded
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) = b i • ((X - C (t i)) * S i))
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l))) :
    ∃ R : ℝ, ∀ᶠ i in atTop, (S i).rootSet ℂ ⊆ Metric.closedBall 0 R := by
  by_contra h
  have hex (n : ℕ) : ∃ i, n ≤ i ∧ ∃ v : ℂ, (S i).eval v = 0 ∧
      (S i).rootSet ℂ ⊆ Metric.closedBall 0 ‖v‖ ∧ (n : ℝ) ≤ ‖v‖ := by
    have hh : ¬ ∀ i ≥ n, (S i).rootSet ℂ ⊆ Metric.closedBall 0 (n : ℝ) :=
      fun h' ↦ h ⟨n, eventually_atTop.mpr ⟨n,h'⟩⟩
    replace hh := not_forall.mp hh
    obtain ⟨i, hi'⟩ := hh
    obtain ⟨hi,h'⟩ := not_imp.mp hi'
    obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp h'
    obtain ⟨v, hv, hmax⟩ := ((S i).rootSet_finite ℂ).isCompact.exists_isMaxOn
      ⟨x,hx⟩ continuous_norm.continuousOn
    rw [mem_rootSet, coe_aeval_eq_eval] at hv
    refine ⟨i, hi, v, hv.2, ?_, ?_⟩
    · intro y hy
      simpa only [Metric.mem_closedBall, dist_zero_right] using (isMaxOn_iff.mp hmax y hy : ‖y‖ ≤ ‖v‖)
    · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx'
      exact hx'.le.trans (isMaxOn_iff.mp hmax x hx)
  choose φ hφ v hv hv' hv'' using hex
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  exact extremal_no_escape (A := A ∘ φ) (S := S ∘ φ) (b := b ∘ φ) (t := t ∘ φ)
    (B := B) (z := v) (hd.comp hφ') (hφ'.eventually he)
    (fun j hj l hl ↦ (ha j hj l hl).comp hφ') hv hv'
    (tendsto_atTop_mono hv'' tendsto_natCast_atTop_atTop)

/-- A finite limit of extremal roots, for any fixed center, is a root of
the limiting leading polynomial. -/
theorem extremal_limit_root
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) = b i • ((X - C (t i)) * S i))
    (ha : ∀ j ∈ Finset.Icc 1 k, ∀ l ≤ j+1,
      Tendsto (fun i ↦ ((A i).Q j).coeff l) atTop (𝓝 ((B.Q j).coeff l)))
    (hr : ∀ i, (S i).eval (z i) = 0)
    (hm : ∀ i, (S i).rootSet ℂ ⊆ Metric.closedBall a ‖z i-a‖)
    (hz : Tendsto z atTop (𝓝 w)) : (B.Q k).eval w = 0 := by
  have hc (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :=
    (tendsto_moving_eval (fun i ↦ (A i).degree_le j hj) (B.degree_le j hj) (ha j hj) hz).norm
  have hradius := (hz.sub (tendsto_const_nhds (x := a))).norm
  have hsum := tendsto_lower_sum hd (fun j hj ↦ (hc j hj).mul (hradius.pow (k-j)))
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto (hc k (Finset.mem_Icc.mpr ⟨B.pos, le_rfl⟩)) hsum ?_
  filter_upwards [hd.eventually (eventually_ge_atTop k), he] with i hi he'
  refine (extremal_leading_bound hi he' (hr i) (hm i)).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ le_of_eq ?_
  rw [rootCost_mul_pow]
  ac_rfl

end HeunSpectralTrees.Selection
