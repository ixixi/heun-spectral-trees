module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Averages of arrays with moving sample points -/
@[expose] public noncomputable section
namespace HeunSpectralTrees

open Filter Topology Set

def meshPoint (n i : ℕ) : ℝ := i / ((n : ℝ)+1)

theorem mesh_gap (n i : ℕ) :
    meshPoint n (i+1) - meshPoint n i = 1 / ((n : ℝ)+1) := by
  simp [meshPoint, ← sub_div]

theorem mesh_le (n i : ℕ) : meshPoint n i ≤ meshPoint n (i+1) :=
  sub_nonneg.mp (by rw [mesh_gap]; positivity)

theorem sample_location {n : ℕ} (i : Fin (n+1)) :
    (i.val : ℝ) / n ∈ Icc (meshPoint n i) (meshPoint n (i.val+1)) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp [meshPoint, Fin.eq_zero i]
  have hi : (i.val : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
  unfold meshPoint
  constructor
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

theorem mesh_sum (n : ℕ) {f : ℝ → ℂ} (hf : Continuous f) :
    (∑ i : Fin (n+1), ∫ x in meshPoint n i..meshPoint n (i.val+1), f x) =
      ∫ x in (0 : ℝ)..1, f x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∫ x in meshPoint n i..meshPoint n (i+1), f x),
    intervalIntegral.sum_integral_adjacent_intervals (a := meshPoint n)
      (fun _ _ => hf.intervalIntegrable _ _)]
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  simp [meshPoint, div_self hn]

theorem mesh_error {n : ℕ} (v : Fin (n+1) → ℂ) {f : ℝ → ℂ} (hf : Continuous f)
    {ε : ℝ} (h : ∀ i : Fin (n+1), ∀ x ∈ Icc (meshPoint n i) (meshPoint n (i.val+1)),
      ‖v i - f x‖ ≤ ε) :
    ‖(∑ i, v i) / ((n : ℂ)+1) - ∫ x in (0 : ℝ)..1, f x‖ ≤ ε := by
  have hc (i : Fin (n+1)) : ‖v i / ((n : ℂ)+1) -
      ∫ x in meshPoint n i..meshPoint n (i.val+1), f x‖ ≤ ε / ((n : ℝ)+1) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := meshPoint n i) (b := meshPoint n (i.val+1)) (f := fun x => v i - f x)
      (C := ε) (by
        intro x hx
        rw [uIoc_of_le (mesh_le _ _)] at hx
        exact h i x ⟨hx.1.le, hx.2⟩)
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), intervalIntegral.integral_const, mesh_gap,
      abs_of_pos (by positivity : 0 < 1 / ((n : ℝ)+1)), Complex.real_smul] at hb
    simpa only [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, div_eq_mul_inv, one_mul, mul_comm _ (v i)] using hb
  rw [Finset.sum_div, ← mesh_sum n hf, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hc i)).trans ?_)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact le_of_eq (by field_simp)

theorem moving_average {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (v : ∀ a, Fin (N a+1) → ℂ) {f : ℝ → ℂ} (hf : Continuous f)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ i : ∀ r, Fin (N (φ r)+1), ∀ τ ∈ Icc (0:ℝ) 1,
      Tendsto (fun r => ((i r).val : ℝ) / N (φ r)) atTop (𝓝 τ) →
      Tendsto (fun r => v (φ r) (i r)) atTop (𝓝 (f τ))) :
    Tendsto (fun a => (∑ i, v a i) / ((N a : ℂ)+1)) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbound : ∀ᶠ a in atTop, ∀ i : Fin (N a+1),
      ∀ x ∈ Icc (meshPoint (N a) i) (meshPoint (N a) (i.val+1)),
        ‖v a i - f x‖ ≤ ε/2 := by
    by_contra hbad
    obtain ⟨φ,hφ,hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
    push Not at hfail
    choose i x hx hx' using hfail
    have hmem (r : ℕ) : ((i r).val : ℝ) / N (φ r) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rcases (N (φ r)).eq_zero_or_pos with he|he
      · simp [he]
      · rw [div_le_iff₀ (by positivity), one_mul, Nat.cast_le]
        exact Nat.le_of_lt_succ (i r).isLt
    obtain ⟨τ,hτ,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hmem
    have hv := h (φ ∘ ψ) (hφ.comp hψ) (fun r => i (ψ r)) τ hτ ht
    have hz := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (hN.comp (hφ.comp hψ).tendsto_atTop)
    have hxt : Tendsto (x ∘ ψ) atTop (𝓝 τ) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using ht.sub hz)
        (by simpa only [add_zero] using ht.add hz) ?_ ?_
      all_goals
        intro r
        have hs := sample_location (i (ψ r))
        have hg := mesh_gap (N (φ (ψ r))) (i (ψ r)).val
        simp only [Function.comp_apply]
        linarith only [hs.1, hs.2, (hx (ψ r)).1, (hx (ψ r)).2, hg]
    have hd := (hv.sub (hf.continuousAt.tendsto.comp hxt)).norm
    rw [sub_self, norm_zero] at hd
    obtain ⟨r,hr⟩ := (hd.eventually (gt_mem_nhds (half_pos hε))).exists
    exact (hx' (ψ r)).not_ge hr.le
  filter_upwards [hbound] with a ha
  rw [dist_eq_norm]
  exact (mesh_error (v a) hf ha).trans_lt (half_lt_self hε)

end HeunSpectralTrees
