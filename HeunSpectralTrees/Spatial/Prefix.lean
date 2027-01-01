module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # From prefix integrals to mixtures of cutoff functions

An integrable test function can be signed. Multiplication by a
nonnegative tail preserves nonpositivity of its integral whenever
the integral of the test on each initial ray is nonpositive.
-/

namespace HeunSpectralTrees.Spatial

open Set MeasureTheory

noncomputable section

theorem prefix_fubini {f q : ℝ → ℝ} (hf : Integrable f) (hq : Integrable q) :
    (∫ x, f x * ∫ y in Ici x, q y) = ∫ y, (∫ x in Iic y, f x) * q y := by
  let K := fun x y : ℝ => if x ≤ y then f x*q y else 0
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    have h := (hf.mul_prod hq).indicator (measurableSet_le measurable_fst measurable_snd)
    refine h.congr (ae_of_all _ fun z => ?_)
    rcases z with ⟨x,y⟩
    simp [K,Set.indicator]
  have hl (x : ℝ) : (∫ y, K x y) = f x * ∫ y in Ici x, q y := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ici]
    simp [K,Set.indicator]
  have hr (y : ℝ) : (∫ x, K x y) = (∫ x in Iic y, f x) * q y := by
    rw [← integral_mul_const, ← integral_indicator measurableSet_Iic]
    simp [K,Set.indicator]
  simpa only [hl,hr] using (integral_integral_swap (f := K) hK)

def IsTail (a : ℝ → ℝ) : Prop :=
  ∃ q : ℝ → ℝ, Integrable q ∧ (∀ t, 0 ≤ q t) ∧ (∀ x, a x = ∫ y in Ici x, q y)

theorem IsTail.test {a f : ℝ → ℝ} (ha : IsTail a) (hf : Integrable f)
    (hp : ∀ y : ℝ, (∫ x in Iic y, f x) ≤ 0) : (∫ x, f x*a x) ≤ 0 := by
  obtain ⟨q,hq,hq₀,he⟩ := ha
  simp only [he,prefix_fubini hf hq]
  exact integral_nonpos fun y => mul_nonpos_of_nonpos_of_nonneg (hp y) (hq₀ y)

structure Bounded (a : ℝ → ℝ) : Prop where
  measurable : Measurable a
  bound : ∃ M : ℝ, ∀ x, ‖a x‖ ≤ M

namespace Bounded

variable {a b w : ℝ → ℝ}

theorem const (c : ℝ) : Bounded (fun _ => c) :=
  ⟨measurable_const,⟨‖c‖,fun _ => le_rfl⟩⟩

theorem mul (ha : Bounded a) (hb : Bounded b) : Bounded (fun x => a x*b x) := by
  obtain ⟨M,hM⟩ := ha.bound
  obtain ⟨N,hN⟩ := hb.bound
  refine ⟨ha.measurable.mul hb.measurable,M*N,fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hM x) (hN x) (norm_nonneg _) ((norm_nonneg _).trans (hM x))

theorem add (ha : Bounded a) (hb : Bounded b) : Bounded (fun x => a x+b x) := by
  obtain ⟨M,hM⟩ := ha.bound
  obtain ⟨N,hN⟩ := hb.bound
  exact ⟨ha.measurable.add hb.measurable,M+N,
    fun x => (norm_add_le _ _).trans (add_le_add (hM x) (hN x))⟩

theorem integral (ha : Bounded a) (hw : Integrable w) : Integrable (fun x => w x*a x) := by
  obtain ⟨M,hM⟩ := ha.bound
  exact hw.mul_bdd ha.measurable.aestronglyMeasurable (ae_of_all _ hM)

end Bounded

def spike (d : ℝ → ℝ) (y x : ℝ) := (Iic y).indicator (fun _ => 1/d y) x

theorem spike_bounded (d : ℝ → ℝ) (y : ℝ) : Bounded (spike d y) := by
  refine ⟨measurable_const.indicator measurableSet_Iic,‖1/d y‖,fun x => ?_⟩
  by_cases h : x ∈ Iic y
  · simp [spike,indicator_of_mem h]
  · simp [spike,indicator_of_notMem h]

theorem spike_integral (d : ℝ → ℝ) (f : ℝ → ℝ) (y : ℝ) :
    (∫ x, f x*spike d y x) = (∫ x in Iic y, f x) / d y := by
  rw [← integral_div, ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases h : x ∈ Iic y
  · simp [spike, indicator_of_mem h, div_eq_mul_inv]
  · simp [spike, indicator_of_notMem h]

end
end HeunSpectralTrees.Spatial
