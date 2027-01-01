module

public import HeunSpectralTrees.LowRadial.Axis
public import HeunSpectralTrees.LowRadial.Initial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! # Successive crossing phases on one ordered ray -/

namespace HeunSpectralTrees.LowRadial
open MeasureTheory Set HeunSpectralTrees.Finite.Low
noncomputable section

variable {k : ℕ} {d : ℕ → ℝ} {u : ℝ → ℝ} {xs : List ℕ} {a : ℝ}

/-- The first length starts at a, the last runs to infinity. -/
def lengths (d : ℕ → ℝ) (u : ℝ → ℝ) : ℝ → List ℕ → ℕ → ℝ
  | a, [], _ => ∫ t in Ioi a, u t
  | a, z :: _, 0 => ∫ t in Ioo a (d z), u t
  | _, z :: zs, n+1 => lengths d u (d z) zs n

def steps (d : ℕ → ℝ) (inc : ℕ → ℤ) (xs : List ℕ) (t : ℝ) :=
  ∑ j ∈ xs.toFinset, if d j < t then inc j else 0

def trace (k : ℕ) (d : ℕ → ℝ) (u : ℝ → ℝ) (inc : ℕ → ℤ) (xs : List ℕ) (b : ℤ)
    (t : ℝ) := phase k (b + steps d inc xs t) * (u t:ℂ)

def Increasing (d : ℕ → ℝ) (a : ℝ) (xs : List ℕ) :=
  (∀ i ∈ xs, a < d i) ∧ xs.Pairwise (fun i j => d i < d j)

theorem Increasing.cons {z : ℕ} (h : Increasing d a (z::xs)) :
    a < d z ∧ Increasing d (d z) xs := by
  exact ⟨h.1 z (by simp),List.pairwise_cons.mp h.2⟩

theorem Increasing.nodup (h : Increasing d a xs) : xs.Nodup := by
  exact h.2.imp fun h' e => (ne_of_lt h') (congrArg d e)

theorem trace_before (h : Increasing d a xs) (k : ℕ) (u : ℝ → ℝ) (inc : ℕ → ℤ)
    (b : ℤ) {t : ℝ} (ht : t ≤ a) : trace k d u inc xs b t = phase k b * u t := by
  have hs : steps d inc xs t = 0 := Finset.sum_eq_zero fun i hi =>
    ite_eq_right (not_lt.mpr (ht.trans (h.1 i (List.mem_toFinset.mp hi)).le))
  rw [trace,hs,add_zero]

theorem trace_head {z : ℕ} (h : Increasing d a (z::xs)) (k : ℕ) (u : ℝ → ℝ)
    (inc : ℕ → ℤ) (b : ℤ) {t : ℝ} (ht : t ≤ d z) :
    trace k d u inc (z::xs) b t = phase k b * u t := by
  have hs : steps d inc (z::xs) t = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply ite_eq_right
    rcases List.mem_cons.mp (List.mem_toFinset.mp hi) with e|e
    · exact not_lt.mpr (e.symm ▸ ht)
    · exact not_lt.mpr (ht.trans (h.cons.2.1 i e).le)
  rw [trace,hs,add_zero]

theorem trace_after {z : ℕ} (h : Increasing d a (z::xs)) (k : ℕ) (u : ℝ → ℝ)
    (inc : ℕ → ℤ) (b : ℤ) {t : ℝ} (ht : d z < t) :
    trace k d u inc (z::xs) b t = trace k d u inc xs (b+inc z) t := by
  have hn : z ∉ xs.toFinset := by
    simpa using (List.nodup_cons.mp h.nodup).1
  rw [trace,trace,steps,steps,List.toFinset_cons,Finset.sum_insert hn,ite_eq_left ht,add_assoc]

theorem trace_integrable (hu : Integrable u) (k : ℕ) (d : ℕ → ℝ) (inc : ℕ → ℤ)
    (xs : List ℕ) (b : ℤ) : Integrable (trace k d u inc xs b) := by
  have hm : Measurable (fun t => phase k (b + steps d inc xs t)) := by
    apply (measurable_of_countable (phase k)).comp
    unfold steps
    exact measurable_const.add (Finset.measurable_fun_sum _ fun j _ =>
      Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hm' := hm.aestronglyMeasurable (μ := volume)
  apply hu.norm.mono' (hm'.mul hu.ofReal.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun t => by
    have hv (n : ℤ) : ‖phase k n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp [hv]

end
end HeunSpectralTrees.LowRadial
