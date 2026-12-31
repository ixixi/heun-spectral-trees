module

public import HeunSpectralTrees.Main.RayTransition
import Mathlib.Tactic.Ring

/-! # Vanishing boundary errors are stable under multiplication of cutoffs -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Set Filter Topology Metric

def vanishes (F : ℂ → ℂ) (g : ℕ → ℂ → ℂ) : Prop :=
  (∀ᶠ n in atTop, Integrable (fun z => F z * g n z) volume) ∧
  Tendsto (fun n => ∫ z, F z * g n z) atTop (𝓝 0)

variable {F M : ℂ → ℂ} {u v : ℕ → ℂ → ℂ}

theorem vanishes.add (hu : vanishes F u) (hv : vanishes F v) :
    vanishes F (fun n z => u n z + v n z) := by
  constructor
  · filter_upwards [hu.1,hv.1] with n hi hj
    simp only [mul_add]
    exact hi.add hj
  have he := hu.2.add hv.2
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [hu.1,hv.1] with n hi hj
  simp only [mul_add,integral_add hi hj]

theorem vanishes.neg (hu : vanishes F u) :
    vanishes F (fun n z => -u n z) := by
  simp only [vanishes,mul_neg,integral_neg]
  exact ⟨hu.1.mono fun _ h => h.neg,by simpa using hu.2.neg⟩

theorem vanishes.congr (hu : vanishes F u) (he : ∀ n z, u n z = v n z) :
    vanishes F v := (funext fun n => funext (he n) : u = v) ▸ hu

def boundedTest (u : ℕ → ℂ → ℂ) : Prop := ∀ n, Continuous (u n) ∧ ∀ z, ‖u n z‖ ≤ 1

theorem boundedTest.mul (hu : boundedTest u) (hv : boundedTest v) :
    boundedTest (fun n z => u n z * v n z) := by
  intro n
  refine ⟨(hu n).1.mul (hv n).1,fun z => ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((hv n).2 z)).trans ((hu n).2 z)

structure energyCut (F M : ℂ → ℂ) (u : ℕ → ℂ → ℂ) : Prop where
  smooth : ∀ n, ContDiff ℝ 1 (u n)
  range : ∀ n z, ∃ a ∈ Icc (0:ℝ) 1, u n z = a
  error : ∀ A, boundedTest A →
    vanishes F (fun n z => M z * holTest (u n) z * A n z)

theorem energyCut.bounded (hu : energyCut F M u) : boundedTest u := by
  refine fun n => ⟨(hu.smooth n).continuous,fun z => ?_⟩
  obtain ⟨a,ha,he⟩ := hu.range n z
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1]
  exact ha.2

theorem energyCut.mul (hu : energyCut F M u) (hv : energyCut F M v) :
    energyCut F M (fun n z => u n z * v n z) := by
  refine ⟨fun n => (hu.smooth n).mul (hv.smooth n),?_,?_⟩
  · intro n z
    obtain ⟨a,ha,he⟩ := hu.range n z
    obtain ⟨b,hb,hf⟩ := hv.range n z
    exact ⟨a*b,⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩,
      by rw [he,hf,Complex.ofReal_mul]⟩
  intro A hA
  refine ((hu.error _ (hv.bounded.mul hA)).add (hv.error _ (hu.bounded.mul hA))).congr ?_
  intro n z
  rw [hol_mul ((hu.smooth n).differentiable one_ne_zero z) ((hv.smooth n).differentiable one_ne_zero z)]
  ring

theorem energyCut.compl (hu : energyCut F M u) :
    energyCut F M (fun n z => 1 - u n z) := by
  refine ⟨fun n => contDiff_const.sub (hu.smooth n),?_,?_⟩
  · intro n z
    obtain ⟨a,ha,he⟩ := hu.range n z
    exact ⟨1-a,⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩,by rw [he,Complex.ofReal_sub,Complex.ofReal_one]⟩
  intro A hA
  refine (hu.error _ hA).neg.congr ?_
  intro n z
  have hd := (((hu.smooth n).differentiable one_ne_zero z).hasFDerivAt.const_sub (1:ℂ)).fderiv
  simp only [holTest,hd,neg_apply]
  ring

end HeunSpectralTrees.Energy
