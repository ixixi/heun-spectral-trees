module
public import HeunSpectralTrees.LowContact.SlitEdge
import Mathlib.Tactic.Linarith

/-! # The lower limiting value of the inverse fourth root -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set Filter
open scoped Topology ComplexConjugate

theorem lower_log {ι : Type*} {L : Filter ι} {f : ι → ℂ} {x : ℝ} (hx : 0 < x)
    (ht : Tendsto f L (𝓝 (-(x:ℂ)))) (hh : ∀ᶠ i in L, (f i).im < 0) :
    Tendsto (fun i => Complex.log (f i)) L (𝓝 (↑(Real.log x)-π*Complex.I)) := by
  have hc : Tendsto (fun i => conj (f i)) L (𝓝[{z : ℂ | 0 ≤ z.im}] (-(x:ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,hh.mono fun i hi => ?_⟩
    · simpa [Function.comp_def] using (Complex.continuous_conj.continuousAt.tendsto.comp ht)
    · change 0 ≤ (conj (f i)).im
      simpa using hi.le
  have hm := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := -(x:ℂ)) (by simpa using hx) (by simp)).comp hc
  have hs := Complex.continuous_conj.continuousAt.tendsto.comp hm
  rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg hx.le,map_add,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,mul_neg,← sub_eq_add_neg] at hs
  apply hs.congr'
  filter_upwards [hh] with i hi
  have he := (Complex.arg_neg_iff.mpr hi).trans pi_pos
  simp only [Function.comp_apply,Complex.log_conj _ he.ne,starRingEnd_self_apply]

theorem lower_pole {ι : Type*} {L : Filter ι} {f : ι → ℂ} {x : ℝ} (hx : 0 < x)
    (ht : Tendsto f L (𝓝 (-(x:ℂ)))) (hh : ∀ᶠ i in L, (f i).im < 0) :
    Tendsto (fun i => f i ^ (-((4:ℂ)⁻¹))) L
      (𝓝 ((↑(x^(-((4:ℝ)⁻¹))):ℂ)*turn (1/4))) := by
  have hv := (lower_log hx ht hh).mul_const (-((4:ℂ)⁻¹))
  have he := Complex.continuous_exp.continuousAt.tendsto.comp hv
  have h : Complex.exp ((↑(Real.log x)-π*Complex.I)* -((4:ℂ)⁻¹)) =
      (↑(x^(-((4:ℝ)⁻¹))):ℂ)*turn (1/4) := by
    rw [Complex.ofReal_cpow hx.le,Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
      Complex.ofReal_log hx.le,turn,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h] at he
  apply he.congr'
  filter_upwards [hh] with i hi
  have hn : f i ≠ 0 := fun e => by rw [e] at hi;simp at hi
  exact (Complex.cpow_def_of_ne_zero hn _).symm

end HeunSpectralTrees.LowContact
