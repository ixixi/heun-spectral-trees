module
public import HeunSpectralTrees.LowContact.Rim
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Straight segments cut off at a positive radius -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology


theorem scaled_edge (f : ℂ → ℂ) (T : ℂ) (a b : ℝ) :
    edge f (a*T) (b*T) = T * ∫ t in a..b, f (t*T) := by
  have he := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1)
    (fun t => f (t*T)) (b-a) a
  rw [mul_zero,zero_add,mul_one,sub_add_cancel,Complex.real_smul,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at he
  rw [← he,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [show side (a*T) (b*T) t = (↑((b-a)*t+a):ℂ)*T by unfold side;push_cast;ring]
  push_cast;ring

theorem edge_ground (f : ℂ → ℂ) (a b : ℝ) :
    edge f a b = ∫ t in a..b, f t := by simpa using scaled_edge f 1 a b

theorem moving_start {g : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hi : IntegrableOn g (Ioo 0 b)) :
    Tendsto (fun a => ∫ t in a..b, g t) (𝓝[>] 0) (𝓝 (∫ t in (0:ℝ)..b, g t)) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝[uIcc 0 b] 0) := by
    rw [uIcc_of_le hb.le]
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
      eventually_of_mem ((nhdsGT_basis_Ioc _).mem_of_mem hb) fun _ h => ⟨h.1.le,h.2⟩⟩
  have hc := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr hi) right_mem_uIcc
  have he := (hc _ left_mem_uIcc).tendsto.neg.comp ht
  simpa only [Function.comp_def,id_eq,intervalIntegral.integral_symm b,neg_neg] using he

end HeunSpectralTrees.LowContact.Hull
