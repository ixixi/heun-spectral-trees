module
public import HeunSpectralTrees.LowContact.Distances
public import HeunSpectralTrees.LowContact.Interior
public import HeunSpectralTrees.LowContact.ChordDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # One integrable majorant for every contracted edge -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set MeasureTheory

def weight (t : ℝ) := ‖beta (-((4:ℝ)⁻¹)) (-((4:ℝ)⁻¹)) t‖

theorem weight_integrable : Integrable weight pieceMeasure := by
  have h := beta_integrable (r := -((4:ℝ)⁻¹)) (s := -((4:ℝ)⁻¹))
    (f := fun _ => 1) (by norm_num) (by norm_num) continuousOn_const
  simp only [mul_one] at h
  exact h.norm

theorem pos_fourth_power (z : ℂ) : ‖z ^ ((4:ℂ)⁻¹)‖^4 = ‖z‖ := by
  rw [norm_fourth,← rpow_mul_natCast (norm_nonneg _)]
  norm_num

theorem neg_fourth_power (z : ℂ) : ‖z ^ (-((4:ℂ)⁻¹))‖^4 = ‖z‖⁻¹ := by
  rw [norm_neg_fourth,← rpow_mul_natCast (norm_nonneg _)]
  norm_num [Real.rpow_neg_one]

theorem weight_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    weight t ^ 4 * (t*(1-t)) = 1 := by
  rw [weight,beta,norm_mul,mul_pow,Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_ofNat,
    neg_fourth_power,neg_fourth_power,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ht.1.le,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
  have h₁ := ht.1
  have h₂ := sub_pos.mpr ht.2
  field_simp

variable {R : Finset ℂ} {s : Set ℂ} {w p q : ℂ} {f : ℂ → ℂ} {r t K : ℝ}

theorem norm_inside (w p q : ℂ) (hr : r ∈ Ioc (0:ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖inside w r (side p q t)‖ ≤ ‖p‖ + ‖q-p‖ + ‖w‖ := by
  have hr' : r ≤ 1 := by linarith [hr.2]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hr.1.le,
    Real.norm_of_nonneg (sub_nonneg.mpr hr')]
  apply add_le_add _ (mul_le_of_le_one_left (norm_nonneg _) hr')
  apply (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hr.1.le)).trans
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)

theorem norm_velocity (w p q : ℂ) (hr : r ∈ Ioc (0:ℝ) (1/2)) :
    ‖inside w r q-inside w r p‖ ≤ ‖q-p‖ := by
  rw [show inside w r q-inside w r p=(↑(1-r):ℂ)*(q-p) by unfold inside;ring,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (by linarith [hr.2] : 0 ≤ 1-r)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hr.1.le)

theorem uniform_edge_bound (hs : Convex ℝ s) (hw : w ∈ interior s) (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) (hR : ∀ P ∈ R, P ∉ interior s)
    (hedge : ∀ t ∈ Ioo (0:ℝ) 1, side p q t ∉ R) (hK : 0 ≤ K)
    (hf : ∀ z ∈ interior s, ‖f z‖^4 * distances R z ≤ K*‖z‖) :
    ∃ C : ℝ, ∀ r ∈ Ioc (0:ℝ) (1/2), ∀ t ∈ Ioo (0:ℝ) 1,
      ‖edgeForm f w p q r t‖ ≤ C * weight t := by
  obtain ⟨δ,hδ,h⟩ := uniform_lower hs hw hp hq hpq hR hedge
  let M := K * (‖p‖ + ‖q-p‖ + ‖w‖)
  have hM : 0 ≤ M := by unfold M;positivity
  let c := (M/δ)^((4:ℝ)⁻¹)
  have hc : 0 ≤ c := by unfold c;positivity
  have he : c^4=M/δ := by
    rw [show c=(M/δ)^((4:ℝ)⁻¹) from rfl,← rpow_mul_natCast (div_nonneg hM hδ.le)]
    norm_num
  refine ⟨‖q-p‖*c,fun r hr t ht => ?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have hz := inside_mem hs hw (side_mem hs hp hq ht') hr.1 (by linarith [hr.2])
  rw [edgeForm,norm_mul,mul_assoc]
  refine mul_le_mul (norm_velocity _ _ _ hr) ?_ (norm_nonneg _) (norm_nonneg _)
  have hwt : 0 ≤ weight t := norm_nonneg _
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg hc hwt)
  apply le_of_mul_le_mul_right _ (mul_pos hδ (mul_pos ht.1 (sub_pos.mpr ht.2)))
  rw [mul_pow,he,show M/δ*weight t^4*(δ*(t*(1-t)))=M/δ*δ*(weight t^4*(t*(1-t))) by ring,
    weight_eq ht,div_mul_cancel₀ _ hδ.ne',mul_one]
  exact (mul_le_mul_of_nonneg_left (h r hr t ht') (by positivity)).trans
    ((hf _ hz).trans (mul_le_mul_of_nonneg_left (norm_inside w p q hr ht') hK))

end HeunSpectralTrees.LowContact
