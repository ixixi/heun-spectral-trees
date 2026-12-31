module
public import HeunSpectralTrees.LowContact.Kernel
public import HeunSpectralTrees.LowContact.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The two radial intervals in a double contact

Both parameters range from 0 to 1. The real coordinate is A t on
the first interval and A + (B − A)t on the next. The beta factor
contains the singularities at the endpoints of the interval.
-/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set MeasureTheory Filter

def opening (k A B : ℝ) (F : ℝ → ℂ) (t : ℝ) :=
  beta k⁻¹ (-(k⁻¹)) t *
    ((↑(A * A^(k⁻¹) * (1-A*t/B)^(-(k⁻¹))):ℂ)*turn (0/k)*F (A*t))

def second (k A B c : ℝ) (F : ℝ → ℂ) (t : ℝ) :=
  let d := B-A
  let r := A+d*t
  beta (-(k⁻¹)) (-(k⁻¹)) t *
    ((↑(d * r^(k⁻¹) * (d/A)^(-(k⁻¹)) * (d/B)^(-(k⁻¹))):ℂ)*turn (c/k)*F r)

def prefixW (k A B : ℝ) (F : ℝ → ℂ) := ∫ t, opening k A B F t ∂pieceMeasure
def tailW (k A B c : ℝ) (F : ℝ → ℂ) := ∫ t, second k A B c F t ∂pieceMeasure

structure OnRay (k R : ℝ) (F : ℝ → ℂ) (f : ℂ → ℝ) : Prop where
  cont : ContinuousOn F (Icc 0 R)
  phase : ∀ r : ℝ, 0 < r → r ≤ R → Phase (F r) (f r/k)

variable {k A B c : ℝ} {F G : ℝ → ℂ} {f g : ℂ → ℝ}

theorem OnRay.mul (h : OnRay k B F f) (h' : OnRay k B G g) :
    OnRay k B (fun t => F t * G t) (fun z => f z+g z) := by
  refine ⟨h.cont.mul h'.cont,?_⟩
  intro r hr hr'
  rw [add_div]
  exact phase_mul (h.phase _ hr hr') (h'.phase _ hr hr')

theorem onRay_kernel {a : ℝ} {X : ℂ} (hx : Phase X a) (ha : 0 < a) (ha' : a < 2) :
    OnRay k B (kernel k X) (δ X) :=
  ⟨kernel_continuous hx ha ha',fun _ h _ => phase_kernel hx ha ha' h⟩

theorem open_range (ha : 0 < A) (hab : A < B) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    A*t ∈ Icc 0 B ∧ 0 < 1-A*t/B := by
  have hu := mul_le_of_le_one_right ha.le ht.2
  exact ⟨⟨mul_nonneg ha.le ht.1,hu.trans hab.le⟩,
    sub_pos.mpr ((div_lt_one (ha.trans hab)).mpr (hu.trans_lt hab))⟩

theorem second_range (ha : 0 < A) (hab : A < B) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    A ≤ A+(B-A)*t ∧ A+(B-A)*t ∈ Icc 0 B := by
  have hl := le_add_of_nonneg_right (a := A) (mul_nonneg (sub_nonneg.mpr hab.le) ht.1)
  exact ⟨hl,ha.le.trans hl,by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hab.le) ht.2]⟩

theorem opening_integrable (hk : 1 < k) (ha : 0 < A) (hab : A < B)
    (h : OnRay k B F f) : Integrable (opening k A B F) pieceMeasure := by
  have hk' := lt_trans zero_lt_one hk
  refine beta_integrable (by linarith [inv_pos.mpr hk'] : -1 < k⁻¹)
    (neg_lt_neg (inv_lt_one_of_one_lt₀ hk)) ?_
  have he : ContinuousOn (fun t => (1-A*t/B)^(-(k⁻¹))) (Icc (0:ℝ) 1) :=
    ContinuousOn.rpow_const (by fun_prop) (fun _ ht => Or.inl (open_range ha hab ht).2.ne')
  have hf : ContinuousOn (fun t => F (A*t)) (Icc (0:ℝ) 1) :=
    h.cont.comp (by fun_prop) (fun _ ht => (open_range ha hab ht).1)
  exact (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul he)) continuousOn_const).mul hf

theorem second_integrable (hk : 1 < k) (ha : 0 < A) (hab : A < B)
    (h : OnRay k B F f) : Integrable (second k A B c F) pieceMeasure := by
  have hl := neg_lt_neg (inv_lt_one_of_one_lt₀ hk)
  refine beta_integrable hl hl ?_
  have he : ContinuousOn (fun t => (A+(B-A)*t)^(k⁻¹)) (Icc (0:ℝ) 1) :=
    ContinuousOn.rpow_const (by fun_prop) (fun _ ht => Or.inl (ha.trans_le (second_range ha hab ht).1).ne')
  have hf : ContinuousOn (fun t => F (A+(B-A)*t)) (Icc (0:ℝ) 1) :=
    h.cont.comp (by fun_prop) (fun _ ht => (second_range ha hab ht).2)
  exact (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
    (((continuousOn_const.mul he).mul continuousOn_const).mul continuousOn_const))
    continuousOn_const).mul hf

theorem phase_pos_real {r : ℝ} (hr : 0 < r) : Phase r 0 := by
  simpa [turn_zero] using phase_real_mul (a := 0) hr

theorem opening_phase (ha : 0 < A) (hab : A < B) (h : OnRay k B F f) :
    ∀ᵐ t ∂pieceMeasure, Phase (opening k A B F t) (f (↑(A*t):ℂ)/k) ∧ Cut 0 0 A f (f (↑(A*t):ℂ)) := by
  filter_upwards [on_piece] with t ht
  obtain ⟨h₁,h₂⟩ := open_range ha hab (Ioo_subset_Icc_self ht)
  have hp := mul_pos ha ht.1
  have hw : 0 < A * A^(k⁻¹) * (1-A*t/B)^(-(k⁻¹)) := by positivity
  have hm := rotated_weight (r := k⁻¹) (s := -(k⁻¹)) (c := 0) (h.phase _ hp h₁.2) ht hw
  rw [add_zero] at hm
  exact ⟨hm,_,phase_pos_real hp,norm_nonneg _,by
    rw [Complex.norm_real,Real.norm_of_nonneg hp.le];exact mul_le_of_le_one_right ha.le ht.2.le,rfl⟩

theorem second_phase (ha : 0 < A) (hab : A < B) (h : OnRay k B F f) :
    ∀ᵐ t ∂pieceMeasure, Phase (second k A B c F t) ((f (↑(A+(B-A)*t):ℂ)+c)/k) ∧
      Cut 0 A B (fun p => f p+c) (f (↑(A+(B-A)*t):ℂ)+c) := by
  filter_upwards [on_piece] with t ht
  obtain ⟨h₁,h₂⟩ := second_range ha hab (Ioo_subset_Icc_self ht)
  have hp := ha.trans_le h₁
  have hd := sub_pos.mpr hab
  have hb := ha.trans hab
  have hw : 0 < (B-A)*(A+(B-A)*t)^(k⁻¹)*((B-A)/A)^(-(k⁻¹))*((B-A)/B)^(-(k⁻¹)) :=
    by positivity
  exact ⟨rotated_weight (h.phase _ hp h₂.2) ht hw,_,phase_pos_real hp,
    by rw [Complex.norm_real,Real.norm_of_nonneg hp.le];exact h₁,
    by rw [Complex.norm_real,Real.norm_of_nonneg hp.le];exact h₂.2,rfl⟩

end HeunSpectralTrees.LowContact
