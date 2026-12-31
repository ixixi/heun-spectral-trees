module
public import HeunSpectralTrees.LowContact.First
public import HeunSpectralTrees.LowContact.Integrals
import Mathlib.Tactic.Linarith

/-! # A common semicircle for three aligned targets -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real MeasureTheory Filter

/-- Only the longest prefix can pass both other tips. The signs of
its two bypasses are fixed, so the same number c occurs in every use. -/
def Aligned (X Z : ℂ) (c r : ℝ) :=
  ∃ p s, Phase p 0 ∧ (|s| ≤ 1 ∨ s=c) ∧ r = pair X Z p+s

theorem triple_interval {X Z : ℂ} {x u c : ℝ} (hx : Phase X (-x)) (hz : Phase Z u)
    (hx₀ : 0 < x) (hx₁ : x < 1) (hu₀ : 0 < u) (hu₁ : u < 1) (hc : |c| ≤ 2) :
    ∃ l d, d < 4 ∧ ∀ t, Aligned X Z c t → l ≤ t ∧ t ≤ l+d := by
  have hn : ∃ t, Aligned X Z c t :=
    ⟨_,turn 0,0,phase_turn 0,.inl (by norm_num),rfl⟩
  have hm : max (1-x) (1-u) < 1 := max_lt (by linarith) (by linarith)
  have hd : ∀ t, Aligned X Z c t → ∀ s, Aligned X Z c s →
      t-s ≤ max (1-x) (1-u)+3 := by
    rintro _ ⟨q,a,hq,ha,rfl⟩ _ ⟨p,b,hp,hb,rfl⟩
    have h := pair_diff hx hz hx₀ hx₁ hu₀ hu₁ hp hq
    have hr : a-b ≤ 3 := by
      simp only [abs_le] at hc ha hb
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> linarith
    linarith
  obtain ⟨l,hl⟩ := range_interval hn hd
  exact ⟨l,_,by linarith,hl⟩

theorem positive_projection {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [NeZero μ]
    {f : ι → ℂ} {φ : ι → ℝ} {s : ℝ → Prop} {k l u : ℝ} (hk : 0 < k)
    (hf : Integrable f μ) (hφ : ∀ᵐ i ∂μ, Phase (f i) (φ i / k) ∧ s (φ i))
    (h : ∀ x, s x → l ≤ x ∧ x ≤ u) (hw : u-l < k) :
    0 < ((∫ i, f i ∂μ)*turn (-((l/k+u/k)/2))).re := by
  obtain ⟨a,hp,hb⟩ := integral_bounds hk hf hφ h hw
  exact hp.real_bound ((div_le_div_iff_of_pos_right hk).mpr (hb.lower fun _ ht => (h _ ht).1))
    ((div_le_div_iff_of_pos_right hk).mpr (hb.upper fun _ ht => (h _ ht).2))
    (by rw [← sub_div,div_lt_one hk]; exact hw)

theorem no_opposite {C T : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < (C*a*T).re) (h' : 0 < (-C*b*T).re) : False := by
  rw [mul_right_comm C _ T,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] at h
  rw [mul_right_comm (-C) _ T,neg_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re] at h'
  have hp := (mul_pos_iff_of_pos_right ha).mp h
  have hn := (mul_pos_iff_of_pos_right hb).mp h'
  linarith

theorem no_exchanged_triple {C T : ℂ} {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hX : 0 < (-Complex.I*C*x*T).re) (hY : 0 < (-C*y*T).re)
    (hB : 0 < (C*(b+(1+Complex.I)*a)*T).re) : False := by
  rw [show -Complex.I*C*x*T = -Complex.I*(C*T)*x by ring] at hX
  rw [show -C*y*T = -(C*T)*y by ring] at hY
  rw [show C*(b+(1+Complex.I)*a)*T = C*T*(b+(1+Complex.I)*a) by ring] at hB
  set W := C*T
  simp [Complex.mul_re,Complex.mul_im] at hX hY hB
  have hm : 0 < W.im := by nlinarith
  have hn : W.re < 0 := by nlinarith
  nlinarith [mul_neg_of_neg_of_pos hn (add_pos hb ha),mul_pos hm ha]

end HeunSpectralTrees.LowContact
