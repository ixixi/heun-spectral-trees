module
public import HeunSpectralTrees.LowContact.Phase
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! # Positive averages of directions -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open MeasureTheory Filter

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} {f : ι → ℂ} {φ : ι → ℝ}

/-- The lifted phase satisfies every almost-everywhere bound on the integrand. -/
structure Between (μ : Measure ι) (φ : ι → ℝ) (a : ℝ) : Prop where
  lower : ∀ {b : ℝ}, (∀ᵐ i ∂μ, b ≤ φ i) → b ≤ a
  upper : ∀ {b : ℝ}, (∀ᵐ i ∂μ, φ i ≤ b) → a ≤ b

theorem Between.compare {κ : Type*} [MeasurableSpace κ] {ν : Measure κ} {ψ : κ → ℝ}
    {a b t : ℝ} (ha : Between μ φ a) (hb : Between ν ψ b)
    (h : ∀ᵐ i ∂μ, ∀ᵐ j ∂ν, φ i - ψ j ≤ t) : a-b ≤ t := by
  apply sub_le_iff_le_add.mpr
  apply ha.upper
  filter_upwards [h] with i hi
  exact sub_le_iff_le_add'.mp (hb.lower (hi.mono fun j hj => by linarith))

theorem rotated_im (h : Integrable f μ) (t : ℝ) :
    ((∫ i, f i ∂μ)*turn (-t)).im = ∫ i, (f i*turn (-t)).im ∂μ := by
  rw [← integral_mul_const]
  exact (integral_im (h.mul_const _)).symm

theorem rotated_re (h : Integrable f μ) (t : ℝ) :
    ((∫ i, f i ∂μ)*turn (-t)).re = ∫ i, (f i*turn (-t)).re ∂μ := by
  rw [← integral_mul_const]
  exact (integral_re (h.mul_const _)).symm

theorem phase_of_integral [NeZero μ] {l u : ℝ} (h : Integrable f μ)
    (hp : ∀ᵐ i ∂μ, Phase (f i) (φ i)) (hw : u-l < 1)
    (hb : ∀ᵐ i ∂μ, l ≤ φ i ∧ φ i ≤ u) :
    ∃ a, Phase (∫ i, f i ∂μ) a ∧ Between μ φ a := by
  obtain ⟨i,hi⟩ := hb.exists
  have hle := hi.1.trans hi.2
  have hm : 0 < ((∫ i, f i ∂μ)*turn (-((l+u)/2))).re := by
    rw [rotated_re h]
    have he : ∀ᵐ i ∂μ, 0 < (f i*turn (-((l+u)/2))).re := by
      filter_upwards [hp,hb] with i p b using p.real_bound b.1 b.2 hw
    have hn := he.mono fun i s => s.le
    apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
    intro e
    have heq := (integral_eq_zero_iff_of_nonneg_ae hn
      (show Integrable (fun i => (f i*turn (-((l+u)/2))).re) μ from (h.mul_const _).re)).mp e.symm
    obtain ⟨j,hj,hj'⟩ := (he.and heq).exists
    exact hj.ne' hj'
  have hl : ∀ c, l ≤ c → c ≤ u → (∀ᵐ i ∂μ, c ≤ φ i) →
      0 ≤ ((∫ i, f i ∂μ)*turn (-c)).im := by
    intro c h₁ h₂ h₃
    rw [rotated_im h]
    apply integral_nonneg_of_ae
    filter_upwards [hp,hb,h₃] with i p b hc using
      (p.sign (b := c) (by linarith [b.1]) (by linarith [b.2])).1.mpr hc
  have hu : ∀ c, l ≤ c → c ≤ u → (∀ᵐ i ∂μ, φ i ≤ c) →
      ((∫ i, f i ∂μ)*turn (-c)).im ≤ 0 := by
    intro c h₁ h₂ h₃
    rw [rotated_im h]
    apply integral_nonpos_of_ae
    filter_upwards [hp,hb,h₃] with i p b hc using
      le_of_not_gt fun e => hc.not_gt
        ((p.sign (b := c) (by linarith [b.1]) (by linarith [b.2])).2.mp e)
  obtain ⟨a,pa,ha,ha'⟩ := phase_lift hle hw hm (hl l le_rfl hle (hb.mono fun _ s => s.1))
    (hu u hle le_rfl (hb.mono fun _ s => s.2))
  refine ⟨a,pa,?_,?_⟩
  · intro c hc
    by_cases h₁ : c ≤ l
    · exact h₁.trans ha
    obtain ⟨j,hj,hj'⟩ := (hc.and hb).exists
    have h₂ := hj.trans hj'.2
    exact (pa.sign (b := c) (by linarith) (by linarith)).1.mp (hl c (le_of_not_ge h₁) h₂ hc)
  · intro c hc
    by_cases h₁ : u ≤ c
    · exact ha'.trans h₁
    obtain ⟨j,hj,hj'⟩ := (hc.and hb).exists
    have h₂ := hj'.1.trans hj
    exact le_of_not_gt fun e => (hu c h₂ (le_of_not_ge h₁) hc).not_gt
      ((pa.sign (b := c) (by linarith) (by linarith)).2.mpr e)

theorem Phase.add {z w : ℂ} {a b l u : ℝ} (hz : Phase z a) (hw : Phase w b)
    (ha : l ≤ a) (ha' : a ≤ u) (hb : l ≤ b) (hb' : b ≤ u) (hl : u-l < 1) :
    ∃ t, Phase (z+w) t ∧ l ≤ t ∧ t ≤ u := by
  refine phase_lift (ha.trans ha') hl ?_ ?_ ?_
  · rw [add_mul,Complex.add_re]
    exact add_pos (hz.real_bound ha ha' hl) (hw.real_bound hb hb' hl)
  · rw [add_mul,Complex.add_im]
    exact add_nonneg ((hz.sign (by linarith) (by linarith)).1.mpr ha)
      ((hw.sign (by linarith) (by linarith)).1.mpr hb)
  · rw [add_mul,Complex.add_im]
    apply add_nonpos
    · exact le_of_not_gt fun e => ha'.not_gt
        ((hz.sign (b := u) (by linarith) (by linarith)).2.mp e)
    · exact le_of_not_gt fun e => hb'.not_gt
        ((hw.sign (b := u) (by linarith) (by linarith)).2.mp e)

theorem Phase.sum_lt {z w : ℂ} {a b t l u c : ℝ} (hz : Phase z a) (hw : Phase w b)
    (ht : Phase (z+w) t) (ha : l ≤ a) (_ha' : a ≤ u) (hb : l ≤ b) (hb' : b ≤ u)
    (_ht₁ : l ≤ t) (ht₂ : t ≤ u) (hl : u-l < 1) (hc : 0 < c) (h : b-a ≤ c) :
    t-a < c := by
  by_cases h₁ : u < a+c
  · linarith
  suffices t < a+c by linarith
  apply lt_of_not_ge
  intro he
  have hp := (ht.sign (b := a+c) (by linarith) (by linarith)).1.mpr he
  rw [add_mul,Complex.add_im] at hp
  have hn := mt (hz.sign (b := a+c) (by linarith) (by linarith)).1.mp (by linarith)
  have hn' := mt (hw.sign (b := a+c) (by linarith) (by linarith)).2.mp (by linarith)
  linarith

end HeunSpectralTrees.LowContact
