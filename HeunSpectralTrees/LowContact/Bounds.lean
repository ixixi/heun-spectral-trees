module
public import HeunSpectralTrees.LowContact.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Bounds in units of the integral angle -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open MeasureTheory Filter

/-- The allowed phase values may come from a radial or a chord integral. -/
structure Bounds (s : ℝ → Prop) (a : ℝ) : Prop where
  lower : ∀ {c}, (∀ x, s x → c ≤ x) → c ≤ a
  upper : ∀ {c}, (∀ x, s x → x ≤ c) → a ≤ c

theorem Bounds.compare {s t : ℝ → Prop} {a b c : ℝ}
    (ha : Bounds s a) (hb : Bounds t b)
    (h : ∀ x, s x → ∀ y, t y → x-y ≤ c) : a-b ≤ c := by
  apply sub_le_iff_le_add.mpr
  apply ha.upper
  intro x hx
  exact sub_le_iff_le_add'.mp (hb.lower fun y hy => by linarith [h x hx y hy])

theorem integral_bounds {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [NeZero μ]
    {f : ι → ℂ} {φ : ι → ℝ} {s : ℝ → Prop} {k l u : ℝ} (hk : 0 < k)
    (hf : Integrable f μ) (hφ : ∀ᵐ i ∂μ, Phase (f i) (φ i / k) ∧ s (φ i))
    (h : ∀ x, s x → l ≤ x ∧ x ≤ u) (hw : u-l < k) :
    ∃ a, Phase (∫ i, f i ∂μ) (a/k) ∧ Bounds s a := by
  obtain ⟨a,hp,hb⟩ := phase_of_integral (φ := fun i => φ i/k) (l := l/k) (u := u/k)
    hf (hφ.mono fun _ e => e.1) (by rw [← sub_div,div_lt_one hk];exact hw)
    (hφ.mono fun _ e => ⟨(div_le_div_iff_of_pos_right hk).mpr (h _ e.2).1,
      (div_le_div_iff_of_pos_right hk).mpr (h _ e.2).2⟩)
  refine ⟨a*k,by rwa [mul_div_cancel_right₀ _ hk.ne'],?_,?_⟩
  · intro c h₁
    exact (div_le_iff₀ hk).mp (hb.lower (hφ.mono fun _ e =>
      (div_le_div_iff_of_pos_right hk).mpr (h₁ _ e.2)))
  · intro c h₁
    exact (le_div_iff₀ hk).mp (hb.upper (hφ.mono fun _ e =>
      (div_le_div_iff_of_pos_right hk).mpr (h₁ _ e.2)))

theorem prefix_lt {s t : ℝ → Prop} {a b c k l u e : ℝ} {z w : ℂ}
    (hk : 0 < k) (hz : Phase z (a/k)) (hw : Phase w (b/k)) (ht : Phase (z+w) (e/k))
    (ha : Bounds s a) (hb : Bounds t b) (hs : ∀ x, s x → l ≤ x ∧ x ≤ u)
    (ht' : ∀ x, t x → l ≤ x ∧ x ≤ u) (he : l ≤ e ∧ e ≤ u) (hl : u-l < k)
    (hc : 0 < c) (h : ∀ x, t x → ∀ y, s y → x-y ≤ c) :
    e-a < c := by
  have ordr := fun {a b : ℝ} (h : a ≤ b) => (div_le_div_iff_of_pos_right hk).mpr h
  have hm := hz.sum_lt hw ht (ordr (ha.lower fun _ h => (hs _ h).1))
    (ordr (ha.upper fun _ h => (hs _ h).2)) (ordr (hb.lower fun _ h => (ht' _ h).1))
    (ordr (hb.upper fun _ h => (ht' _ h).2)) (ordr he.1) (ordr he.2)
    (by rw [← sub_div, div_lt_one hk]; exact hl) (div_pos hc hk)
    (by rw [← sub_div]; exact ordr (hb.compare ha h))
  rwa [← sub_div, div_lt_div_iff_of_pos_right hk] at hm

end HeunSpectralTrees.LowContact
