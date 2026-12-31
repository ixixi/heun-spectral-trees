module
public import HeunSpectralTrees.LowContact.Lifts
public import HeunSpectralTrees.LowContact.Chord
import Mathlib.Tactic.Linarith

/-! # A semicircle containing the open chord -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector
open MeasureTheory Filter
variable (s : Sector)

theorem inner_angle {p : ℂ} {ψ t : ℝ} (hp : Phase p (-ψ)) (he : p=s.A+t*(s.B-s.A))
    (ht : t < 1) (hl : 0 ≤ ψ) (hu : ψ ≤ s.d) (hx : 0 < s.x) : ψ < s.x := by
  rcases s.hd.eq_or_lt with hr|hr
  · linarith
  have hd := s.d_le
  have h₁ := (s.ha.sign (b := -s.d) (by linarith) (by linarith)).2.mpr (by linarith)
  have h₂ := s.hb.rotate_im (-s.d)
  rw [sub_self,mul_zero,Real.sin_zero,mul_zero] at h₂
  have him : 0 < (p*turn (- -s.d)).im := by
    rw [he,show (s.A+t*(s.B-s.A))*turn (- -s.d) =
      ((↑(1-t):ℂ)*(s.A*turn (- -s.d)))+t*(s.B*turn (- -s.d)) by push_cast;ring]
    have hm (r : ℝ) (z : ℂ) : ((r:ℂ)*z).im = r*z.im := by simp
    simp only [Complex.add_im,hm,h₂,mul_zero,add_zero]
    exact mul_pos (sub_pos.mpr ht) h₁
  have hm := (hp.sign (b := -s.d) (by linarith) (by linarith)).2.mp him
  linarith [s.hdx]

theorem chord_lower {p : ℂ} {ψ : ℝ} (hp : Phase p (-ψ)) (hl : 0 ≤ ψ)
    (hu : ψ ≤ s.d) (hx : ψ < s.x) (hy : s.y < 1) :
    -1-2*s.γ-2*s.d-(1-s.u) ≤ s.chord p ψ := by
  have he := s.hxy
  have hX := ((hp.div s.hx).delta_pos (by linarith) (by linarith)).1
  have hY := ((hp.div s.hy).delta_pos (by linarith) (by linarith)).1
  have hZ : -(1-s.u) ≤ δ s.Z p := by
    have h₁ := s.hu
    have h₂ := s.pos_u
    have h₃ := s.d_le
    unfold δ
    rcases lt_or_ge (s.u+ψ) 1 with hv|hv
    · linarith [((hp.div s.hz).delta_neg (by linarith) (by linarith)).1]
    · linarith [((hp.div s.hz).plus_two.delta_back (by linarith) (by linarith)).1]
  unfold chord δ at *
  linarith

theorem chord_upper {p : ℂ} {ψ : ℝ} (hp : Phase p (-ψ)) (hl : 0 ≤ ψ) (hu : ψ ≤ s.d)
    (hy : s.y < 1) :
    s.chord p ψ ≤ 1-2*s.γ-s.d+max 0 (s.u+s.d-1) := by
  obtain ⟨hX,hY⟩ := s.chord_XY hp hl hu hy
  have hZ := (s.chord_Z hp hl hu).trans
    (max_le_max (le_refl 0) (show s.u+ψ-1 ≤ s.u+s.d-1 by linarith))
  unfold chord
  linarith [s.hd,s.hdx,s.hxy]

theorem chord_mean {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [NeZero μ] {p : ι → ℂ}
    (hf : Integrable (fun i => s.chordForm (p i)) μ) (hx : 0 < s.x)
    (hp : ∀ᵐ i ∂μ, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p i=s.A+t*(s.B-s.A) ∧
      1-p i/s.X ≠ 0 ∧ 1-p i/s.Y ≠ 0 ∧ 1-p i/s.Z ≠ 0) :
    ∃ a, Phase (∫ i, s.chordForm (p i) ∂μ) (a/4) ∧ Bounds s.onChord a := by
  let l := -1-2*s.γ-2*s.d-(1-s.u)
  let u := 1-2*s.γ-s.d+max 0 (s.u+s.d-1)
  have hy : s.y < 1 := by linarith [s.hsum,s.hd]
  have hw : u-l < 4 := by
    unfold u l
    rcases le_total 0 (s.u+s.d-1) with h|h
    · rw [max_eq_right h];linarith [s.d_le]
    · rw [max_eq_left h];linarith [s.d_le,s.pos_u]
  have hm : ∀ᵐ i ∂μ, ∃ r, Phase (s.chordForm (p i)) (r/4) ∧ s.onChord r ∧ l ≤ r ∧ r ≤ u := by
    filter_upwards [hp] with i hi
    obtain ⟨t,ht,ht',he,hX,hY,hZ⟩ := hi
    obtain ⟨ψ,hψ,h₁,h₂,h₃,h₄⟩ := s.chord_form_angle ht ht' he hX hY hZ
    exact ⟨_,h₃,h₄,s.chord_lower hψ h₁ h₂ (s.inner_angle hψ he ht' h₁ h₂ hx) hy,
      s.chord_upper hψ h₁ h₂ hy⟩
  obtain ⟨a,ha,ha',_⟩ := integral_enclosed (by norm_num) hf hm hw
  exact ⟨a,ha,ha'⟩

end HeunSpectralTrees.LowContact.Sector
