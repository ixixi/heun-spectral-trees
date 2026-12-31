module
public import HeunSpectralTrees.LowContact.ChordPeriod
public import HeunSpectralTrees.LowContact.Normalize
public import HeunSpectralTrees.LowContact.After
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Selecting the real branches using the prescribed periods -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector
open Real MeasureTheory Filter Set

variable (s : Sector)

theorem Y_relation {r : ℝ} (hd : 0 < s.d) (hy : s.x < s.y) (ha : s.periodA ≠ 0)
    (hr : 0 < r) (he : s.periodY = -(r*s.periodA)) : s.EY = s.EA-4+5*s.y := by
  have h₁ := (negative_rotation (s.phase_A ha) hr he).minus_two
  rw [show s.EA/4+1-2 = (s.EA-4)/4 by ring] at h₁
  have h₂ : Phase s.periodY ((5*(-s.y)+s.EY)/4) := principal_lift h₁.1 (-s.y)
  have h₃ := s.EA_range hd
  have hx := s.hdx
  have hl := s.y_le
  have hu := s.hu
  have h₄ : -3 ≤ s.EY := by
    apply (s.mean_Y hy).lower
    rintro _ ⟨p,hp,_,rfl⟩
    have hz := ((hp.div s.hz).plus_two.delta_pos
      (by linarith) (by linarith [s.gap])).1
    unfold δ
    linarith [(delta_abs (p/s.A)).1,(delta_abs (p/s.B)).1,(delta_abs (p/s.X)).1]
  have h₅ : s.EY ≤ 1 := by
    apply (s.mean_Y hy).upper
    rintro _ ⟨p,hp,_,rfl⟩
    have hh : s.y < 1 := by linarith [s.hsum]
    have hA := ((hp.div s.ha).delta_neg (by linarith) (by linarith)).2
    have hX := ((hp.div s.hx).delta_neg (by linarith) (by linarith)).2
    have hB := ((hp.div s.hb).delta_neg (by linarith) (by linarith)).2
    unfold δ
    linarith [(delta_abs (p/s.Z)).2]
  have ht := single_turn h₂ h₁ (by linarith) (by linarith [s.pos_u])
  linarith

theorem D_relation {h : ℝ} (hd : 0 < s.d) (hb : s.B ≠ s.X) (hb' : s.B ≠ s.Y)
    (hp : Phase s.periodD ((s.EA+h)/4)) (hh : 0 < h) (hh' : h < 2) :
    Bounds s.onChord (s.EA+h) := by
  have hx := hd.trans_le s.hdx
  have hy : s.y < 1 := by linarith [s.hsum]
  let l := -1-2*s.γ-2*s.d-(1-s.u)
  let u := 1-2*s.γ-s.d+max 0 (s.u+s.d-1)
  have hw : u-l < 4 := by
    unfold u l
    rcases le_total 0 (s.u+s.d-1) with he|he
    · rw [max_eq_right he];linarith [s.d_le]
    · rw [max_eq_left he];linarith [s.d_le,s.pos_u]
  have hv : ∀ᵐ t ∂pieceMeasure,
      ∃ r, Phase (s.chordForm (s.point t)) (r/4) ∧ s.onChord r ∧ l ≤ r ∧ r ≤ u := by
    filter_upwards [on_piece] with t ht
    obtain ⟨hX,hY,hZ⟩ := s.point_avoids (Ioo_subset_Icc_self ht) hx hb hb'
    obtain ⟨ψ,hψ,h₁,h₂,h₃,h₄⟩ := s.chord_form_angle ht.1 ht.2 rfl hX hY hZ
    exact ⟨_,h₃,h₄,s.chord_lower hψ h₁ h₂ (s.inner_angle hψ rfl ht.2 h₁ h₂ hx) hy,
      s.chord_upper hψ h₁ h₂ hy⟩
  obtain ⟨a,ha,ha',h₁,h₂⟩ := integral_enclosed (by norm_num)
    (s.chord_integrable hx hb hb') hv hw
  have hl := s.EA_range hd
  unfold l at h₁
  unfold u at h₂
  have hm : max 0 (s.u+s.d-1) ≤ s.d := max_le hd.le (by linarith [s.hu])
  have he := single_turn ha hp (by linarith [s.hg',s.hdx,s.gap]) (by linarith [s.hg,s.pos_u])
  rwa [← he]

theorem strict_periods {C : ℂ} {a b z : ℝ}
    (hd : 0 < s.d) (hb₁ : s.B ≠ s.X) (hb₂ : s.B ≠ s.Y)
    (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (hA : s.periodA=C*a) (hZ : s.periodZ= -(C*z))
    (hD : s.periodD=C*(b+Complex.I*a)) :
    s.x+s.y+s.d < 1 ∧ s.γ < 1/2 := by
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have ht : s.periodA ≠ 0 := by rw [hA]; exact mul_ne_zero hc hn
  have hu := s.Z_relation hd ht (div_pos hz ha) (by
    rw [hZ,hA,Complex.ofReal_div];field_simp)
  have hv : (s.periodD/s.periodA) = (↑(b/a):ℂ)+Complex.I := by
    rw [hD,hA,mul_div_mul_left _ _ hc,add_div,mul_div_cancel_right₀ _ hn,Complex.ofReal_div]
  have hr : 0 < (s.periodD/s.periodA).re := by rw [hv];simpa using div_pos hb ha
  have hi : 0 < (s.periodD/s.periodA).im := by rw [hv];simp
  obtain ⟨h₁,h₂⟩ := principal_range hr hi
  have hp := phase_mul (s.phase_A ht) (principal_phase (ne_im hi))
  rw [mul_div_cancel₀ _ ht,← add_div] at hp
  exact s.strict_actual hd h₁ hu (s.D_relation hd hb₁ hb₂ hp h₁ h₂)

end HeunSpectralTrees.LowContact.Sector
