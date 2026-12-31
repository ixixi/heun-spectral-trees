module
public import HeunSpectralTrees.LowContact.Return
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Real lift identities from the period equations and the short chord estimate -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

variable {C U V X Y Z : ℂ} {a b e m n z : ℝ}

theorem clockwise_quarter (ha : 0 < a) (hm : 0 < m) (hA : U=C*a)
    (hX : X= -Complex.I*C*m) (hp : Phase U (e/4)) : Phase X ((e-2)/4) := by
  have ht := phase_mul (hp.scale (div_pos hm ha)) (phase_turn (-(2/4)))
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [turn_neg,turn_quarter,Complex.conj_I,show e/4+ -(2/4)=(e-2)/4 by ring] at ht
  have hv : (↑(m/a):ℂ)*U*(-Complex.I)=X := by
    rw [hX,hA,Complex.ofReal_div]
    field_simp
  rwa [hv] at ht

theorem counterclockwise_half (ha : 0 < a) (hz : 0 < z) (hA : U=C*a)
    (hZ : Z= -(C*z)) (hp : Phase U (e/4)) : Phase Z ((e+4)/4) := by
  have ht := (prescribed_negative ha hz hA hZ hp).plus_two
  rwa [show (e-4)/4+2=(e+4)/4 by ring] at ht

theorem acute_turn (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hA : U=C*a)
    (hB : V=C*(b+(1+Complex.I)*a)) (hp : Phase U (e/4)) :
    0 < principal (V/U) ∧ principal (V/U) < 1 ∧ Phase V ((e+principal (V/U))/4) := by
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hv : V/U=(↑(b/a):ℂ)+(1+Complex.I) := by
    rw [hB,hA,mul_div_mul_left _ _ hc,add_div,mul_div_cancel_right₀ _ hn,Complex.ofReal_div]
  have hi : 0 < (V/U).im := by rw [hv];simp
  have hr : (V/U).im < (V/U).re := by rw [hv];simp;linarith [div_pos hb ha]
  obtain ⟨h₁,h₂⟩ := principal_small hr hi
  have ht := phase_mul hp (principal_phase (ne_im hi))
  rw [mul_div_cancel₀ _ hp.1,← add_div] at ht
  exact ⟨h₁,h₂,ht⟩

namespace Sector
variable (s : Sector)

theorem relations (hc : C ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) (hz : 0 < z)
    (hA : U=C*a) (hB : V=C*(b+(1+Complex.I)*a)) (hX : X= -Complex.I*C*m)
    (hY : Y= -(C*n)) (hZ : Z= -(C*z))
    (hp : Phase U (e/4)) (hl : -(1-s.u) ≤ e) (hu : e < 1-s.x-s.y-s.d) :
    liftError 4 (-s.x) X = e-2+5*s.x ∧ liftError 4 (-s.y) Y = e-4+5*s.y ∧
    liftError 4 s.u Z = e+4-5*s.u ∧
    liftError 4 (-s.d) V = e+principal (V/U)+5*s.d := by
  have h₁ := clockwise_quarter ha hm hA hX hp
  have h₂ := prescribed_negative ha hn hA hY hp
  have h₃ := counterclockwise_half ha hz hA hZ hp
  obtain ⟨hβ,hβ',h₄⟩ := acute_turn hc ha hb hA hB hp
  have hdx := s.hdx
  have hxy := s.hxy
  have hd := s.hd
  have hx := s.x_le
  have hy := s.y_le
  have hd' := s.d_le
  have hg := s.gap
  have ht := s.hu
  refine ⟨?_,?_,?_,?_⟩
  · exact (liftError_eq (by norm_num : (0:ℝ)<4)
      (e := e-2+5*s.x) (θ := -s.x) (W := X) (by ring_nf at h₁ ⊢;exact h₁)
      (by linarith) (by linarith)).1
  · exact (liftError_eq (by norm_num : (0:ℝ)<4)
      (e := e-4+5*s.y) (θ := -s.y) (W := Y) (by ring_nf at h₂ ⊢;exact h₂)
      (by linarith) (by linarith)).1
  · exact (liftError_eq (by norm_num : (0:ℝ)<4)
      (e := e+4-5*s.u) (θ := s.u) (W := Z) (by ring_nf at h₃ ⊢;exact h₃)
      (by linarith) (by linarith)).1
  · exact (liftError_eq (by norm_num : (0:ℝ)<4)
      (e := e+principal (V/U)+5*s.d) (θ := -s.d) (W := V) (by ring_nf at h₄ ⊢;exact h₄)
      (by linarith) (by linarith)).1

theorem exchange_relations (hd : 0 < s.d) (hb₁ : s.B ≠ s.X) (hb₂ : s.B ≠ s.Y)
    (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) (hz : 0 < z)
    (hA : s.periodA=C*a) (hB : V=C*(b+(1+Complex.I)*a)) (hX : X= -Complex.I*C*m)
    (hY : Y= -(C*n)) (hZ : s.periodZ= -(C*z)) (hD : s.periodD=C*(b+Complex.I*a)) :
    liftError 4 (-s.x) X = s.EA-2+5*s.x ∧ liftError 4 (-s.y) Y = s.EA-4+5*s.y ∧
    s.EZ = s.EA+4-5*s.u ∧
    liftError 4 (-s.d) V = s.EA+principal (V/s.periodA)+5*s.d := by
  have ht := s.phase_A (by rw [hA];exact mul_ne_zero hc (by exact_mod_cast ha.ne'))
  obtain ⟨_,hh,hh',hp⟩ := prescribed_h hc ha hb hA hD ht
  have hv := s.short (by linarith [s.hsum,s.hdx]) (s.D_relation hd hb₁ hb₂ hp hh hh')
  have hmax : max 0 (s.u+s.d-1) ≤ s.d := max_le hd.le (by linarith [s.hu])
  exact s.relations hc ha hb hm hn hz hA hB hX hY hZ ht (s.EA_range hd).1 (by linarith)

end Sector
end HeunSpectralTrees.LowContact
