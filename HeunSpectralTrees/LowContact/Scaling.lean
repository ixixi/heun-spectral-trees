module
public import HeunSpectralTrees.LowContact.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Comparing points on one ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

variable {P Q p q : ℂ} {a b : ℝ}

theorem Phase.ratio (hp : Phase p a) (hq : Phase q a) :
    p/q = (↑(‖p‖ / ‖q‖):ℂ) := by
  have h := (hp.div hq).2
  rwa [sub_self,turn_zero,mul_one,norm_div] at h

theorem Phase.smaller (hp : Phase p a) (hq : Phase q a) (h : ‖p‖ ≤ ‖q‖) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ p = r*q :=
  ⟨_,div_nonneg (norm_nonneg _) (norm_nonneg _),
    (div_le_one (norm_pos_iff.mpr hq.1)).mpr h, (div_eq_iff hq.1).mp (hp.ratio hq)⟩

theorem Phase.before (hp : Phase p a) (hq : Phase q a) (h : ‖p‖ ≤ ‖q‖) : δ q p = 0 := by
  rw [δ,hp.ratio hq,delta_on_real,ite_eq_right]
  exact ((div_le_one (norm_pos_iff.mpr hq.1)).mpr h).not_gt

theorem Phase.growing (hp : Phase p a) (hq : Phase q a) (h : ‖p‖ ≤ ‖q‖)
    (hP : Phase P b) (h₁ : 0 < a-b) (h₂ : a-b < 1) : δ P p ≤ δ P q := by
  obtain ⟨r,hr,hr',rfl⟩ := hp.smaller hq h
  simpa only [δ,mul_div_assoc,Complex.ofReal_one,one_mul] using
    delta_inc ((hq.div hP).im_pos h₁ h₂) hr hr'

theorem Phase.falling (hp : Phase p a) (hq : Phase q a) (h : ‖p‖ ≤ ‖q‖)
    (hP : Phase P b) (h₁ : -1 ≤ a-b) (h₂ : a-b < 0) : δ P q ≤ δ P p := by
  rcases h₁.eq_or_lt with e|h₁
  · have hv : ∀ {z : ℂ}, Phase z a → δ P z = 0 := by
      intro z hz
      have he := (hz.div hP).plus_two
      rw [← e,show (-1:ℝ)+2=1 by norm_num] at he
      exact le_antisymm (by simpa [δ] using (he.delta_back (by norm_num) le_rfl).2)
        (he.delta_back (by norm_num) le_rfl).1
    rw [hv hq,hv hp]
  obtain ⟨r,hr,hr',rfl⟩ := hp.smaller hq h
  simpa only [δ,mul_div_assoc,Complex.ofReal_one,one_mul] using
    delta_dec ((hq.div hP).im_neg h₁ h₂) hr hr'

theorem reciprocal_points (hp : Phase p a) (hq : Phase q b)
    (hP : Phase P a) (hQ : Phase Q b) (hp' : ‖p‖ ≤ ‖P‖) (hq' : ‖q‖ ≤ ‖Q‖)
    (h₁ : 0 < b-a) (h₂ : b-a < 1) :
    δ P q - δ Q p ≤ 1-(b-a) := by
  obtain ⟨s,hs,hs',rfl⟩ := hp.smaller hP hp'
  obtain ⟨t,ht,ht',rfl⟩ := hq.smaller hQ hq'
  have h := reciprocal h₁ h₂ ((hQ.div hP).arg_eq (by linarith) h₂.le) hs hs' ht ht'
  rw [sub_eq_add_neg]
  exact le_trans (add_le_add (le_abs_self _) (neg_le_abs _)) h

end HeunSpectralTrees.LowContact
