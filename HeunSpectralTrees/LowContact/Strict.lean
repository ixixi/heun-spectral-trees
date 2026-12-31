module
public import HeunSpectralTrees.LowContact.Exchange
public import HeunSpectralTrees.LowContact.Bounds
import Mathlib.Tactic.Linarith

/-! # Preservation of the strict inequalities on the exchanged side -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector

variable (s : Sector)

def onA (r : ℝ) := ∃ q, Phase q 0 ∧ ‖q‖ ≤ ‖s.A‖ ∧ r = s.radialA q
def onZ (r : ℝ) := ∃ q, Phase q s.u ∧ ‖q‖ ≤ ‖s.Z‖ ∧ r = s.radialZ q
def onChord (r : ℝ) :=
  ∃ p ψ, Phase p (-ψ) ∧ 0 ≤ ψ ∧ ψ ≤ s.d ∧ ‖s.A‖ ≤ ‖p‖ ∧
    (Phase (s.B-p) (-s.γ) ∨ s.B = p) ∧ r = s.chord p ψ

theorem chord_membership {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ ψ, Phase (s.A+t*(s.B-s.A)) (-ψ) ∧ s.onChord (s.chord (s.A+t*(s.B-s.A)) ψ) := by
  obtain ⟨ψ,hψ,hψ',hp⟩ := chord_point s.ha s.hb s.hd (by linarith [s.d_le]) ht ht'
  exact ⟨ψ,hp,_,_,hp,hψ,hψ',norm_chord s.ha s.hc s.hg s.hg' ht,
    chord_remainder s.hc ht' rfl,rfl⟩

theorem lower_u {e : ℝ} (hd : 0 < s.d) (ha : Bounds s.onA e)
    (hz : Bounds s.onZ (e+4-5*s.u)) : 1/2 ≤ s.u := by
  by_contra! hu
  have h : e+4-5*s.u-e ≤ 3-3*s.u-s.d-s.x := by
    apply hz.compare ha
    rintro _ ⟨p,hp,hp',rfl⟩ _ ⟨q,hq,hq',rfl⟩
    exact s.radial_diff hp hq hp' hq' hd hu
  linarith [s.hdx]

theorem chord_XY {p : ℂ} {ψ : ℝ} (hp : Phase p (-ψ)) (hl : 0 ≤ ψ) (hr : ψ ≤ s.d)
    (hy : s.y < 1) :
    δ s.X p ≤ 1-s.x+ψ ∧ δ s.Y p ≤ 1-s.y+ψ := by
  have hx := s.hdx
  have he := s.hxy
  have h₁ := (hp.div s.hx).delta_upper (by linarith) (by linarith)
  have h₂ := (hp.div s.hy).delta_upper (by linarith) (by linarith)
  unfold δ
  constructor <;> linarith

theorem chord_Z {p : ℂ} {ψ : ℝ} (hp : Phase p (-ψ)) (hl : 0 ≤ ψ) (hr : ψ ≤ s.d) :
    δ s.Z p ≤ max 0 (s.u+ψ-1) := by
  have hv : Phase (p/s.Z) (-(s.u+ψ)) := by
    rw [show -(s.u+ψ) = -ψ-s.u by ring]
    exact hp.div s.hz
  exact hv.delta_Z (by linarith [s.pos_u]) (by linarith [s.hu,s.d_le])

theorem strict {e h : ℝ} (hd : 0 < s.d) (hh : 0 < h) (ha : Bounds s.onA e)
    (hz : Bounds s.onZ (e+4-5*s.u)) (hc : Bounds s.onChord (e+h)) :
    s.x+s.y+s.d < 1 ∧ s.γ < 1/2 := by
  have hu := s.lower_u hd ha hz
  have hd' := s.hdx
  have hy : s.y < 1 := by linarith [s.hsum]
  have hm : e+h-e ≤ 1-s.x-s.y-2*s.γ+s.d := by
    apply hc.compare ha
    rintro _ ⟨p,ψ,hp,hl,hr,hp',_,rfl⟩ _ ⟨q,hq,hq',rfl⟩
    have hZ := Z_compare s.hz hp hq hu s.hu hl (hr.trans s.d_le) (hq'.trans hp')
    obtain ⟨hX,hY⟩ := s.chord_XY hp hl hr hy
    obtain ⟨hb,hx,hy'⟩ := s.radial_nonneg hq hd
    unfold chord radialA
    linarith
  constructor <;> linarith [s.hxy,s.angle_le]

theorem short {e h : ℝ} (hy : s.y < 1) (hc : Bounds s.onChord (e+h)) :
    e+h ≤ 1-s.x-s.y-2*s.d+max 0 (s.u+s.d-1) := by
  apply hc.upper
  rintro _ ⟨p,ψ,hp,hl,hr,_,_,rfl⟩
  obtain ⟨hX,hY⟩ := s.chord_XY hp hl hr hy
  have hZ := (s.chord_Z hp hl hr).trans
    (max_le_max (le_refl 0) (show s.u+ψ-1 ≤ s.u+s.d-1 by linarith))
  unfold chord
  linarith [s.angle_le]

end HeunSpectralTrees.LowContact.Sector
