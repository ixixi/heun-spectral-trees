module
public import HeunSpectralTrees.LowContact.Strict
public import HeunSpectralTrees.LowContact.Scaling
import Mathlib.Tactic.Linarith

/-! # Two contacts excluded by comparing a chord phase and a radial phase -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector

variable (s : Sector)

def onYminus (r : ℝ) :=
  ∃ q σ, Phase q (-s.y) ∧ ‖q‖ ≤ ‖s.Y‖ ∧ 0 ≤ σ ∧ σ ≤ 1 ∧
    r = -5*s.y+δ s.A q+δ s.B q+δ s.Z q-σ

theorem chord_Yminus {r t : ℝ} (hr : s.onChord r) (ht : s.onYminus t)
    (he : s.y = s.x) (hd : s.d < s.x) : r-t ≤ 3+2*s.x := by
  obtain ⟨p,ψ,hp,hl,hu,_,hc,rfl⟩ := hr
  obtain ⟨q,σ,hq,hq',_,hs,rfl⟩ := ht
  have hx := s.x_le
  have hy : s.y < 1 := by linarith
  have hn := s.hd
  have hj : δ s.Y p - δ s.B q ≤ 1-s.y+s.d+max (s.γ-s.y) 0 := by
    obtain ⟨f,hf,hf',hfe⟩ := hq.smaller s.hy hq'
    rw [hfe]
    exact joint s.hb s.hy hc hn (by linarith) hy s.angle_le s.hg' hf hf'
  have hA := ((hq.div s.ha).delta_neg (by linarith) (by linarith)).1
  have hZ := ((hq.div s.hz).plus_two.delta_pos (by linarith [s.hu])
    (by linarith [s.gap])).1
  have hX := (s.chord_XY hp hl hu hy).1
  have hZ' := (s.chord_Z hp hl hu).trans (max_le hl (by linarith [s.hu]))
  have hmax : max (s.γ-s.y) 0 ≤ s.γ := max_le (by linarith) s.hg
  have hγ := s.angle_le
  unfold chord δ at *
  linarith

theorem no_X_nearer {e h : ℝ} (he : s.y = s.x) (hd : s.d < s.x) (hh : 0 < h)
    (hy : Bounds s.onYminus (e-4)) (hc : Bounds s.onChord (e+h)) : False := by
  have hm : e+h-(e-4) ≤ 3+2*s.x := hc.compare hy (fun _ hr _ ht => s.chord_Yminus hr ht he hd)
  linarith [s.x_le]

theorem B_inside {p : ℂ} (hx : s.x = s.d) (hl : ‖s.B‖ < ‖s.X‖)
    (hc : Phase (s.B-p) (-s.γ) ∨ s.B=p) : δ s.X p ≤ s.γ-s.d := by
  have ht : Phase s.X (-s.d) := hx ▸ s.hx
  have hn : 1-s.B/s.X ≠ 0 := by
    rw [s.hb.ratio ht]
    have hv := (div_lt_one (norm_pos_iff.mpr ht.1)).mpr hl
    intro h
    have : (1:ℝ) = ‖s.B‖/‖s.X‖ := by exact_mod_cast sub_eq_zero.mp h
    linarith
  have hb := s.hb.before ht hl.le
  have hd := s.angle_le
  have hg := s.hg'
  have h₀ := s.hd
  have hu := chord_endpoint hc ht hn (by linarith) hb.ge
    (by linarith) (by linarith) (by linarith)
  rwa [max_eq_right (by linarith : δ s.X s.B ≤ s.γ-s.d)] at hu

theorem no_B_nearer {e h : ℝ} (hx : s.x = s.d) (hd : 0 < s.d) (hh : 0 < h)
    (hl : ‖s.B‖ < ‖s.X‖) (ha : Bounds s.onA e) (hc : Bounds s.onChord (e+h)) : False := by
  have h₁ : -(1-s.u) ≤ e := by
    apply ha.lower
    rintro _ ⟨q,hq,_,rfl⟩
    obtain ⟨hB,hX,hY⟩ := s.radial_nonneg hq hd
    have hZ := ((hq.div s.hz).delta_neg (by linarith [s.hu]) (by linarith [s.pos_u])).1
    unfold radialA δ at *
    linarith
  have h₂ : e+h ≤ -s.y := by
    apply hc.upper
    rintro _ ⟨p,ψ,hp,hl',hu,_,hr,rfl⟩
    have hX := s.B_inside hx hl hr
    have hY := (s.chord_XY hp hl' hu (by linarith [s.hsum])).2
    have hZ := (s.chord_Z hp hl' hu).trans (max_le hl' (by linarith [s.hu]))
    unfold chord
    linarith [s.angle_le]
  linarith [s.gap]

end HeunSpectralTrees.LowContact.Sector
