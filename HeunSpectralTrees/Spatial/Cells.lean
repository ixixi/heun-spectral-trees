module

public import HeunSpectralTrees.Spatial.Knots
public import HeunSpectralTrees.Spatial.Tails
public import HeunSpectralTrees.Spatial.Integrate

@[expose] public section

/-! # A checked cell bounds the density and controls all three tails -/

namespace HeunSpectralTrees.Spatial

open Set
open HeunSpectralTrees.Finite.High

noncomputable section

variable {k : ℕ} {p : Parameters} {t : Knot} {z : Piece} {w : ℝ}

theorem Parameters.props (hp : p.ok) :
    0 < (p.s:ℝ) ∧ 0 ≤ (p.e:ℝ) ∧ 0 < (p.U:ℝ) ∧ 0 ≤ (p.g:ℝ) ∧
      (p.g:ℝ) ≤ p.A ∧ 0 ≤ (p.V:ℝ) := by
  simp only [Parameters.ok, decide_eq_true_eq] at hp
  exact_mod_cast hp

def Parameters.cap (p : Parameters) (k : ℕ) (w y : ℝ) :=
  Envelope (p.A/(p.s:ℝ)) (p.U/(p.s:ℝ)) (p.g/(p.s:ℝ)) (p.V/(p.s:ℝ)) (tailScale k w) y

def Parameters.height (p : Parameters) (k : ℕ) := tail k (p.e/(p.s:ℝ))

def Piece.value (p : Parameters) (t : Knot) (z : Piece) :=
  cubicAt p.s t.x z.next.x t.a z.b z.c z.next.a

def Piece.slope (p : Parameters) (t : Knot) (z : Piece) :=
  majorant p.s t.x z.next.x t.a z.b z.c z.next.a

theorem scale_density {Q H s x y M : ℝ} (hs : 0 < s) (hq : 0 < Q)
    (hxy : x < y) (h : 100*s*(y-x)*H ≤ (100*s^2*Q)*M) :
    (H/s)/Q ≤ M/(y-x) := by
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 100*s by positivity)
  linarith only [h]

theorem qStar_scaled {s w e H m : ℝ} (hs : 0 < s)
    (hH : tent k w = H/s) (hm : min w 1 = m/s) :
    scaledQ s e (s*w) H m = 100*s^2*qStar k (e/s) w := by
  unfold qStar B J scaledQ
  rw [hH,hm]
  field_simp
  ring

theorem Piece.sound (hk : 5 ≤ k) (hp : p.ok) (ht : t.ok k p.s)
    (hn : z.next.ok k p.s) (hz : z.ok p t) (hw : w ∈ Icc (t.pt p.s) (z.next.pt p.s)) :
    density k (p.e/(p.s:ℝ)) w ≤ z.slope p t w ∧ p.cap k w (z.value p t w) := by
  simp only [Piece.ok, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨hxy,hbranch⟩,hslope⟩,hcurve⟩ := hz
  obtain ⟨hs,he,_⟩ := Parameters.props hp
  have hxy' : (t.x:ℝ) < z.next.x := by exact_mod_cast hxy
  obtain ⟨hu,hv,hx⟩ := coord_spec hs hxy' hw
  have hw' : (1-coord p.s t.x z.next.x w) + coord p.s t.x z.next.x w = 1 := by ring
  have hd := tail_lin ht hn hs hw' hx
  obtain ⟨hH,hm⟩ := tent_lin ht hn hk hs hbranch hw' hx hw.1 hw.2
  constructor
  · have h := slope_sound _ _ _ _ _ _ _ _ _ _ hslope hu hv hw'
    rw [hx,qStar_scaled hs hH hm] at h
    have hw₀ := (Knot.bounds ht hs).1.trans hw.1
    unfold density
    rw [hH]
    exact scale_density hs (qStar_pos k (div_nonneg he hs.le) hw₀) hxy' h
  · unfold Parameters.cap
    rw [hd]
    exact curve_sound _ _ _ _ _ _ _ _ _ _ _ hs hcurve hu hv hw'

theorem Piece.cell_bound (hk : 5 ≤ k) (hp : p.ok) (ht : t.ok k p.s)
    (hn : z.next.ok k p.s) (hz : z.ok p t)
    (hw : w ∈ Icc (t.pt p.s) (z.next.pt p.s))
    (hend : p.height k (z.next.pt p.s) ≤ z.next.a/(p.s:ℝ)) :
    p.height k w ≤ z.value p t w ∧ p.cap k w (p.height k w) := by
  obtain ⟨hs,he,_,hg,hA,_⟩ := Parameters.props hp
  have he' := div_nonneg he hs.le
  have hxy : (t.x:ℝ) < z.next.x := by
    have h' := hz
    simp only [Piece.ok, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact_mod_cast h'.1.1.1
  have hw₀ := (Knot.bounds ht hs).1.trans hw.1
  have hz₀ := (Knot.bounds hn hs).1
  have h₁ := cell_integral hs hxy hw (density_integrable k he' hw₀ hz₀)
    (fun r hr => (Piece.sound hk hp ht hn hz hr).1)
  have h₂ := tail_split k he' hw₀ hz₀
  have h₃ : p.height k w ≤ z.value p t w := by
    unfold Parameters.height at hend ⊢
    rw [← h₂]
    exact (add_le_add_right hend _).trans h₁
  refine ⟨h₃, (Piece.sound hk hp ht hn hz hw).2.mono (div_nonneg (hg.trans hA) hs.le) ?_ h₃⟩
  exact (mul_le_of_le_one_right (div_nonneg hg hs.le) (scale_le_one k hw₀)).trans
    (div_le_div_of_nonneg_right hA hs.le)

end
end HeunSpectralTrees.Spatial
