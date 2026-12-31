module
public import HeunSpectralTrees.Phase.Faces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Thirteen affine tests for the support function of the three endpoint values. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase

/-- The tests enlarge a few boundary edges of the six-slab region.
The last three tests depend on the side of the line a + 2 b = 1. -/
inductive Test (a b : ℝ) : ℝ → ℝ → ℝ → Prop where
  | A : Test a b 1 (-1) (-1)
  | C : Test a b 1 (1-2*a) (-1)
  | D : Test a b 1 (1-2*a) (1-4*a-2*b)
  | F : Test a b (1-2*a) 1 (-1)
  | G : Test a b (2*b-1) 1 (-1)
  | H : Test a b (1-2*(a+b)) 1 1
  | I : Test a b (1-2*a) 1 (1-2*(a+b))
  | J : Test a b (2*a+4*b-3) 1 (1-2*(a+b))
  | K : Test a b (4*a+2*b-3) (1-2*(a+b)) 1
  | L : Test a b (1-2*b) (1-2*(a+b)) 1
  | B (h : a+2*b ≤ 1) : Test a b 1 (-1) (1-2*b)
  | E (h : a+2*b ≤ 1) : Test a b 1 (1-2*a-4*b) (1-2*b)
  | M (h : 1 ≤ a+2*b) : Test a b 1 (-1) (3-2*a-6*b)

def Tested (a b α β γ W : ℝ) : Prop :=
  ∀ {x y z : ℝ}, Test a b x y z → |α*x+β*y+γ*z| ≤ W

variable {a b α β γ W x y z : ℝ}

theorem Tested.cap (ok : Tested a b α β γ W) (hb : 0 < b) (hba : b ≤ a)
    (hs : a+b ≤ 1) (hd : 1 ≤ a+2*b) :
    -W ≤ α-β-γ + 2*γ*((a+b)*(1-(a+b))/b) ∧
      α-β-γ + 2*γ*((a+b)*(1-(a+b))/b) ≤ W := by
  have lo : 0 ≤ (a+b)*(1-(a+b))/b :=
    div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hs)) hb.le
  have hi : (a+b)*(1-(a+b))/b ≤ 2-a-3*b := by
    apply (div_le_iff₀ hb).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hd)]
  have p := abs_le.mp (ok .A)
  have q := abs_le.mp (ok (.M hd))
  rcases le_total 0 γ with h|h
  · constructor <;> linarith only [p.1,q.2,mul_nonneg h lo,mul_le_mul_of_nonneg_left hi h]
  · constructor <;> linarith only [p.2,q.1,mul_nonpos_of_nonpos_of_nonneg h lo,
      mul_le_mul_of_nonpos_left hi h]

theorem Tested.seam (ok : Tested a b α β γ W) (hb : 0 < b) (hba : b ≤ a)
    (hs : a+b ≤ 1) {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1-a) (hv : 0 ≤ v) (hv' : v ≤ 1-b)
    (hh : a*u+b*v ≤ (a+b)*(1-(a+b))) :
    -α+β+γ+(-2*β)*u+(-2*γ)*v ≤ W := by
  refine seam_face (hb.trans_le hba) hb hu hu' hv hv' hh ?_ ?_ ?_ ?_
  · linarith only [(abs_le.mp (ok .A)).1]
  · linarith only [(abs_le.mp (ok .C)).1]
  · linarith only [(abs_le.mp (ok .D)).1]
  · rcases le_total (a+2*b) 1 with hd|hd
    · left
      constructor <;> linarith only [(abs_le.mp (ok (.B hd))).1,(abs_le.mp (ok (.E hd))).1]
    · right
      linarith only [(ok.cap hb hba hs hd).1]

theorem Tested.first (ok : Tested a b α β γ W) (hb : 0 < b) (hba : b ≤ a)
    (hs : a+b ≤ 1) {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1-a) (hv : b-1 ≤ v)
    (hv' : v ≤ u) (huv : u-1 ≤ v)
    (hl : -(a+b)*(1-(a+b)) ≤ a*u+b*v) (hh : a*u+b*v ≤ (a+b)*(1-(a+b))) :
    -α+β+γ + (2*α-2*γ)*u + (2*γ)*v ≤ W := by
  refine outer_face (hb.trans_le hba) hb hu hu' hv hv' huv hl hh ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linarith only [(abs_le.mp (ok .A)).1]
  · linarith only [(abs_le.mp (ok .H)).2]
  · linarith only [(abs_le.mp (ok .I)).2]
  · linarith only [(abs_le.mp (ok .J)).2]
  · linarith only [(abs_le.mp (ok .G)).2]
  · linarith only [(abs_le.mp (ok .F)).2]
  · rcases le_total (a+2*b) 1 with hd|hd
    · left
      linarith only [(abs_le.mp (ok (.B hd))).1]
    · right
      rw [neg_div]
      linarith only [(ok.cap hb hba hs hd).1]

theorem Tested.second (ok : Tested a b α β γ W) (hb : 0 < b) (hba : b ≤ a)
    {u v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1-b) (hu : a-1 ≤ u)
    (hu' : u ≤ v) (huv : v-1 ≤ u)
    (hl : -(a+b)*(1-(a+b)) ≤ a*u+b*v) (hh : a*u+b*v ≤ (a+b)*(1-(a+b))) :
    -α+β+γ + (2*α-2*β)*v + (2*β)*u ≤ W := by
  refine outer_face hb (hb.trans_le hba) hv hv' hu hu' huv
    (by linarith only [hl]) (by linarith only [hh]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linarith only [(abs_le.mp (ok .A)).1]
  · linarith only [(abs_le.mp (ok .H)).2]
  · linarith only [(abs_le.mp (ok .L)).2]
  · linarith only [(abs_le.mp (ok .K)).2]
  · linarith only [(abs_le.mp (ok .F)).1]
  · linarith only [(abs_le.mp (ok .G)).1]
  · left
    linarith only [(abs_le.mp (ok .C)).1]

theorem Tested.negative (ok : Tested a b α β γ W) (hb : 0 < b) (hba : b ≤ a)
    (hs : a+b ≤ 1) (h : Slabs a b x y z) (hh : α-β-γ ≤ 0) :
    α*x+β*y+γ*z ≤ W := by
  obtain ⟨hx,hy,hz,hr,hl,ht⟩ := h
  rw [abs_le] at hx hy hz hr hl ht
  let u := (x+y)/2
  let v := (x+z)/2
  have hu : a-1 ≤ u ∧ u ≤ 1-a := by unfold u; constructor <;> linarith
  have hv : b-1 ≤ v ∧ v ≤ 1-b := by unfold v; constructor <;> linarith
  have hl' : -(a+b)*(1-(a+b)) ≤ a*u+b*v := by unfold u v; linarith only [ht.1]
  have hr' : a*u+b*v ≤ (a+b)*(1-(a+b)) := by unfold u v; linarith only [ht.2]
  by_cases h0 : 0 ≤ u ∨ 0 ≤ v
  · rcases le_total v u with h1|h1
    · have hh' := ok.first hb hba hs (u := u) (v := v) (by rcases h0 with p|p <;> linarith)
        hu.2 hv.1 h1 (by unfold u v; linarith only [hy.2,hz.1]) hl' hr'
      unfold u v at hh'
      linarith only [hh',mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hy.2)]
    · have hh' := ok.second hb hba (u := u) (v := v) (by rcases h0 with p|p <;> linarith)
        hv.2 hu.1 h1 (by unfold u v; linarith only [hz.2,hy.1]) hl' hr'
      unfold u v at hh'
      linarith only [hh',mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hz.2)]
  · push Not at h0
    have hh' := ok.seam hb hba hs (u := -u) (v := -v) (by linarith [h0.1])
      (by linarith [hu.1]) (by linarith [h0.2]) (by linarith [hv.1]) (by linarith only [hl'])
    unfold u v at hh'
    linarith only [hh',mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr hx.1)]

theorem Slabs.neg (h : Slabs a b x y z) : Slabs a b (-x) (-y) (-z) := by
  obtain ⟨hx,hy,hz,hr,hl,ht⟩ := h
  constructor
  · rwa [abs_neg]
  · rwa [abs_neg]
  · rwa [abs_neg]
  · rwa [← neg_add,abs_neg]
  · rwa [← neg_add,abs_neg]
  · simpa only [mul_neg,← neg_add,abs_neg] using ht

theorem Tested.le (ok : Tested a b α β γ W) (hb : 0 < b) (hba : b ≤ a)
    (hs : a+b ≤ 1) (h : Slabs a b x y z) : α*x+β*y+γ*z ≤ W := by
  rcases le_total (α-β-γ) 0 with hp|hn
  · exact ok.negative hb hba hs h hp
  have ok' : Tested a b (-α) (-β) (-γ) W := by
    intro r t s hv
    simpa only [neg_mul,← neg_add,abs_neg] using ok hv
  simpa only [neg_mul_neg] using ok'.negative hb hba hs h.neg (by linarith)

end HeunSpectralTrees.Phase
