module

public import HeunSpectralTrees.Phase.Single
public import HeunSpectralTrees.Phase.UpperCap
public import HeunSpectralTrees.Phase.Table
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Sixteen width intervals. Endpoints have denominator 2000, and the upper bounds
for single-interval norms and mass fractions have denominator one million. -/

namespace HeunSpectralTrees.Phase.Cells

noncomputable section

def lo : ℕ → ℕ
  | 0 => 0
  | 1 => 160
  | 2 => 165
  | 3 => 180
  | 4 => 200
  | 5 => 220
  | 6 => 240
  | 7 => 245
  | 8 => 260
  | 9 => 280
  | 10 => 281
  | 11 => 300
  | 12 => 320
  | 13 => 340
  | 14 => 360
  | _ => 380

def hi : ℕ → ℕ
  | 0 => 160
  | 1 => 165
  | 2 => 180
  | 3 => 200
  | 4 => 220
  | 5 => 240
  | 6 => 245
  | 7 => 260
  | 8 => 280
  | 9 => 281
  | 10 => 300
  | 11 => 320
  | 12 => 340
  | 13 => 360
  | 14 => 380
  | _ => 2000

def sing : ℕ → ℕ
  | 0 => 1000000
  | 1 => 910382
  | 2 => 907307
  | 3 => 897986
  | 4 => 885359
  | 5 => 872520
  | 6 => 859463
  | 7 => 856185
  | 8 => 846257
  | 9 => 832825
  | 10 => 832185
  | 11 => 819309
  | 12 => 805616
  | 13 => 791797
  | 14 => 777869
  | _ => 810000


def left (i : ℕ) := (lo i:ℝ)/2000
def right (i : ℕ) := (hi i:ℝ)/2000
def S (i : ℕ) := (sing i:ℝ)/10^6

def InCell (i : ℕ) (a : ℝ) := i < 16 ∧ left i < a ∧ a ≤ right i

set_option maxHeartbeats 700000 in
theorem covered {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) : ∃ i, InCell i a := by
  rcases le_or_gt a (160/2000) with h0|h0
  · exact ⟨0, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (165/2000) with h1|h1
  · exact ⟨1, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (180/2000) with h2|h2
  · exact ⟨2, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (200/2000) with h3|h3
  · exact ⟨3, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (220/2000) with h4|h4
  · exact ⟨4, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (240/2000) with h5|h5
  · exact ⟨5, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (245/2000) with h6|h6
  · exact ⟨6, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (260/2000) with h7|h7
  · exact ⟨7, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (280/2000) with h8|h8
  · exact ⟨8, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (281/2000) with h9|h9
  · exact ⟨9, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (300/2000) with h10|h10
  · exact ⟨10, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (320/2000) with h11|h11
  · exact ⟨11, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (340/2000) with h12|h12
  · exact ⟨12, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (360/2000) with h13|h13
  · exact ⟨13, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  rcases le_or_gt a (380/2000) with h14|h14
  · exact ⟨14, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩
  exact ⟨15, by decide, by norm_num [left,lo]; linarith, by norm_num [right,hi]; linarith⟩

theorem ordered {a b : ℝ} {i j : ℕ} (ha : InCell i a) (hb : InCell j b) (h : b ≤ a) : j ≤ i := by
  by_contra! hji
  have hh : ∀ x y : Fin 16, x < y → hi x.val ≤ lo y.val := by decide +kernel
  have he := hh ⟨i,ha.1⟩ ⟨j,hb.1⟩ hji
  have h' : (hi i:ℝ) ≤ (lo j:ℝ) := by exact_mod_cast he
  exact not_lt_of_ge (div_le_div_of_nonneg_right h' (by norm_num : (0:ℝ) ≤ 2000))
    (hb.2.1.trans_le (h.trans ha.2.2))

set_option maxHeartbeats 1600000 in
theorem single {i : ℕ} {a : ℝ} (hc : InCell i a) (ha : 0 < a) (ha' : a ≤ 1) :
    Single a (S i) := by
  obtain ⟨hi',hl,hr⟩ := hc
  rcases lt_or_ge i 15 with hi''|hi''
  · refine single_cell (a := a) (l := left i) (r := right i) (S := S i)
      ha (by unfold left; positivity) hl.le hr ?_ ?_ ?_
    all_goals interval_cases i <;> norm_num [right,hi,S,sing,sincUpper,left,lo]
  · have h15 : i = 15 := by omega
    subst i
    have e : S 15 = 81/100 := by norm_num [S,sing]
    rw [e]
    refine single_large ?_ ha'
    norm_num [left,lo] at hl
    linarith

def Cap (k K i T : ℕ) : Prop :=
  ∀ m : ℕ, k ≤ m → capT m ((K:ℝ)*hi i/8000) ≤ (T:ℝ)/10^6

theorem cap_one (k K i : ℕ) : Cap k K i 1000000 := by
  intro m _
  simpa only [show ((1000000:ℕ):ℝ)/10^6 = 1 by norm_num] using capT_le_one (k := m)
    ((K:ℝ)*hi i/8000)

theorem cap_cell {k K i T : ℕ} {v : ℝ} (hk : 0 < k)
    (hw : 0 < (K:ℝ)*hi i/8000) (hw' : (K:ℝ)*hi i/8000 < 1)
    (hv : 0 < v) (hv' : v < 1)
    (hp : 1 ≤ v*exp6 ((k:ℝ)*(1/((K:ℝ)*hi i/8000)-1)))
    (ht : v/((K:ℝ)*hi i/8000)+major v/k/((k:ℝ)+1) ≤ (T:ℝ)/10^6) :
    Cap k K i T := fun _ h => capT_major hk h hw hw' hv hv' hp ht

end
end HeunSpectralTrees.Phase.Cells
