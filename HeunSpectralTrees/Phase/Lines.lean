module
public import HeunSpectralTrees.Phase.Horizontal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The four panels have affine edges. Interpolating corresponding horizontal fractions
between two rows stays within one panel. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase.Grid

def Panel.L (p : Panel) (b : ℝ) :=
  match p with
  | .high => 1-2*b
  | _ => b

def Panel.U (p : Panel) (b : ℝ) :=
  match p with
  | .half => 1/2-b
  | .low => 1-2*b
  | _ => 1-b

def Panel.atFrac (p : Panel) (r b : ℝ) := blend (p.L b) (p.U b) r

theorem Panel.edges {p : Panel} {j : ℕ} (hu : j ≤ p.last) :
    p.L (frac j) = frac (p.left j) ∧ p.U (frac j) = frac (p.right j) := by
  cases p <;> simp only [last,L,U,frac,left,right] at *
  · rw [Nat.cast_sub (show j ≤ 300 by omega)]
    push_cast
    constructor <;> first | trivial | ring
  · rw [Nat.cast_sub (show 2*j ≤ 600 by omega)]
    push_cast
    constructor <;> first | trivial | ring
  · rw [Nat.cast_sub (show 2*j ≤ 600 by omega),Nat.cast_sub (show j ≤ 600 by omega)]
    push_cast
    constructor <;> ring
  · rw [Nat.cast_sub (show j ≤ 600 by omega)]
    push_cast
    constructor <;> first | trivial | ring

theorem Panel.linear (p : Panel) (b c t r : ℝ) :
    p.atFrac r (b+t*(c-b)) = p.atFrac r b+t*(p.atFrac r c-p.atFrac r b) := by
  cases p <;> unfold atFrac blend <;> simp only [L,U] <;> ring

theorem Panel.lipschitz (p : Panel) {b c e r : ℝ} (h : |c-b| ≤ e)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    |p.atFrac r c-p.atFrac r b| ≤ 2*e := by
  have he := (abs_nonneg _).trans h
  have ee : p.atFrac r c-p.atFrac r b = blend (p.L c-p.L b) (p.U c-p.U b) r := by
    unfold atFrac blend
    ring
  rw [ee]
  rw [abs_le] at h
  refine abs_blend ?_ ?_ hr
  all_goals cases p <;> simp only [L,U,abs_le] <;> constructor <;> linarith

theorem Panel.triangle {p : Panel} {a b : ℝ} (hl : frac p.first ≤ b) (hu : b ≤ frac p.last)
    (ha : p.L b ≤ a) (ha' : a ≤ p.U b) : 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 := by
  cases p <;> simp only [first,last,L,U,frac] at * <;> push_cast at * <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem Panel.row_bound {p : Panel} {i s n : ℕ} {e : Entry} {r : ℝ}
    (h : panel p = true) (hi : i ∈ rows p) (hl : p.first ≤ i) (hu : i ≤ p.last)
    (he : e ∈ tests p.upper) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hn : n ≤ i/6) (hs : s = 1 ∨ s = 3 ∧ 3 ≤ i) :
    ‖e.value (p.atFrac r (frac i)) (frac i)‖ ≤
      (tab p.short n:ℝ)/1000 - 49*(frac s)^2 := by
  have e₀ : p.atFrac r (frac i) = frac (p.left i) + (frac (p.right i)-frac (p.left i))*r := by
    rw [atFrac,blend,(edges hu).1,(edges hu).2]
  have hd := sub_nonneg.mpr (frac_mono (bounds hl hu).1)
  refine (horizontal (List.all_eq_true.mp h i hi) hl hu he
    (e := e) (a := p.atFrac r (frac i)) ?_ ?_).trans ?_
  · rw [e₀]
    exact le_add_of_nonneg_right (mul_nonneg hd hr.1)
  · rw [e₀]
    linarith only [mul_nonneg hd (sub_nonneg.mpr hr.2)]
  refine sub_le_sub (div_le_div_of_nonneg_right ?_ (by norm_num)) ?_
  · exact_mod_cast tab_anti p.short hn
  · rcases hs with rfl|⟨rfl,hs⟩
    · unfold reserve frac
      split <;> norm_num
    · simp only [reserve,ite_eq_right (not_lt.mpr hs),frac]
      norm_num

end HeunSpectralTrees.Phase.Grid
