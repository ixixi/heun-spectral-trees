module
public import HeunSpectralTrees.Phase.Knots
public import HeunSpectralTrees.Phase.Node
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! The horizontal interpolation step, with the vertical part of the error held in reserve. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase.Grid

theorem tail_tab {n : ℕ} (h : Bool) (hn : 19 ≤ n) : tab h n = 818 := by
  unfold tab
  rw [ite_eq_right (by omega : ¬ n < 8),
    ite_eq_right (by omega : ¬ n < 9),
    ite_eq_right (by omega : ¬ n < 10),
    ite_eq_right (by omega : ¬ n < 11),
    ite_eq_right (by omega : ¬ n < 12),
    ite_eq_right (by omega : ¬ n < 13),
    ite_eq_right (by omega : ¬ n < 14),
    ite_eq_right (by omega : ¬ n < 15),
    ite_eq_right (by omega : ¬ n < 16),
    ite_eq_right (by omega : ¬ n < 17),
    ite_eq_right (by omega : ¬ n < 18),
    ite_eq_right (by omega : ¬ n < 19)]

theorem tab_lower (h : Bool) (k : ℕ) : 818 ≤ tab h k := by
  rcases lt_or_ge k 19 with hk|hk
  · cases h <;> interval_cases k <;> decide +kernel
  · exact le_of_eq (tail_tab h hk).symm

theorem tab_anti (h : Bool) : Antitone (tab h) := by
  apply antitone_nat_of_succ_le
  intro n
  rcases lt_or_ge n 19 with hn|hn
  · cases h <;> interval_cases n <;> decide +kernel
  · rw [tail_tab h hn,tail_tab h (by omega : 19 ≤ n+1)]

theorem Panel.bounds {p : Panel} {j : ℕ} (hl : p.first ≤ j) (hu : j ≤ p.last) :
    p.left j ≤ p.right j ∧ p.right j+j ≤ 600 := by
  cases p <;> simp only [first,last,left,right] at * <;> omega

theorem frac_gap {i j s : ℕ} (hij : i ≤ j) (hji : j ≤ i+s) :
    |frac j-frac i| ≤ frac s := by
  have h : (j:ℝ) ≤ (i:ℝ)+s := by exact_mod_cast hji
  rw [abs_of_nonneg (sub_nonneg.mpr (frac_mono hij))]
  unfold frac
  linarith

theorem row_limit {p : Panel} {i j : ℕ} {e : Entry} (h : row p j = true)
    (hl : p.first ≤ j) (hu : j ≤ p.last) (he : e ∈ tests p.upper)
    (hi : i ∈ columns p j) :
    ‖e.value (frac i) (frac j)‖ ≤ ((target p j:ℝ)+1)/10^6 := by
  obtain ⟨hle,hs⟩ := Panel.bounds hl hu
  have hm : step j = 1 ∨ step j = 3 ∨ step j = 6 := by unfold step; split <;> omega
  have h' := (knot_bounds hle hm hi).2
  exact node (tests_good he) (by omega) (List.all_eq_true.mp (List.all_eq_true.mp h i hi) e he)

theorem horizontal_budget (p : Panel) (j : ℕ) :
    ((target p j:ℝ)+1)/10^6 +
      (20*((frac (step j))^2+(0:ℝ)^2)+(16/5)*(frac (step j)+0)*(4*frac (step j)))/4 ≤
    (tab p.short (j/6):ℝ)/1000 - (reserve j:ℝ)/10^6 := by
  have h := tab_lower p.short (j/6)
  have hd : debit j ≤ tab p.short (j/6)*1000 := by unfold debit; split <;> omega
  rw [target,Nat.cast_sub hd,Nat.cast_mul]
  unfold reserve debit step frac
  split <;> push_cast <;> linarith

theorem horizontal {p : Panel} {j : ℕ} {e : Entry} (h : row p j = true)
    (hl : p.first ≤ j) (hu : j ≤ p.last) (he : e ∈ tests p.upper)
    {a : ℝ} (hal : frac (p.left j) ≤ a) (hau : a ≤ frac (p.right j)) :
    ‖e.value a (frac j)‖ ≤
      (tab p.short (j/6):ℝ)/1000 - (reserve j:ℝ)/10^6 := by
  have hm : step j = 1 ∨ step j = 3 ∨ step j = 6 := by unfold step; split <;> omega
  obtain ⟨i,hi,k,hk,hik,hki,_,t,ht,ha⟩ := knot_cover hm hal hau
  have hd := frac_gap hik hki
  have h0 : 0 ≤ a := (show 0 ≤ frac (p.left j) by unfold frac; positivity).trans hal
  have h1 : 0 ≤ frac j := by unfold frac; positivity
  have h2 : a+frac j ≤ 1 := by
    have h' : (p.right j:ℝ)+j ≤ 600 := by exact_mod_cast (Panel.bounds hl hu).2
    unfold frac at hau ⊢
    linarith
  refine le_trans ?_ (horizontal_budget p j)
  refine Entry.interpolate (tests_good he) h0 h1 h2 ht hd
    (le_of_eq (abs_zero (α := ℝ))) (fun _ hg => Form.horizontal hg hd) ?_ ?_
  · rw [mul_zero,add_zero,show a + (-t)*(frac k-frac i) = frac i by linarith]
    exact row_limit h hl hu he hi
  · rw [mul_zero,add_zero,show a + (1-t)*(frac k-frac i) = frac k by linarith]
    exact row_limit h hl hu he hk

end HeunSpectralTrees.Phase.Grid
