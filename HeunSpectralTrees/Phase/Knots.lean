module
public import HeunSpectralTrees.Phase.Numeric
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A closed interval is covered by the subintervals between consecutive grid indices.
The upper endpoint may be at a smaller distance than the regular spacing. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase.Grid

theorem between {x y a : ℝ} (hx : x ≤ a) (hy : a ≤ y) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, a = x + t*(y-x) := by
  rcases (hx.trans hy).eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
  · have d := sub_pos.mpr h
    exact ⟨(a-x)/(y-x),⟨div_nonneg (sub_nonneg.mpr hx) d.le,
      (div_le_one d).mpr (by linarith)⟩,by rw [div_mul_cancel₀ _ d.ne']; ring⟩

theorem frac_mono {i j : ℕ} (h : i ≤ j) : frac i ≤ frac j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem knot_bounds {l u s i : ℕ} (hlu : l ≤ u) (hs : s = 1 ∨ s = 3 ∨ s = 6)
    (hi : i ∈ knots l u s) : l ≤ i ∧ i ≤ u := by
  simp only [knots,List.mem_cons,List.mem_map,List.mem_range] at hi
  rcases hi with rfl|⟨k,hk,rfl⟩
  · exact ⟨hlu,le_rfl⟩
  · rcases hs with rfl|rfl|rfl <;> omega

theorem knot_cover {l u s : ℕ} (hs : s = 1 ∨ s = 3 ∨ s = 6)
    {a : ℝ} (hl : frac l ≤ a) (hu : a ≤ frac u) :
    ∃ i ∈ knots l u s, ∃ j ∈ knots l u s, i ≤ j ∧ j ≤ i+s ∧
      (∀ m, frac (l+m*s) ≤ a → l+m*s ≤ i) ∧
      ∃ t ∈ Set.Icc (0:ℝ) 1, a = frac i + t*(frac j-frac i) := by
  let z := ⌊600*a⌋₊
  have hl' : (l:ℝ) ≤ 600*a := by unfold frac at hl; linarith
  have hu' : 600*a ≤ (u:ℝ) := by unfold frac at hu; linarith
  have hn := (Nat.cast_nonneg (α := ℝ) l).trans hl'
  have hz : (z:ℝ) ≤ 600*a := Nat.floor_le hn
  have hz' : 600*a < (z:ℝ)+1 := Nat.lt_floor_add_one _
  have hlz : l ≤ z := Nat.le_floor hl'
  have hzu : z ≤ u := by exact_mod_cast hz.trans hu'
  let n := (z-l)/s
  let i := l+n*s
  let j := min u (i+s)
  have hi : i ∈ knots l u s := by
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n, List.mem_range.mpr ?_,rfl⟩)
    unfold n
    rcases hs with rfl|rfl|rfl <;> omega
  have hj : j ∈ knots l u s := by
    rcases le_total u (i+s) with h|h
    · rw [show j = u from min_eq_left h]
      exact List.mem_cons_self
    · have e : j = l+(n+1)*s := by
        rw [show j = i+s from min_eq_right h]
        unfold i
        ring
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n+1,List.mem_range.mpr ?_,e.symm⟩)
      unfold i at h
      rcases hs with rfl|rfl|rfl <;> omega
  have hiz : i ≤ z := by unfold i n; rcases hs with rfl|rfl|rfl <;> omega
  have hzt : z < i+s := by unfold i n; rcases hs with rfl|rfl|rfl <;> omega
  have hju : j ≤ i+s := min_le_right ..
  have hzj : z ≤ j := le_min hzu hzt.le
  refine ⟨i,hi,j,hj,hiz.trans hzj,hju,?_,between ?_ ?_⟩
  · intro m hda
    have hdz : l+m*s ≤ z := Nat.le_floor (by unfold frac at hda; linarith)
    unfold i n
    rcases hs with rfl|rfl|rfl <;> omega
  · unfold frac
    have h : (i:ℝ) ≤ z := by exact_mod_cast hiz
    linarith
  · rcases le_total u (i+s) with h|h
    · rwa [show j = u from min_eq_left h]
    · have h' : z+1 ≤ j := by rw [show j = i+s from min_eq_right h]; exact hzt
      have h'' : (z:ℝ)+1 ≤ j := by exact_mod_cast h'
      unfold frac
      linarith

end HeunSpectralTrees.Phase.Grid
