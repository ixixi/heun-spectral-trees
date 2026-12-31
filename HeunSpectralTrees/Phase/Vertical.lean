module
public import HeunSpectralTrees.Phase.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The vertical interpolation step inside one affine panel. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase.Grid

theorem Panel.strip {p : Panel} {l u s n : ℕ} {e : Entry} {a b : ℝ} (h : panel p = true)
    (he : e ∈ tests p.upper) (hl : p.first ≤ l) (hu : u ≤ p.last)
    (hs : s = 1 ∧ l = 0 ∨ s = 3 ∧ (l = 3 ∨ l = 200))
    (hin : ∀ i ∈ knots l u s, i ∈ rows p)
    (hb : frac l ≤ b) (hb' : b ≤ frac u) (ha : p.L b ≤ a) (ha' : a ≤ p.U b)
    (hn : 6*n ≤ 200) (hd : frac (6*n) ≤ b) :
    ‖e.value a b‖ ≤ (tab p.short n:ℝ)/1000 := by
  have hm : s = 1 ∨ s = 3 ∨ s = 6 := by omega
  obtain ⟨i,hi,j,hj,hij,hji,hmx,t,ht,hb₀⟩ := knot_cover hm hb hb'
  have hlu : l ≤ u := by
    have h' := hb.trans hb'
    unfold frac at h'
    have h'' : (l:ℝ) ≤ u := by linarith
    exact_mod_cast h''
  obtain ⟨hli,hiu⟩ := knot_bounds hlu hm hi
  obtain ⟨hlj,hju⟩ := knot_bounds hlu hm hj
  have he₀ : 6*n ≤ i := by
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,(rfl|rfl)⟩
    · simpa using hmx (6*n) (by simpa using hd)
    · by_cases hn₀ : n = 0
      · omega
      have h' : 3 + (2*n-1)*3 = 6*n := by omega
      simpa only [h'] using hmx (2*n-1) (by rwa [h'])
    · omega
  obtain ⟨r,hr,hr₀⟩ := between ha ha'
  have e₀ : a = p.atFrac r b := by rw [atFrac,blend,mul_comm _ r]; exact hr₀
  let da := p.atFrac r (frac j)-p.atFrac r (frac i)
  have hd₀ : a = p.atFrac r (frac i)+t*da := by
    rw [e₀,hb₀,p.linear]
  have hdb := frac_gap hij hji
  have hda : |da| ≤ 2*frac s := p.lipschitz hdb hr
  obtain ⟨ha₀,hb₁,hs₁⟩ := Panel.triangle ((frac_mono hl).trans hb) (hb'.trans (frac_mono hu)) ha ha'
  have h₀ : ‖e.value (a+(-t)*da) (b+(-t)*(frac j-frac i))‖ ≤
      (tab p.short n:ℝ)/1000 - 49*(frac s)^2 := by
    rw [show a+(-t)*da = p.atFrac r (frac i) by linarith,
      show b+(-t)*(frac j-frac i) = frac i by linarith]
    exact row_bound h (hin i hi) (hl.trans hli) (hiu.trans hu) he hr (by omega) (by omega)
  have h₁ : ‖e.value (a+(1-t)*da) (b+(1-t)*(frac j-frac i))‖ ≤
      (tab p.short n:ℝ)/1000 - 49*(frac s)^2 := by
    rw [show a+(1-t)*da = p.atFrac r (frac j) by unfold da at *; linarith,
      show b+(1-t)*(frac j-frac i) = frac j by linarith]
    exact row_bound h (hin j hj) (hl.trans hlj) (hju.trans hu) he hr (by omega) (by omega)
  refine (Entry.interpolate (tests_good he) ha₀ hb₁ hs₁ ht hda hdb
    (fun _ hg => Form.vertical hg hda hdb) h₀ h₁).trans ?_
  exact le_of_eq (by ring)

theorem Panel.estimate {p : Panel} {n : ℕ} {e : Entry} {a b : ℝ} (h : panel p = true)
    (he : e ∈ tests p.upper) (hb : frac p.first ≤ b) (hb' : b ≤ frac p.last)
    (ha : p.L b ≤ a) (ha' : a ≤ p.U b) (hn : n ≤ 19) (hd : frac (6*n) ≤ b) :
    ‖e.value a b‖ ≤ (tab p.short n:ℝ)/1000 := by
  by_cases hp : p = .top
  · subst p
    exact strip (s := 3) h he le_rfl le_rfl (by right; exact ⟨rfl,.inr rfl⟩)
      (fun _ hi => hi) hb hb' ha ha' (by omega) hd
  have e₀ : p.first = 0 := by cases p <;> first | rfl | contradiction
  have e₁ : 3 ≤ p.last := by cases p <;> decide
  have e₂ : rows p = knots 0 3 1 ++ knots 3 p.last 3 := by
    cases p
    · rfl
    · rfl
    · rfl
    · exact False.elim (hp rfl)
  rw [e₀] at hb
  rcases le_total b (frac 3) with h₃|h₃
  · exact strip (s := 1) h he e₀.le e₁ (.inl ⟨rfl,rfl⟩)
      (fun _ hi => e₂.symm ▸ List.mem_append_left _ hi) hb h₃ ha ha' (by omega) hd
  · exact strip (s := 3) h he (by omega) le_rfl (.inr ⟨rfl,.inl rfl⟩)
      (fun _ hi => e₂.symm ▸ List.mem_append_right _ hi) h₃ hb' ha ha' (by omega) hd

end HeunSpectralTrees.Phase.Grid
