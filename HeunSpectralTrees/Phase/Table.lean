module
public import HeunSpectralTrees.Phase.Coverage
public import HeunSpectralTrees.Phase.Vertical
public import HeunSpectralTrees.Phase.Panels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Both columns of the table, for all real widths and all allowed endpoints. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Grid

theorem panel_bound (p : Panel) {n : ℕ} {e : Entry} {a b : ℝ}
    (he : e ∈ tests p.upper) (hb : frac p.first ≤ b) (hb' : b ≤ frac p.last)
    (ha : p.L b ≤ a) (ha' : a ≤ p.U b) (hn : n ≤ 19) (hd : frac (6*n) ≤ b) :
    ‖e.value a b‖ ≤ (tab p.short n:ℝ)/1000 :=
  Panel.estimate (all_panels p) he hb hb' ha ha' hn hd

theorem tested_full {a b : ℝ} {n : ℕ} (hb : 0 ≤ b) (hba : b ≤ a) (hs : a+b ≤ 1)
    (hn : n ≤ 19) (hd : (n:ℝ)/100 ≤ b) :
    TestedNorm a b ((tab false n:ℝ)/1000) := by
  have hd' : frac (6*n) ≤ b := by unfold frac; push_cast; linarith
  apply tests_cover
  · intro hl p hp
    exact panel_bound .low (a := a) (b := b) (n := n) (e := p) hp
      (by norm_num [Panel.first,frac]; linarith)
      (by norm_num [Panel.last,frac]; linarith)
      hba (by change a ≤ 1-2*b; linarith) hn hd'
  · intro hu p hp
    rcases le_total b (1/3) with h|h
    · exact panel_bound .high (a := a) (b := b) (n := n) (e := p) hp
        (by norm_num [Panel.first,frac]; linarith)
        (by norm_num [Panel.last,frac]; linarith)
        (by change 1-2*b ≤ a; linarith) (by change a ≤ 1-b; linarith) hn hd'
    · exact panel_bound .top (a := a) (b := b) (n := n) (e := p) hp
        (by norm_num [Panel.first,frac]; linarith)
        (by norm_num [Panel.last,frac]; linarith)
        hba (by change a ≤ 1-b; linarith) hn hd'

theorem tested_half {a b : ℝ} {n : ℕ} (hb : 0 ≤ b) (hba : b ≤ a) (hs : a+b ≤ 1/2)
    (hn : n ≤ 19) (hd : (n:ℝ)/100 ≤ b) :
    TestedNorm a b ((tab true n:ℝ)/1000) := by
  have hd' : frac (6*n) ≤ b := by unfold frac; push_cast; linarith
  apply tests_cover
  · intro _ p hp
    exact panel_bound .half (a := a) (b := b) (n := n) (e := p) hp
      (by norm_num [Panel.first,frac]; linarith)
      (by norm_num [Panel.last,frac]; linarith)
      hba (by change a ≤ 1/2-b; linarith) hn hd'
  · intro hu
    linarith

theorem phase_table {a b x y z : ℝ} {n : ℕ} {half : Bool}
    (hb : 0 < b) (hba : b ≤ a) (hs : a+b ≤ if half then 1/2 else 1)
    (hn : n ≤ 19) (hd : (n:ℝ)/100 ≤ b) (ht : Slabs a b x y z) :
    ‖contrast a b x y z‖ ≤ (tab half n:ℝ)/1000 := by
  cases half
  · exact TestedNorm.le (tested_full hb.le hba hs hn hd) hb hba hs ht
  · change a+b ≤ 1/2 at hs
    exact TestedNorm.le (tested_half hb.le hba hs hn hd) hb hba (by linarith) ht

end HeunSpectralTrees.Phase
