module
public import HeunSpectralTrees.LowContact.Entry
public import HeunSpectralTrees.LowContact.Unequal
import Mathlib.Tactic.Linarith

/-! # No additional contact when entering or leaving the exchanged order -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector

variable (s : Sector) {a b m n : ℝ} {C : ℂ}

theorem disjoint_pair (hy : s.y=s.x) (hd : s.d=0) (hx : 0 < s.x)
    (hn : s.Y ≠ s.X) (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn' : 0 < n)
    (hA : s.entrance=C*a) (hD : s.present=C*(b+Complex.I*a)) (hY : s.alignmentYX C m n) :
    False := by
  have hd' := hd.trans_lt hx
  unfold alignmentYX at hY
  split at hY
  · rename_i h
    exact s.no_inward_YX hy hd' h hc hn' hm hY.1 hY.2
  · rename_i h
    have hv := s.hy.unequal (show Phase s.X (-s.y) by rw [hy];exact s.hx) hn
    obtain ⟨⟨e,he,h₁,h₂⟩,⟨t,ht,ht',h₃,h₄⟩⟩ := s.at_entrance hd hx
    obtain ⟨_,hh,hh',hp⟩ := prescribed_h hc ha hb hA hD he
    have eq := single_turn ht hp (by linarith) (by linarith)
    exact s.no_outward_YX hy hd' (lt_of_le_of_ne (not_lt.mp h) hv.symm) ha hn' hA hY he
      h₁ (by linarith) hh (eq ▸ ht')

theorem entry_separate (hd : s.d=0) (hx : 0 < s.x)
    (hn : s.Y ≠ s.X) (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn' : 0 < n)
    (hA : s.entrance=C*a) (hB : s.entrance+s.past=Complex.I*C*b)
    (hY : s.y=s.x → s.alignmentYX C m n) :
    s.x<s.y ∧ s.x+s.y+s.d<1 ∧ s.γ<1/2 := by
  have he := order_four_entry (norm_pos_iff.mpr s.ha.1) (chord_farther s.ha s.hc s.hg s.hg')
    s.hx s.hy s.hz hx (by linarith [s.x_le]) s.pos_u s.hu s.hxy (by linarith [s.y_le])
    hc ha hb hA hB
  have hp := (new_period hA hB).2
  refine ⟨lt_of_le_of_ne s.hxy fun h => ?_,by linarith [he.2],by rw [s.entry_angle hd];norm_num⟩
  exact s.disjoint_pair h.symm hd hx hn hc ha hb hm hn' hA hp (hY h.symm)

end HeunSpectralTrees.LowContact.Sector
