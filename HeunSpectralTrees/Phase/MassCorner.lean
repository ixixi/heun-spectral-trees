module

public import HeunSpectralTrees.Phase.CapLimit

@[expose] public section

/-! Evaluation on a rectangle of masses. The ordered-width case also includes the
diagonal comparison needed when the shorter interval carries the larger mass. -/

namespace HeunSpectralTrees.Phase

noncomputable section

def pair (a b x y z r s : ℝ) :=
  ‖(r:ℂ)*response a x y - (s:ℂ)*response (-b) x z‖

theorem corner_le {r s T V S D : ℝ} {x y : ℂ} (hs : 0 ≤ s) (he : s ≤ r)
    (hr : r ≤ T) (hv : s ≤ V) (hs₀ : 0 ≤ S) (hx : ‖x‖ ≤ S) (hd : ‖x-y‖ ≤ D) :
    ‖(r:ℂ)*x - (s:ℂ)*y‖ ≤ T*S + V*max 0 (D-S) := by
  refine (split_mass hs he hx hd).trans ?_
  rw [show (r-s)*S + s*D = r*S + s*(D-S) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right hr hs₀)
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) hs).trans
      (mul_le_mul_of_nonneg_right hv (le_max_left _ _)))

theorem pair_swap (a b x y z r s : ℝ) : pair a b x y z r s = pair b a x z y s r := by
  unfold pair
  rw [response_neg,response_neg,← Complex.norm_conj ((r:ℂ)*_ - _),map_sub,map_mul,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal,starRingEnd_self_apply,norm_sub_rev]

theorem Slabs.swap {a b x y z : ℝ} (h : Slabs a b x y z) : Slabs b a x z y := by
  refine ⟨h.seam,h.left,h.right,h.avgLeft,h.avgRight,?_⟩
  rw [add_comm b a,show (a+b)*x+b*z+a*y = (a+b)*x+a*y+b*z by ring]
  exact h.total

namespace Cells

theorem ordered_bound {k m K U : ℕ} {h : Bool} (ok : Certified k K U h)
    (hk : 0 < k) (hkm : k ≤ m) (hK : 0 < K)
    {a b x y z r s : ℝ} (hb : 0 < b) (hba : b ≤ a) (hs : a+b ≤ if h then 1/2 else 1)
    (ht : Slabs a b x y z) (hr : 0 ≤ r) (hs' : 0 ≤ s)
    (hra : r ≤ capT m ((K:ℝ)/4*a)) (hsb : s ≤ capT m ((K:ℝ)/4*b)) :
    pair a b x y z r s ≤ (U:ℝ)/1000 := by
  have ha := hb.trans_le hba
  have ha' : a ≤ 1 := by split at hs <;> linarith
  obtain ⟨i,hi⟩ := covered ha ha'
  obtain ⟨j,hj⟩ := covered hb (hba.trans ha')
  obtain ⟨T,hT,hL⟩ := ok
  have hta : r ≤ mass T i := mass_cell hkm hK (hk.trans_le hkm) (hT i hi.1) ha hi hra
  have htb : s ≤ mass T j := mass_cell hkm hK (hk.trans_le hkm) (hT j hj.1) hb hj hsb
  have hd := dual_cell hb hba hs hj ht
  rcases le_total s r with hsr|hrs
  · have hz := single hi ha ha' x y ht.seam ht.right ht.avgRight
    exact (corner_le hs' hsr hta htb ((norm_nonneg _).trans hz) hz hd).trans
      (limit_real hL hi.1 hj.1 (ordered hi hj hba))
  · have hz : ‖response (-b) x z‖ ≤ S j := by
      rw [response_neg,Complex.norm_conj]
      exact single hj hb (hba.trans ha') x z ht.seam ht.left ht.avgLeft
    unfold pair
    rw [norm_sub_rev]
    unfold contrast at hd
    rw [norm_sub_rev] at hd
    exact (corner_le hr hrs htb (hrs.trans htb) ((norm_nonneg _).trans hz) hz hd).trans
      (limit_real hL hj.1 hj.1 le_rfl)

theorem actual_bound {k m K U : ℕ} {h : Bool} (ok : Certified k K U h)
    (hk : 0 < k) (hkm : k ≤ m) (hK : 0 < K)
    {a b x y z r s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ if h then 1/2 else 1)
    (ht : Slabs a b x y z) (hr : 0 ≤ r) (hs' : 0 ≤ s)
    (hra : r ≤ capT m ((K:ℝ)/4*a)) (hsb : s ≤ capT m ((K:ℝ)/4*b)) :
    pair a b x y z r s ≤ (U:ℝ)/1000 := by
  rcases le_total b a with hba|hab
  · exact ordered_bound ok hk hkm hK hb hba hs ht hr hs' hra hsb
  · rw [pair_swap]
    rw [add_comm] at hs
    exact ordered_bound ok hk hkm hK ha hab hs ht.swap hs' hr hsb hra

end Cells
end
end HeunSpectralTrees.Phase
