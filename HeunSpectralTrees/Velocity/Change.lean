module

public import HeunSpectralTrees.Velocity.Lift

@[expose] public section

/-! # Bounds for a continuous branch in a disk and along a short interval -/

namespace HeunSpectralTrees.Velocity
open Complex Set Filter Topology
noncomputable section

theorem disk_log {z : ℂ} (h : ‖z-1‖ ≤ 1/2) : z ∈ slitPlane ∧ ‖log z‖ ≤ 3/2*‖z-1‖ := by
  have h₁ := mem_slitPlane_of_norm_lt_one (h.trans_lt one_half_lt_one)
  have h₂ := norm_log_one_add_half_le_self h
  rw [add_sub_cancel] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem log_change {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {G W : X → ℂ} (hc : Continuous G) (hw : Continuous W) (he : ∀ x, exp (W x) = G x)
    {t y : X} (ht : t ∈ s) (hy : y ∈ s) (h : ∀ x ∈ s, ‖G x-G t‖ ≤ ‖G t‖/2) :
    ‖W y-W t‖ ≤ 3/2*(‖G y-G t‖/‖G t‖) := by
  have hn : G t ≠ 0 := (he t) ▸ exp_ne_zero _
  have ha (x : X) : ‖G x/G t-1‖ = ‖G x-G t‖/‖G t‖ := by rw [← norm_div,sub_div,div_self hn]
  have hb (x) (hx : x ∈ s) : ‖G x/G t-1‖ ≤ 1/2 := by
    rw [ha,div_le_iff₀ (norm_pos_iff.mpr hn)]
    linarith only [h x hx]
  have hl : ContinuousOn (fun x => log (G x/G t)+W t) s :=
    ((hc.div_const _).continuousOn.clog fun x hx => (disk_log (hb x hx)).1).add continuousOn_const
  have e := unique_log hs hw.continuousOn hl (fun x hx => by
    rw [exp_add,exp_log (div_ne_zero (by rw [← he]; exact exp_ne_zero _) hn),he,he,
      div_mul_cancel₀ _ hn]) hy ht
  rw [div_self hn,log_one,zero_add,sub_self] at e
  rw [sub_eq_zero.mp e,add_sub_cancel_right,← ha]
  exact (disk_log (hb y hy)).2

theorem short_log {W G : ℝ → ℂ} (hc : Continuous G) (hw : Continuous W)
    (he : ∀ x, exp (W x) = G x) {m L r t : ℝ}
    (hm : 0 < m) (hn : m ≤ ‖G t‖) (hL : 0 ≤ L) (hr : 0 < r)
    (hg : ∀ z, |z-t| < r → ‖G z-G t‖ ≤ L*|z-t|)
    (hs : L*r ≤ m/2) {y : ℝ} (hy : |y-t| < r) :
    ‖W y-W t‖ ≤ (3/2*(L/m))*|y-t| := by
  let s := Ioo (t-r) (t+r)
  have ht : t ∈ s := ⟨by linarith,by linarith⟩
  have hy' : y ∈ s := by
    rw [abs_lt] at hy
    exact ⟨by linarith,by linarith⟩
  have h (z : ℝ) (hz : z ∈ s) : ‖G z-G t‖ ≤ ‖G t‖/2 := by
    have hz' : |z-t| < r := abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
    exact (hg z hz').trans ((mul_le_mul_of_nonneg_left hz'.le hL).trans
      (hs.trans (by linarith)))
  apply (log_change isPreconnected_Ioo hc hw he ht hy' h).trans
  rw [mul_assoc,div_mul_eq_mul_div L m]
  exact mul_le_mul_of_nonneg_left (((div_le_div_of_nonneg_right (hg y hy) (hm.trans_le hn).le).trans (div_le_div_of_nonneg_left (by positivity) hm hn))) (by norm_num)

end
end HeunSpectralTrees.Velocity
