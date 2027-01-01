module

public import HeunSpectralTrees.Velocity.Change

@[expose] public section

/-! # From the short interval estimate to global angular Lipschitz continuity -/

namespace HeunSpectralTrees.Velocity
open Complex Set Filter Topology

theorem local_global {W : ℝ → ℂ} {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (h : ∀ t y, |y-t| < r → ‖W y-W t‖ ≤ K*|y-t|) : ∃ C, LipschitzWith C W := by
  refine ⟨⟨K,hK⟩,LipschitzWith.of_dist_le_mul fun y t => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (|y-t|/r)
  have hn' : 0 < (n:ℝ) := (by positivity : 0 ≤ |y-t|/r).trans_lt hn
  let δ := (y-t)/(n:ℝ)
  have hs : |δ| < r := by
    rw [show |δ| = |y-t|/(n:ℝ) by unfold δ; rw [abs_div,abs_of_pos hn'],
      div_lt_iff₀ hn',mul_comm]
    exact (div_lt_iff₀ hr).mp hn
  have sum (m : ℕ) : ‖W (t+(m:ℝ)*δ) - W t‖ ≤ (m:ℝ)*(K*|δ|) := by
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      rw [add_mul,one_mul,add_mul,one_mul,← add_assoc,add_comm ((m:ℝ)*(K*|δ|))]
      have hb := h (t+(m:ℝ)*δ) (t+(m:ℝ)*δ+δ) (by simpa using hs)
      rw [add_sub_cancel_left] at hb
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb ih)
  have e : (n:ℝ)*δ = y-t := mul_div_cancel₀ _ hn'.ne'
  have e' : (n:ℝ)*|δ| = |y-t| := by rw [← e,abs_mul,abs_of_pos hn']
  have hu := sum n
  rw [e,add_sub_cancel,mul_left_comm,e'] at hu
  rw [dist_eq_norm,Real.dist_eq]
  exact hu

theorem radius {L m : ℝ} (hL : 0 ≤ L) (hm : 0 < m) :
    ∃ r > (0:ℝ), L*r ≤ m/2 := by
  refine ⟨m/2/(L+1),by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ m/2/(L+1))).trans_eq (mul_div_cancel₀ _ (by positivity : L+1 ≠ 0))

theorem lift_lipschitz {G W : ℝ → ℂ} {m : ℝ} (hm : 0 < m) (hn : ∀ t, m ≤ ‖G t‖)
    (hG : ∃ K, LipschitzWith K G) (hW : Continuous W) (he : ∀ x, exp (W x) = G x) :
    ∃ C, LipschitzWith C W := by
  obtain ⟨K,hK⟩ := hG
  obtain ⟨r,hr,hr'⟩ := radius K.coe_nonneg hm
  refine local_global (K := 3/2*((K:ℝ)/m)) (by positivity) hr (fun t y hy =>
    short_log hK.continuous hW he hm (hn t) K.coe_nonneg hr ?_ hr' hy)
  intro z _
  simpa only [dist_eq_norm,Real.norm_eq_abs] using hK.dist_le_mul z t

end HeunSpectralTrees.Velocity
