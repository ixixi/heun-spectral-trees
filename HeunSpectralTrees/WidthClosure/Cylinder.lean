module

public import HeunSpectralTrees.WidthClosure.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Backward growth out of a cluster away from the marked point -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Real

variable {k : ℕ} {X : Fin (k+1) → ℂ} {γ : ℝ → ℂ} {z : ℂ}
  {s M δ C ρ : ℝ} {j : Fin (k+1)}

theorem speed_near (hk : 2 ≤ k) (h : X ∈ normalizedTies k)
    (hr : RayAt (X,(0:ℂ)) γ) (hs : 0 < s) (hm : ‖X j‖ ≤ M) (hM : 0 < M)
    (hρ : 0 < ρ) (he : ∀ i, i ≠ j → ‖X i-z‖ ≤ ρ)
    (hd : 0 < δ) (hz : 2*δ ≤ ‖z‖) (hg : ‖γ s-z‖ ≤ δ) :
    ‖deriv γ s‖ ≤ (1+M/δ)*(‖γ s-z‖+ρ) := by
  have hh : δ ≤ ‖γ s‖ := by
    have ha := norm_sub_norm_le z (γ s)
    rw [norm_sub_rev] at ha
    linarith
  refine speed_domination hk h hr hs j (le_add_of_nonneg_right (by positivity))
    (by positivity) ?_ ?_
  · have ha := mul_le_mul_of_nonneg_left hh (show 0 ≤ M/δ by positivity)
    rw [div_mul_cancel₀ _ hd.ne'] at ha
    linarith [norm_sub_le (γ s) (X j)]
  · intro i hi
    have ha := norm_sub_le (γ s-z) (X i-z)
    rw [sub_sub_sub_cancel_right] at ha
    linarith [he i hi]

theorem reverse_growth (hk : 2 ≤ k) (h : X ∈ normalizedTies k)
    (hr : RayAt (X,(0:ℂ)) γ) (hs : 0 ≤ s)
    (hρ : 0 < ρ) (hd : 0 < δ) (hC : 0 < C) (hz : 2*δ ≤ ‖z‖)
    (hg : ‖γ s-z‖ < δ)
    (hv : ∀ u, 0 < u → ‖γ u-z‖ ≤ δ → ‖deriv γ u‖ ≤ C*(‖γ u-z‖+ρ)) :
    δ ≤ (‖γ s-z‖+ρ)*exp (C*s) := by
  have hc : Continuous (fun x => -‖γ x-z‖) := (hr.2.1.sub continuous_const).norm.neg
  obtain ⟨a,ha,ha',hb⟩ := last_sublevel (G := fun x => -‖γ x-z‖) hs hc
    (y := -δ) (by rw [hr.1 0 le_rfl,zero_sub,norm_neg];linarith) (neg_lt_neg hg)
  have ht : ‖γ a-z‖ = δ := neg_injective ha'
  let g (u : ℝ) := γ (s-u)-z
  let v (u : ℝ) := -deriv γ (s-u)
  have he (u) (hu : u ∈ Ico 0 (s-a)) : s-u ∈ Ioc a s :=
    ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have h₁ (u) (hu : u ∈ Ico 0 (s-a)) : HasDerivWithinAt g (v u) (Ici u) u := by
    have hh := hr.differentiableAt (by omega) (natDegree_rootPolynomial X)
      (regular hk h) (ha.1.trans_lt (he u hu).1)
    have hl := hh.hasDerivAt.scomp u ((hasDerivAt_id' u).const_sub s)
    simpa [g,v,Function.comp_def] using (hl.sub_const z).hasDerivWithinAt (s := Ici u)
  have h₂ (u) (hu : u ∈ Ico 0 (s-a)) : ‖v u‖ ≤ C * ‖g u‖ + C*ρ := by
    have hl := hv (s-u) (ha.1.trans_lt (he u hu).1) (le_of_lt (neg_lt_neg_iff.mp (hb _ (he u hu))))
    simpa [v,g,mul_add] using hl
  have h₃ : Continuous g := (hr.2.1.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hu := norm_le_gronwallBound_of_norm_deriv_right_le h₃.continuousOn h₁
    (le_refl _) h₂ (s-a) (right_mem_Icc.mpr (sub_nonneg.mpr ha.2.le))
  simp only [g,sub_zero,sub_sub_cancel,ht,gronwallBound_of_K_ne_0 hC.ne',
    mul_div_cancel_left₀ _ hC.ne'] at hu
  have hh := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self s ha.1) hC.le)
  exact (by linarith : δ ≤ (‖γ s-z‖+ρ)*exp (C*(s-a))).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))

end HeunSpectralTrees.WidthClosure
