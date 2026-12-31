module

public import HeunSpectralTrees.Periods.CylinderAngular
import Mathlib.Tactic.Ring

/-! # A circular arc of the terminal coordinate stays on a single high level -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry MeasureTheory Metric Complex
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {P G : ℂ → ℂ} {r ρ : ℝ}

theorem cylinder_patch (hd : Q.natDegree = k+1) (hQ : Q.Monic) (t : ℂ) :
    ∃ P G r ρ, 0 < r ∧ 0 < ρ ∧ EndPatch k Q t P G r ρ := by
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have he := rootPolynomial_of_monic hQ hξ
  subst Q
  obtain ⟨P,G,r,ρ,hr,hρ,_,_,hp⟩ := end_patch (k := k) (ξ,t)
  exact ⟨_,_,r,ρ,hr,hρ,hp.self_of_nhds⟩

theorem cylinder_level (h : EndPatch k Q t P G r ρ) (hρ : 0 < ρ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) :
    ∀ᶠ w in 𝓝 (0:ℂ), w ≠ 0 → ∀ x : ℝ,
      endRadius Q t ≤ ‖crossEnd G w x‖ ∧
      endHeight k Q t (crossEnd G w x) = endHeight k Q t (crossEnd G w 0) := by
  obtain ⟨R,hR⟩ := end_coordinate hk hd hQ t
  have hG := (h.2.2.2 0 (mem_ball_self hρ)).1.continuousAt.tendsto
  rw [h.2.1] at hG
  have hM : ∀ᶠ v in 𝓝 (0:ℂ), v ∈ ball (0:ℂ) ρ ∧
      (v ≠ 0 → max R (endRadius Q t) < ‖(G v)⁻¹‖) := by
    have h₀ := one_le_endRadius Q t
    have hpos : 0 < max R (endRadius Q t) :=
      zero_lt_one.trans_le (h₀.trans (le_max_right _ _))
    filter_upwards [ball_mem_nhds 0 hρ,
      hG.eventually (ball_mem_nhds 0 (inv_pos.mpr hpos))] with v hv hv'
    rw [dist_zero_right] at hv'
    exact ⟨hv,fun hn ↦ by
      rw [norm_inv]
      exact (lt_inv_comm₀ hpos (norm_pos_iff.mpr (h.inverse_ne_zero hv hn))).mpr hv'⟩
  obtain ⟨d,hd',hu⟩ := eventually_nhds_iff_ball.mp hM
  filter_upwards [ball_mem_nhds 0 (lt_min hρ hd')] with w hw hn
  have hw₀ : w ∈ ball (0:ℂ) ρ := mem_ball.mpr (lt_min_iff.mp (mem_ball.mp hw)).1
  let f := crossEnd G w
  have hf (x : ℝ) : max R (endRadius Q t) < ‖f x‖ := by
    have hh : w * phase (-x) ∈ ball (0:ℂ) d := by
      rw [mem_ball,dist_zero_right,norm_mul,phase_one,mul_one]
      rw [mem_ball,dist_zero_right] at hw
      exact (lt_min_iff.mp hw).2
    exact (hu _ hh).2 (mul_ne_zero hn (phase_ne _))
  have hc (x : ℝ) : HasDerivAt (fun x ↦ endHeight k Q t (f x)) 0 x := by
    obtain ⟨F,hF⟩ := hR _ ((le_max_left _ _).trans_lt (hf x))
    obtain ⟨_,_,h₁,h₂⟩ := angular_arc h hQ hw₀ hn x
    have hdF : HasDerivAt (fun y ↦ F (f y)) I x := h₂ ▸
      (hF.self_of_nhds.1.comp x h₁.hasDerivAt)
    have hdR : HasDerivAt (fun y ↦ (F (f y)).re) 0 x :=
      reCLM.hasFDerivAt.comp_hasDerivAt x hdF
    apply (hdR.add_const (endHeight k Q t (f x) - (F (f x)).re)).congr_of_eventuallyEq
    filter_upwards [h₁.continuousAt.eventually hF] with y hy
    have he : endHeight k Q t (f y) - endHeight k Q t (f x) = (F (f y) - F (f x)).re :=
      hy.2.2
    rw [sub_re] at he
    linarith
  exact fun x ↦ ⟨(le_max_right _ _).trans (hf x).le,
    is_const_of_deriv_eq_zero (fun z ↦ (hc z).differentiableAt) (fun z ↦ (hc z).deriv) x 0⟩

end HeunSpectralTrees.Periods
