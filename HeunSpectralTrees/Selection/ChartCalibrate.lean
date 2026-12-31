module

public import HeunSpectralTrees.Selection.ChartLift
public import HeunSpectralTrees.Selection.LocalSupport
import Mathlib.Tactic.Linarith

/-!
# Calibrated radii from pointwise lower supports
-/

@[expose] public noncomputable section

open Filter Topology Complex Metric Polynomial Set
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : ℂ} {R : ℝ} {H : ℂ → ℝ}

/-- No angular derivatives of an envelope are needed. A support near the origin
extends up to its own unit direction along a segment in the slit disk. -/
theorem slit_calibration (hk : 0 < k) (hp : ‖p‖ = 1)
    (hpa : ∀ a : ℂ, a ^ k = 1 → (conj a / p).im ≠ 0)
    (hc : ContinuousOn H (slitDisk p R)) (hc₀ : ContinuousAt H 0)
    (hl : ∀ x ∈ slitDisk p R, ∃ a : ℂ, a ^ k = 1 ∧
      ∀ᶠ y in 𝓝 x, H x + ((y-x)*a).re ≤ H y)
    {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ a : ℂ, a ^ k = 1 ∧ H 0 + r ≤ H ((r:ℂ)*conj a) := by
  classical
  have hp₀ := norm_pos_iff.mp (zero_lt_one.trans_eq hp.symm)
  have ht : Tendsto (fun s : ℝ ↦ H ((s:ℂ)*p)) (𝓝[>] 0) (𝓝 (H 0)) := by
    have h : Continuous (fun s : ℝ ↦ (s:ℂ)*p) := by fun_prop
    have h' := hc₀.tendsto.comp (show Tendsto (fun s : ℝ ↦ (s:ℂ)*p) (𝓝 0) (𝓝 0)
      by simpa using h.tendsto 0)
    exact h'.mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun s : ℝ ↦ H ((s:ℂ)*p) + r - s) (𝓝[>] 0) (𝓝 (H 0+r)) := by
    simpa only [sub_zero,id_eq] using (ht.add_const r).sub
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  by_contra! hbad
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ a ∈ nthRootsFinset k (1:ℂ),
      H ((r:ℂ)*conj a) < H ((s:ℂ)*p) + r - s := by
    refine (eventually_all_finite (nthRootsFinset k (1:ℂ)).finite_toSet).mpr fun a ha ↦ ?_
    exact hs.eventually (lt_mem_nhds (hbad a ((mem_nthRootsFinset hk _).mp ha)))
  obtain ⟨s,h₁,h₂⟩ := (hnear.and (Ioo_mem_nhdsGT (hr.trans hrR))).exists
  have hx := slitDisk_avoid hp₀ h₂.1 h₂.2 hp
  obtain ⟨a,ha,he⟩ := hl _ hx
  have ha₁ := norm_eq_one_of_pow_eq_one ha hk.ne'
  have hseg := slitDisk_segment hp ha₁ (hpa a ha) h₂.1 h₂.2 hr hrR
  have h := global_support (convex_segment _ _) (hc.mono hseg)
    (fun z hz ↦ (hl z (hseg hz)).imp fun _ hh ↦ hh.2)
    (left_mem_segment _ _ _) (right_mem_segment _ _ _) he
  have hax : (conj a * a).re = 1 := by
    rw [mul_comm,mul_conj,ofReal_re,normSq_eq_norm_sq,ha₁,one_pow]
  have hax' : (p*a).re ≤ 1 := (re_le_norm _).trans_eq (by rw [norm_mul,hp,ha₁,mul_one])
  rw [sub_mul,sub_re,mul_assoc,mul_assoc (s:ℂ),mul_re (r:ℂ),mul_re (s:ℂ),ofReal_re,ofReal_re,ofReal_im,ofReal_im,zero_mul,zero_mul,sub_zero,sub_zero,hax,mul_one] at h
  linarith [mul_le_mul_of_nonneg_left hax' h₂.1.le,h₁ a ((mem_nthRootsFinset hk _).mpr ha)]

end HeunSpectralTrees.Selection
