module

public import HeunSpectralTrees.Periods.SlitPeriod
public import HeunSpectralTrees.Periods.OpenSide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A radial coordinate with centre off the supporting line -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set Complex
open scoped Topology

variable {k : ℕ} {t b x y : ℂ}

theorem slit_half_plane {s ξ : ℂ} (hs : 1 ≤ (s/b).re)
    (hu : (ξ/b).re = 1) (hne : ξ ≠ s) : 1-ξ/s ∈ slitPlane := by
  have hn : s ≠ 0 := fun e => by simp [e] at hs; linarith
  rw [mem_slitPlane_iff]
  by_contra H
  push Not at H
  have he : ξ/b = ξ/s * (s/b) := by rw [← mul_div_assoc,div_mul_cancel₀ _ hn]
  have hi : (ξ/s).im = 0 := by simpa using H.2
  have hr : 1 < (ξ/s).re := by
    have hr' : 1 ≤ (ξ/s).re := by simpa [sub_nonpos] using H.1
    exact lt_of_le_of_ne hr' (fun h => hne ((div_eq_one_iff_eq hn).mp
      (Complex.ext (h.symm.trans one_re.symm) (hi.trans one_im.symm))))
  rw [he,mul_re,hi,zero_mul,sub_zero] at hu
  exact (ne_of_gt (hr.trans_le (le_mul_of_one_le_right (zero_le_one.trans hr.le) hs))) hu

theorem slit_side (A : Operator k) (ht : (A.Q k).eval t ≠ 0) (hb : b ≠ 0)
    (h : ∀ z ∈ (A.Q k).rootSet ℂ, ((z-t)/b).re = 0)
    {z : ℂ} (hz : z = t ∨ 0 < ((z-t)/b).re) :
    slitChart ((A.translate (t-b)).Q k).roots (z-(t-b)) := by
  have hz' : ((z-(t-b))/b).re = ((z-t)/b).re + 1 := by
    rw [show z-(t-b) = (z-t)+b by ring,add_div,div_self hb,add_re,one_re]
  have hz₁ : 1 ≤ ((z-(t-b))/b).re := by
    rw [hz']
    rcases hz with rfl|h'
    · simp
    · linarith
  refine ⟨fun eq => by simp [eq] at hz₁; linarith,?_⟩
  intro ξ hξ
  rw [mem_roots (A.translate (t-b)).monic.ne_zero,Polynomial.IsRoot.def] at hξ
  change (taylor (t-b) (A.Q k)).eval ξ = 0 at hξ
  rw [taylor_eval] at hξ
  have ha : (ξ+(t-b)) ∈ (A.Q k).rootSet ℂ := by
    rwa [mem_rootSet_of_ne A.monic.ne_zero,coe_aeval_eq_eval]
  have hr : (ξ/b).re = 1 := by
    have h₀ := h _ ha
    rw [show ξ+(t-b)-t = ξ-b by ring,sub_div,div_self hb,sub_re,one_re] at h₀
    exact sub_eq_zero.mp h₀
  apply slit_half_plane hz₁ hr
  intro he
  rw [he,sub_add_cancel] at hξ
  rcases hz with rfl|h'
  · exact ht hξ
  rw [he,hz'] at hr
  linarith

theorem slit_half_convex (t b : ℂ) :
    Convex ℝ {z : ℂ | 0 < ((z-t)/b).re} := by
  have h : IsLinearMap ℝ (fun z : ℂ => (z/b).re) := by
    constructor
    · intro z w
      rw [add_div,add_re]
    intro a z
    rw [real_smul,mul_div_assoc,mul_re,ofReal_im,ofReal_re,zero_mul,sub_zero,smul_eq_mul]
  have he : {z : ℂ | 0 < ((z-t)/b).re} = {z : ℂ | (t/b).re < (z/b).re} := by
    ext z
    rw [mem_ofPred_eq,mem_ofPred_eq,sub_div,sub_re,sub_pos]
  rw [he]
  exact convex_halfSpace_gt h _

end HeunSpectralTrees.Periods
