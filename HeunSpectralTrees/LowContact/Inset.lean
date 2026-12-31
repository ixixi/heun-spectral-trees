module
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Moving a closed segment into the interior of a convex set -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set Metric

def side (p q : ℂ) (t : ℝ) := p + t*(q-p)
def inside (w : ℂ) (r : ℝ) (z : ℂ) := (↑(1-r):ℂ)*z + r*w

variable {s : Set ℂ} {w z p q P : ℂ} {r t : ℝ}

theorem side_mem (hs : Convex ℝ s) (hp : p ∈ s) (hq : q ∈ s)
    (ht : t ∈ Icc (0:ℝ) 1) : side p q t ∈ s := by
  have h := hs hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  rw [Complex.real_smul,Complex.real_smul] at h
  rw [show side p q t = (↑(1-t):ℂ)*p + t*q by unfold side;push_cast;ring]
  exact h

theorem inside_mem (hs : Convex ℝ s) (hw : w ∈ interior s) (hz : z ∈ s)
    (hr : 0 < r) (hr' : r ≤ 1) : inside w r z ∈ interior s := by
  have h := hs.combo_closure_interior_mem_interior (subset_closure hz) hw
    (sub_nonneg.mpr hr') hr (sub_add_cancel _ _)
  rw [Complex.real_smul,Complex.real_smul] at h
  exact h

theorem distance_lower (hs : Convex ℝ s) (hw : w ∈ interior s) (hP : P ∉ interior s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ s, ∀ r ∈ Ioc (0:ℝ) 1,
      r*ε ≤ ‖inside w r z - P‖ := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hw)
  refine ⟨ε,hε,fun z hz r hr => le_of_not_gt fun he => ?_⟩
  let u := w-(inside w r z-P)/(r:ℂ)
  have hu : u ∈ ball w ε := by
    rw [Metric.mem_ball,dist_eq_norm,show u-w= -((inside w r z-P)/(r:ℂ)) by unfold u;ring,
      norm_neg,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.1.le,div_lt_iff₀ hr.1]
    rwa [mul_comm]
  have hv := inside_mem hs (h hu) hz hr.1 hr.2
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  apply hP
  rwa [show inside u r z=P by unfold u inside;field_simp;ring] at hv

theorem distance_ratio (hs : Convex ℝ s) (hw : w ∈ interior s) (hP : P ∉ interior s) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ s, ∀ r ∈ Ioc (0:ℝ) (1/2),
      ‖z-P‖ ≤ K*‖inside w r z-P‖ := by
  obtain ⟨ε,hε,h⟩ := distance_lower hs hw hP
  refine ⟨2*(1+‖w-P‖/ε),by positivity,?_⟩
  intro z hz r hr
  have he := h z hz r ⟨hr.1,by linarith [hr.2]⟩
  have ht := norm_sub_le (inside w r z-P) ((r:ℂ)*(w-P))
  rw [show inside w r z-P-(r:ℂ)*(w-P)=(↑(1-r):ℂ)*(z-P) by unfold inside;push_cast;ring,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hr.1.le,
    Real.norm_of_nonneg (by linarith [hr.2] : 0 ≤ 1-r)] at ht
  have hm := mul_le_mul_of_nonneg_right ((le_div_iff₀ hε).mpr he) (norm_nonneg (w-P))
  have hn := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-r by linarith [hr.2]) (norm_nonneg (z-P))
  rw [div_mul_eq_mul_div] at hm
  rw [show 2*(1+‖w-P‖/ε)*‖inside w r z-P‖ =
    2*(‖inside w r z-P‖ + ‖inside w r z-P‖*‖w-P‖/ε) by ring]
  linarith

theorem side_inset (w p q : ℂ) (r t : ℝ) :
    side (inside w r p) (inside w r q) t = inside w r (side p q t) := by
  unfold inside side
  ring

end HeunSpectralTrees.LowContact
