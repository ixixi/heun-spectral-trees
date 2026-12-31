module

public import HeunSpectralTrees.Selection.SlopeCone
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-!
# Elementary geometry of the regions of active unit slopes
-/

@[expose] public noncomputable section

open Complex Filter Topology Metric
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

variable {A U : Set ℂ} {x a w v : ℂ}

theorem convex_slopeCone (A : Set ℂ) (a : ℂ) : Convex ℝ (slopeCone A a) := by
  intro u hu v hv s t hs ht _ w hw
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,add_re,smul_re,smul_re,smul_eq_mul,smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (hu w hw))
    (mul_nonpos_of_nonneg_of_nonpos ht (hv w hw))

theorem strict_slope_interior (hA : A.Finite)
    (hv : ∀ w ∈ A, w ≠ a → (v*(w-a)).re < 0) : v ∈ interior (slopeCone A a) := by
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ u in 𝓝 v, ∀ w ∈ A, (u*(w-a)).re ≤ 0
  refine (eventually_all_finite hA).mpr fun w hw ↦ ?_
  by_cases he : w = a
  · simp [he]
  have hc : Continuous (fun u : ℂ ↦ (u*(w-a)).re) := by fun_prop
  exact ((hc.tendsto v).eventually (gt_mem_nhds (hv w hw he))).mono fun _ h ↦ h.le

theorem axial_strict (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (hne : w ≠ a) :
    (conj a * (w-a)).re < 0 := by
  have h := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have h₁ : normSq a = 1 := by rw [normSq_eq_norm_sq,ha,one_pow]
  have h₂ : normSq w = 1 := by rw [normSq_eq_norm_sq,hw,one_pow]
  rw [normSq_sub,h₁,h₂] at h
  rw [mul_sub,mul_comm (conj a) w,mul_comm (conj a) a,mul_conj,sub_re,ofReal_re,h₁]
  linarith

theorem slope_shift_interior (hA : A.Finite) (hu : ∀ w ∈ A, ‖w‖ = 1)
    (ha : a ∈ A) (hv : v ∈ slopeCone A a) {r : ℝ} (hr : 0 < r) :
    v + r • conj a ∈ interior (slopeCone A a) := by
  refine strict_slope_interior hA fun w hw he ↦ ?_
  rw [add_mul,smul_mul_assoc,add_re,smul_re,smul_eq_mul]
  exact add_neg_of_nonpos_of_neg (hv w hw)
    (mul_neg_of_pos_of_neg hr (axial_strict (hu a ha) (hu w hw) he))

theorem convex_slope_region (hc : Convex ℝ U) (x : ℂ) (A : Set ℂ) (a : ℂ) :
    Convex ℝ {y ∈ U | y-x ∈ interior (slopeCone A a)} := by
  intro y hy z hz s t hs ht hst
  refine ⟨hc hy.1 hz.1 hs ht hst,?_⟩
  have h := (convex_slopeCone A a).interior hy.2 hz.2 hs ht hst
  rwa [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hst,one_smul] at h

theorem slope_region_closure (hA : A.Finite) (hu : ∀ w ∈ A, ‖w‖ = 1)
    (ha : a ∈ A) (ho : IsOpen U) {y : ℂ} (hy : y ∈ U) (hv : y-x ∈ slopeCone A a) :
    y ∈ closure {z ∈ U | z-x ∈ interior (slopeCone A a)} := by
  let γ := fun r : ℝ ↦ y + r • conj a
  have ht : Tendsto γ (𝓝[>] 0) (𝓝 y) := by
    have hc : Continuous γ := by unfold γ; fun_prop
    simpa only [γ,zero_smul,add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply mem_closure_of_tendsto ht
  filter_upwards [ht.eventually (ho.mem_nhds hy), self_mem_nhdsWithin] with r hr hr'
  refine ⟨hr,?_⟩
  unfold γ
  rw [add_sub_right_comm]
  exact slope_shift_interior hA hu ha hv hr'

end HeunSpectralTrees.Selection
