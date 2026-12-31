module

public import HeunSpectralTrees.Periods.Dirichlet
public import HeunSpectralTrees.Periods.BlendNull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # One-dimensional projections and affine levels of Dirichlet averages -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real

variable {k : ℕ}

theorem average_level_null (hk : 0 < k) (L : ℂ →L[ℝ] ℝ) (c : ℝ) (s : List ℂ)
    (h : ∃ z ∈ s, L z ≠ c) :
    ∀ᵐ z ∂dirichletAverage k s, L z ≠ c := by
  induction s with
  | nil => simp at h
  | cons ξ s ih =>
    rw [dirichletAverage]
    by_cases hn : s = []
    · subst s
      simp only [List.mem_singleton,exists_eq_left] at h
      simp [h]
    rw [ite_eq_right hn]
    have := (dirichlet_data hk s hn).1
    have hl := List.length_pos_iff.mpr hn
    refine blend_level_zero (by positivity) (by positivity) L c ?_
    obtain ⟨z,hz,he⟩ := h
    rcases List.mem_cons.mp hz with rfl|hz
    · exact .inl he
    · exact .inr (ih ⟨z,hz,he⟩)

theorem average_projection_absolute (hk : 0 < k) (L : ℂ →L[ℝ] ℝ) (s : List ℂ)
    (h : ∃ z ∈ s, ∃ w ∈ s, L z ≠ L w) :
    (dirichletAverage k s).map L ≪ volume := by
  cases s with
  | nil => simp at h
  | cons ξ s =>
    have hx : ∃ y ∈ s, L y ≠ L ξ := by
      by_contra! e
      have he (y : ℂ) (hy : y ∈ ξ::s) : L y = L ξ :=
        (List.mem_cons.mp hy).elim (fun h' => congrArg L h') (e y)
      obtain ⟨z,hz,w,hw,hne⟩ := h
      exact hne ((he _ hz).trans (he _ hw).symm)
    have hn : s ≠ [] := by intro h'; simp [h'] at hx
    have := (dirichlet_data hk s hn).1
    have hl := List.length_pos_iff.mpr hn
    apply Measure.AbsolutelyContinuous.mk
    intro S hs hS
    rw [dirichletAverage, ite_eq_right hn, Measure.map_apply L.continuous.measurable hs,
      measure_eq_zero_iff_ae_notMem]
    apply (blend_ae_rev (by positivity) (by positivity) (P := fun z => L z ∉ S)
      (L.continuous.measurable hs.compl)).mpr
    filter_upwards [average_level_null hk L (L ξ) s hx] with y hy
    simp_rw [blend_real_linear]
    exact beta_affine_null _ _ _ _ hy.symm hS

def transverse (v : ℂ) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ v⁻¹)

theorem transverse_zero {v : ℂ} (hv : v ≠ 0) : transverse v v = 0 := by
  change (v⁻¹*v).im = 0
  rw [inv_mul_cancel₀ hv,Complex.one_im]

theorem transverse_parallel {v z : ℂ} (hv : v ≠ 0) (hz : transverse v z = 0) :
    ∃ t : ℝ, z = t • v := by
  change (v⁻¹*z).im = 0 at hz
  have he : ((v⁻¹*z).re : ℂ) = v⁻¹*z := by
    rw [Complex.ext_iff]
    simp [hz]
  refine ⟨(v⁻¹*z).re,?_⟩
  rw [Complex.real_smul, he, mul_comm _ v, mul_inv_cancel_left₀ hv]

theorem affine_marks {ξ η : ℂ} {s : List ℂ} (hξη : ξ ≠ η)
    (hn : ¬ Collinear ℝ {z | z ∈ ξ::η::s}) :
    ∃ L : ℂ →L[ℝ] ℝ, L ξ = L η ∧ ∃ z ∈ s, L z ≠ L η := by
  let L := transverse (ξ-η)
  have he : L ξ = L η := by
    rw [← sub_eq_zero, ← map_sub]
    exact transverse_zero (sub_ne_zero.mpr hξη)
  refine ⟨L,he,?_⟩
  by_contra! h
  apply hn
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨η,ξ-η,?_⟩
  intro z hz
  have hz' : L z = L η := by
    simp only [mem_ofPred_eq, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact he
    · rfl
    · exact h z hz
  have h0 : L (z-η) = 0 := by rw [map_sub,hz',sub_self]
  obtain ⟨r,hr⟩ := transverse_parallel (sub_ne_zero.mpr hξη) h0
  exact ⟨r,sub_eq_iff_eq_add.mp hr⟩

end HeunSpectralTrees.Periods
