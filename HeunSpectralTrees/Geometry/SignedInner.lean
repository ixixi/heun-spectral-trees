module

public import HeunSpectralTrees.Geometry.InnerPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed lift of a minimizing inner ray -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology Real

variable {k m : ℕ} {γ : ℝ → ℂ}

theorem phase_ratio_limit {f : ℝ → ℂ} {L : Filter ℝ} {a : ℝ}
    (ha : 0 < a) (hl : ∀ᶠ s in L, 0 < s)
    (ht : Tendsto (fun s => f s / (s:ℂ)) L (𝓝 (a:ℂ))) :
    Tendsto (fun s => unitDirection (f s)) L (𝓝 1) := by
  have h := unitDirection_tendsto ht (Complex.ofReal_ne_zero.mpr ha.ne')
  have he : unitDirection (a:ℂ) = 1 := by
    rw [unitDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
      div_self (Complex.ofReal_ne_zero.mpr ha.ne')]
  rw [he] at h
  exact h.congr' (hl.mono fun s hs => unitDirection_div _ hs)

theorem inner_angle_limits (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) :
    ∃ a b : ℝ, Tendsto (fun s => (γ s-1).arg) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun s => (γ s).arg) atTop (𝓝 b) ∧
      phase (coneExponent k*a) = phase (collisionExponent k m*b) := by
  obtain ⟨u,hu,he⟩ := inner_phase hk hm hm' hγ
  have hQ : (X:Polynomial ℂ)^m ≠ 0 := pow_ne_zero _ X_ne_zero
  have h₀ := phase_ratio_limit (coneExponent_pos k) self_mem_nhdsWithin
    (hγ.ratio_limit hk hQ (inner_multiplicity hm) (by simp))
  have h₁ := phase_ratio_limit (collisionExponent_pos hk hm) (eventually_gt_atTop 0)
    (inner_ratio_limit hk hm hm' hγ)
  have hA : Tendsto (fun s => phase (innerAngle k m γ s)) (𝓝[>] 0) (𝓝 u) := by
    have h := h₀.const_mul u
    rw [mul_one] at h
    exact h.congr' (Eventually.mono self_mem_nhdsWithin fun s hs => (he s hs).symm)
  have hB : Tendsto (fun s => phase (innerAngle k m γ s)) atTop (𝓝 u) := by
    have h := h₁.const_mul u
    rw [mul_one] at h
    exact h.congr' ((eventually_gt_atTop 0).mono fun s hs => (he s hs).symm)
  have hc := innerAngle_continuous hk hm hm' hγ
  obtain ⟨A,hA',heA⟩ := phase_limit_atZero hc hu hA
  obtain ⟨B,hB',heB⟩ := phase_limit_atTop hc hu hB
  have h₂ : Tendsto (fun s => (γ s).arg) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,Complex.arg_one] using
      (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hγ.tendsto_start
  have h₃ := inner_argument_difference hk hm hm' hγ
  have h₄ := (hA'.add (h₂.const_mul ((m:ℝ)/k))).div_const (coneExponent k)
  have h₅ := (hB'.sub (h₃.const_mul (coneExponent k))).div_const (collisionExponent k m)
  rw [mul_zero,add_zero] at h₄
  rw [mul_zero,sub_zero] at h₅
  have hα := (coneExponent_pos k).ne'
  have hβ := (collisionExponent_pos hk hm).ne'
  refine ⟨A / coneExponent k,B / collisionExponent k m,?_,?_,?_⟩
  · apply h₄.congr'
    exact Eventually.of_forall fun s => by
      change (innerAngle k m γ s + ((m:ℝ)/k)*(γ s).arg) / coneExponent k = (γ s-1).arg
      rw [innerAngle,sub_add_cancel,mul_div_cancel_left₀ _ hα]
  · apply h₅.congr'
    exact Eventually.of_forall fun s => by
      rw [div_eq_iff hβ,innerAngle,show collisionExponent k m =
        coneExponent k - (m:ℝ)/k by unfold collisionExponent coneExponent; ring]
      ring
  · rw [mul_div_cancel₀ _ hα,mul_div_cancel₀ _ hβ,heA,heB]

theorem signed_inner_angle (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) :
    ∃ δ ∈ Icc (-π) π, Tendsto (fun s => (γ s).arg) atTop (𝓝 δ) ∧
      Tendsto (fun s => (γ s-1).arg) (𝓝[>] 0)
        (𝓝 (collisionExponent k m * δ / coneExponent k)) := by
  obtain ⟨a,b,ha,hb,he⟩ := inner_angle_limits hk hm hm' hγ
  have haa : a ∈ Icc (-π) π := isClosed_Icc.mem_of_tendsto ha
    (Eventually.of_forall fun s => ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩)
  have hbb : b ∈ Icc (-π) π := isClosed_Icc.mem_of_tendsto hb
    (Eventually.of_forall fun s => ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩)
  have hα := coneExponent_pos k
  have hβ := collisionExponent_pos hk hm
  have hle : collisionExponent k m ≤ coneExponent k := by
    unfold collisionExponent coneExponent
    exact sub_le_self _ (by positivity)
  have hsmall : coneExponent k * π < 2 * π := by
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
    unfold coneExponent
    linarith [one_div_lt_one_div_of_lt zero_lt_one hk']
  have heq : coneExponent k * a = collisionExponent k m * b := by
    rcases (inner_arguments hk hm hm' hγ).2.2 with h|h
    · have h₁ : 0 ≤ a := ge_of_tendsto ha
        (Eventually.mono self_mem_nhdsWithin fun _ hs => (h _ hs).1)
      have h₂ : 0 ≤ b := ge_of_tendsto hb ((eventually_gt_atTop 0).mono fun _ hs => (h _ hs).2)
      exact Circle.exp_injOn_Ico (show 2*π-0 ≤ 2*π by simp)
        ⟨mul_nonneg hα.le h₁,(mul_le_mul_of_nonneg_left haa.2 hα.le).trans_lt hsmall⟩
        ⟨mul_nonneg hβ.le h₂,(mul_le_mul hle hbb.2 h₂ hα.le).trans_lt hsmall⟩
        (Subtype.ext he)
    · have h₁ : a ≤ 0 := le_of_tendsto ha
        (Eventually.mono self_mem_nhdsWithin fun _ hs => (h _ hs).1)
      have h₂ : b ≤ 0 := le_of_tendsto hb ((eventually_gt_atTop 0).mono fun _ hs => (h _ hs).2)
      have hu := mul_le_mul_of_nonneg_left haa.1 hα.le
      have hv := mul_le_mul_of_nonneg_left hbb.1 hβ.le
      have hw := mul_le_mul_of_nonneg_right hle Real.pi_pos.le
      exact Circle.exp_injOn_Ioc (show 0-(-(2*π)) ≤ 2*π by simp)
        ⟨by linarith,mul_nonpos_of_nonneg_of_nonpos hα.le h₁⟩
        ⟨by linarith,mul_nonpos_of_nonneg_of_nonpos hβ.le h₂⟩ (Subtype.ext he)
  refine ⟨b,hbb,hb,?_⟩
  rw [← heq,mul_div_cancel_left₀ _ hα.ne']
  exact ha

end HeunSpectralTrees.Geometry
