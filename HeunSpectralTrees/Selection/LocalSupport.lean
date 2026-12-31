module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From local affine supports to global supports on a convex chart
-/

@[expose] public noncomputable section

open Filter Topology Complex

namespace HeunSpectralTrees.Selection

theorem support_segment {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ c : ℝ, ∀ᶠ s in 𝓝 t, f t + c*(s-t) ≤ f s)
    (h₀ : ∀ᶠ s in 𝓝 (0:ℝ), f 0 ≤ f s) : f 0 ≤ f 1 := by
  by_contra! hbad
  let ε := (f 0-f 1)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hbad)
  let g := fun t ↦ f t + ε*t^2
  have hgc : ContinuousOn g (Set.Icc 0 1) := hc.add (by fun_prop)
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) hgc
  have hgt : g 0 < g t := by
    have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), f 0 ≤ f s ∧ (0 < s ∧ s < 1) :=
      (h₀.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin.and
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)))
    obtain ⟨s,hf,hs,hs'⟩ := hs.exists
    refine lt_of_lt_of_le ?_ (hmax (show s ∈ Set.Icc (0:ℝ) 1 from ⟨hs.le,hs'.le⟩))
    unfold g
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    exact hf.trans_lt (lt_add_of_pos_right _ (mul_pos hε (sq_pos_of_pos hs)))
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 fun he ↦ hgt.ne (congrArg g he)
  have ht₁ : t < 1 := by
    refine lt_of_le_of_ne ht.2 fun he ↦ ?_
    rw [he] at hgt
    simp only [g,ε,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,one_pow,mul_one] at hgt
    linarith
  obtain ⟨c,hc'⟩ := h t ht
  have hsmall : ∀ᶠ s in 𝓝 t, f t + c*(s-t) ≤ f s ∧ g s ≤ g t :=
    hc'.and (by filter_upwards [Icc_mem_nhds ht₀ ht₁] with s hs; exact hmax hs)
  have hr : Tendsto (fun d ↦ t+d) (𝓝[>] (0:ℝ)) (𝓝 t) := by
    have hc : Continuous (fun d ↦ t+d) := by fun_prop
    simpa only [add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hl : Tendsto (fun d ↦ t-d) (𝓝[>] (0:ℝ)) (𝓝 t) := by
    have hc : Continuous (fun d ↦ t-d) := by fun_prop
    simpa only [sub_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨d,⟨hd,hd'⟩,⟨he,he'⟩,hd₀⟩ := ((hr.eventually hsmall).and
    ((hl.eventually hsmall).and eventually_mem_nhdsWithin)).exists
  change 0 < d at hd₀
  unfold g at hd' he'
  linarith [mul_pos hε (sq_pos_of_pos hd₀)]

variable {U : Set ℂ} {A : Set ℂ} {H : ℂ → ℝ}

theorem global_support (hU : Convex ℝ U) (hc : ContinuousOn H U)
    (h : ∀ z ∈ U, ∃ b : ℂ, ∀ᶠ w in 𝓝 z, H z + ((w-z)*b).re ≤ H w)
    {x y a : ℂ} (hx : x ∈ U) (hy : y ∈ U)
    (ha : ∀ᶠ w in 𝓝 x, H x + ((w-x)*a).re ≤ H w) :
    H x + ((y-x)*a).re ≤ H y := by
  let γ := fun t : ℝ ↦ x + t • (y-x)
  let f := fun t ↦ H (γ t) - ((γ t-x)*a).re
  have ht : Continuous γ := by unfold γ; fun_prop
  have hγ : Set.MapsTo γ (Set.Icc 0 1) U := by
    intro t ht
    apply hU.segment_subset hx hy
    rw [segment_eq_image']
    exact ⟨t,ht,rfl⟩
  have hcf : ContinuousOn f (Set.Icc 0 1) :=
    (hc.comp ht.continuousOn hγ).sub (by fun_prop)
  have hdiff (s t : ℝ) (b : ℂ) : ((γ s - γ t)*b).re = (s-t)*((y-x)*b).re := by
    unfold γ
    rw [add_sub_add_left_eq_sub,← sub_smul,smul_mul_assoc,smul_re,smul_eq_mul]
  have h₁ (t : ℝ) (hs : t ∈ Set.Icc (0:ℝ) 1) :
      ∃ c : ℝ, ∀ᶠ s in 𝓝 t, f t + c*(s-t) ≤ f s := by
    obtain ⟨b,hb⟩ := h _ (hγ hs)
    refine ⟨((y-x)*b).re - ((y-x)*a).re,?_⟩
    filter_upwards [(ht.tendsto t).eventually hb] with s hs'
    have he := hdiff s t a
    rw [show γ s - γ t = (γ s - x) - (γ t - x) by abel,sub_mul,sub_re] at he
    rw [hdiff] at hs'
    unfold f
    linarith
  have h₀ : ∀ᶠ s in 𝓝 (0:ℝ), f 0 ≤ f s := by
    have hγ₀ : γ 0 = x := by simp [γ]
    have hl : Tendsto γ (𝓝 0) (𝓝 x) := hγ₀ ▸ ht.tendsto 0
    filter_upwards [hl.eventually ha] with s hs
    simp only [f,hγ₀,sub_self,zero_mul,zero_re,sub_zero]
    linarith
  have hh := support_segment hcf h₁ h₀
  simp only [f,γ,zero_smul,one_smul,add_zero,add_sub_cancel,sub_self,zero_mul,zero_re,
    sub_zero] at hh
  exact le_sub_iff_add_le.mp hh

end HeunSpectralTrees.Selection
