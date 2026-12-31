module

public import HeunSpectralTrees.Geometry.InnerGeodesic
public import HeunSpectralTrees.Geometry.DerivativeScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The passage between two arclength scales -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {ι : Type*} {l : Filter ι} {σ : ι → ℝ}

/-- Times tending to zero which diverge in the rescaled metric. -/
def intermediate (l : Filter ι) (σ : ι → ℝ) : Filter (ι × ℝ) :=
  (l ×ˢ 𝓝[>] (0:ℝ)) ⊓ comap (fun p => p.2 / σ p.1) atTop

theorem intermediate_fst : Tendsto Prod.fst (intermediate l σ) l :=
  tendsto_inf_left tendsto_fst

theorem intermediate_snd : Tendsto Prod.snd (intermediate l σ) (𝓝[>] (0:ℝ)) :=
  tendsto_inf_left tendsto_snd

theorem intermediate_div : Tendsto (fun p => p.2/σ p.1) (intermediate l σ) atTop :=
  tendsto_inf_right tendsto_comap

theorem intermediate_window {F : ι × ℝ → Prop} (hσ : ∀ᶠ i in l, 0 < σ i)
    (h : ∀ᶠ p in intermediate l σ, F p) :
    ∃ M > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ Icc (σ i*M) L, F (i,s) := by
  obtain ⟨V,hV,W,hW,h₁⟩ := eventually_inf.mp h
  obtain ⟨A,hA,B,hB,h₂⟩ := mem_prod_iff.mp hV
  obtain ⟨L,hL,h₃⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hB
  obtain ⟨Y,hY,h₄⟩ := mem_comap.mp hW
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and hY)
  have hm := (hM _ le_rfl).1
  refine ⟨M,hm,L,hL,?_⟩
  filter_upwards [hA,hσ] with i hi hs s hu
  exact h₁ _ ⟨h₂ ⟨hi,h₃ ⟨(mul_pos hs hm).trans_le hu.1,hu.2⟩⟩,h₄
    ((hM _ ((le_div_iff₀ hs).mpr (by rw [mul_comm]; exact hu.1))).2)⟩

theorem intermediate_small (hσ : ∀ᶠ i in l, 0 < σ i) (M : ℝ) :
    ∀ᶠ p in intermediate l σ, σ p.1 * M < p.2 := by
  filter_upwards [intermediate_fst.eventually hσ,intermediate_div.eventually (eventually_gt_atTop M)]
    with p h₁ h₂
  rw [mul_comm]
  exact (lt_div_iff₀ h₁).mp h₂

theorem intermediate_slope {F D : ι → ℝ → ℂ} {a : ℂ}
    (hσ : ∀ᶠ i in l, 0 < σ i)
    (hd : ∀ᶠ p in intermediate l σ, HasDerivAt (F p.1) (D p.1 p.2) p.2)
    (ht : Tendsto (fun p => D p.1 p.2) (intermediate l σ) (𝓝 a))
    (hf : ∀ M > (0:ℝ), ∃ C : ℝ, ∀ᶠ i in l, ‖F i (σ i*M)‖ ≤ C * σ i) :
    Tendsto (fun p => F p.1 p.2 / (p.2:ℂ)) (intermediate l σ) (𝓝 a) := by
  let G := fun i (s : ℝ) => F i s - a*(s:ℂ)
  have h (i : ι) (s : ℝ) (hs : HasDerivAt (F i) (D i s) s) : HasDerivAt (G i) (D i s-a) s := by
    have he : HasDerivAt (fun r : ℝ => a*(r:ℂ)) a s := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul a
    exact hs.sub he
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨M,hM,L,hL,hR⟩ := intermediate_window hσ
    (hd.and (Metric.tendsto_nhds.mp ht (ε/2) (half_pos he)))
  obtain ⟨C,hC⟩ := hf M hM
  filter_upwards [intermediate_fst.eventually (hσ.and (hR.and hC)),
    intermediate_snd.eventually (Ioc_mem_nhdsGT hL),intermediate_small hσ M,
    intermediate_small hσ ((C+‖a‖*M)/(ε/2))]
      with ⟨i,s⟩ ⟨hi,h₁,h₂⟩ ⟨hs,hsL⟩ h₃ h₄
  have hu : σ i*M ≤ s := h₃.le
  have h₅ := norm_image_sub_le_of_norm_deriv_le_segment' (f := G i)
    (f' := fun u => D i u-a) (a := σ i*M) (b := s) (C := ε/2)
    (fun u huu => (h i u (h₁ u ⟨huu.1,huu.2.trans hsL⟩).1).hasDerivWithinAt)
    (fun u huu => by rw [← dist_eq_norm]; exact (h₁ u ⟨huu.1,huu.2.le.trans hsL⟩).2.le)
    s (right_mem_Icc.mpr hu)
  have h₆ : ‖G i (σ i*M)‖ < s*(ε/2) := by
    have h₇ : σ i*(C+‖a‖*M) < s*(ε/2) := by
      rw [← div_lt_iff₀ (half_pos he),mul_div_assoc]
      exact h₄
    apply (norm_sub_le _ _).trans_lt
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hi hM)]
    linarith
  change dist (F i s / (s:ℂ)) a < ε
  rw [dist_eq_norm,div_sub' (Complex.ofReal_ne_zero.mpr hs.ne'),mul_comm (s:ℂ),norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,div_lt_iff₀ hs]
  change ‖G i s‖ < ε*s
  linarith [norm_le_norm_sub_add (G i s) (G i (σ i*M)),mul_pos he (mul_pos hi hM)]

end HeunSpectralTrees.Geometry
