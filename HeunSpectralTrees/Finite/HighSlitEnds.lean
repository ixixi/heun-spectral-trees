module

public import HeunSpectralTrees.Finite.HighSchwarzOnto
public import HeunSpectralTrees.Finite.HighMirror

@[expose] public section

/-! # The filters of the two strip ends -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Filter Set Topology
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {r : ℝ} {l : Filter ℝ}

def endOf (V : Set ℂ) (l : Filter ℝ) := comap Complex.re l ⊓ 𝓟 V

theorem along_iff {V : Set ℂ} {p : ℂ → Prop} :
    (∀ᶠ z in endOf V l, p z) ↔ ∀ᶠ x in l, ∀ z : ℂ, z.re = x → z ∈ V → p z := by
  rw [endOf,eventually_inf_principal,eventually_comap]

theorem along_mem (V : Set ℂ) (l : Filter ℝ) : ∀ᶠ z in endOf V l, z ∈ V :=
  along_iff.mpr (Eventually.of_forall fun _ _ _ h => h)

theorem along_re (V : Set ℂ) (l : Filter ℝ) : Tendsto re (endOf V l) l :=
  tendsto_comap.mono_left inf_le_left

theorem U_zero (hk : 1 < k) (hr : 0 < r) :
    Tendsto (U k r) (endOf (slit k) atBot) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => along_iff.mpr ?_
  filter_upwards [U_bot hk hr _ (half_pos he)] with x hx z hz hs
  rw [dist_zero_right]
  have hh := hx _ (slit_subset _ hs)
  rw [← hz,re_add_im] at hh
  exact hh.trans_lt (half_lt_self he)

theorem U_outer (hk : 1 < k) (hr : 0 < r) :
    Tendsto (fun z => (U k r z).re) (endOf (slit k) atTop) atTop := by
  refine tendsto_atTop.mpr fun b => along_iff.mpr ?_
  filter_upwards [U_top hk hr 1 zero_lt_one,
    (arclength_top (by omega : 0 < k) hr).eventually (eventually_ge_atTop (b+1))]
    with x hx ht z hz hs
  have hh := (abs_re_le_norm _).trans (hx _ (slit_subset _ hs))
  rw [← hz,re_add_im,sub_re,sub_re,ofReal_re,I_mul_re,mul_im,ofReal_im,ofReal_im,
      mul_zero,zero_mul,add_zero,neg_zero,sub_zero,hz] at hh
  change b+1 ≤ arclength k r x at ht
  linarith [(abs_le.mp hh).1]

theorem D_outer (hk : 0 < k) (r : ℝ) :
    Tendsto (D k r) (endOf (slit k) atTop) (𝓝 (r:ℂ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => along_iff.mpr ?_
  filter_upwards [D_top hk r _ (half_pos he)] with x hx z hz hs
  rw [dist_eq_norm]
  have hh := hx _ (slit_subset _ hs)
  rw [← hz,re_add_im] at hh
  exact hh.trans_lt (half_lt_self he)

theorem U_ratio (hk : 1 < k) (hr : 0 < r) :
    Tendsto (fun z => U k r z / exp z) (endOf (slit k) atBot) (𝓝 (r:ℂ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => along_iff.mpr ?_
  filter_upwards [U_scale hk hr _ (half_pos he)] with x hx z hz _
  rw [dist_eq_norm,div_sub' (exp_ne_zero _), norm_div,norm_exp,div_lt_iff₀ (Real.exp_pos _)]
  have hh := hx z.im
  rw [← hz,re_add_im] at hh
  rw [mul_comm (exp z)]
  exact hh.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) (Real.exp_pos _))

theorem D_ratio (hk : 1 < k) (hr : 0 < r) :
    Tendsto (fun z => D k r z / U k r z) (endOf (slit k) atBot) (𝓝 1) := by
  have hd : Tendsto (fun z => D k r z / exp z) (endOf (slit k) atBot) (𝓝 (r:ℂ)) := by
    refine Metric.tendsto_nhds.mpr fun ε he => along_iff.mpr ?_
    filter_upwards [scaled_end (by omega : 0 < k) r _ (half_pos he)] with x hx z hz _
    rw [dist_eq_norm,D_scaled]
    exact (hx z hz).trans_lt (half_lt_self he)
  have h := hd.div (U_ratio hk hr) (ofReal_ne_zero.mpr hr.ne')
  rw [div_self (ofReal_ne_zero.mpr hr.ne')] at h
  exact h.congr' (Eventually.of_forall fun z => div_div_div_cancel_right₀ (exp_ne_zero z) _ _)

end
end HeunSpectralTrees.Finite.High.Strip
