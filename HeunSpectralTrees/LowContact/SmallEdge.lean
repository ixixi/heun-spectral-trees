module
public import HeunSpectralTrees.LowContact.ContourEnd
import Mathlib.Tactic.Linarith

/-! # The indentation at the sector vertex -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology


variable {f : ℂ → ℂ} {T : ℂ}

theorem slant_nonzero (h : T.im ≠ 0) {t : ℝ} (ht : t ∈ time) :
    side 1 T t ≠ 0 := by
  have he : side 1 T t=grid T (1-t) t := by unfold grid side;push_cast;ring
  rw [he]
  exact (faces_grid h (sub_nonneg.mpr ht.2) ht (by linarith)).2

theorem shrunken (h : T.im ≠ 0) :
    Tendsto (fun p : ℝ × ℝ => (p.1:ℂ)*side 1 T p.2)
      (𝓝[>] 0 ×ˢ 𝓟 time) (𝓝[faces T] 0) := by
  let L := 𝓝[>] (0:ℝ) ×ˢ 𝓟 time
  have hc : ContinuousOn (side 1 T) time := by unfold side;fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hb : IsBoundedUnder (· ≤ ·) L (norm ∘ (fun t : ℝ × ℝ => side 1 T t.2)) :=
    ⟨C,eventually_prod_principal_iff.mpr (Eventually.of_forall fun _ t ht => hC t ht)⟩
  have hz : Tendsto (fun t : ℝ × ℝ => (t.1:ℂ)) L (𝓝 0) := by
    have he := (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rw [Complex.ofReal_zero] at he
    exact he.comp tendsto_fst
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(hb.smul_tendsto_zero hz).congr' (Eventually.of_forall fun _ => mul_comm _ _),?_⟩
  rw [eventually_prod_principal_iff]
  filter_upwards [(nhdsGT_basis_Ioc _).mem_of_mem zero_lt_one] with r hr t ht
  have e : (r:ℂ)*side 1 T t=grid T (r*(1-t)) (r*t) := by unfold grid side;push_cast;ring
  rw [e]
  exact faces_grid h (mul_nonneg hr.1.le (sub_nonneg.mpr ht.2))
    ⟨mul_nonneg hr.1.le ht.1,(mul_le_of_le_one_left ht.1 hr.2).trans ht.2⟩ (by linarith [hr.1])

theorem vertex_zero (h : T.im ≠ 0)
    (hf : Tendsto (fun z => z*f z) (𝓝[faces T] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => edge f r (r*T)) (𝓝[>] 0) (𝓝 0) := by
  let g := fun t => (T-1)/side 1 T t
  have hc : ContinuousOn g time := continuousOn_const.div
    (by unfold side;fun_prop) (fun _ ht => slant_nonzero h ht)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ) ×ˢ 𝓟 time)
      (norm ∘ (fun u : ℝ × ℝ => g u.2)) :=
    ⟨C,eventually_prod_principal_iff.mpr (Eventually.of_forall fun _ t ht => hC t ht)⟩
  apply vanishing_edge (p := fun t : ℝ => t) (q := fun t => t*T)
  refine (hb.smul_tendsto_zero (hf.comp (shrunken h))).congr' ?_
  apply eventually_prod_principal_iff.mpr
  filter_upwards with r t ht
  change (T-1)/side 1 T t*((r:ℂ)*side 1 T t *f ((r:ℂ)*side 1 T t)) =
    ((r:ℂ)*T-r)*f (side r (r*T) t)
  rw [show side r (r*T) t=(r:ℂ)*side 1 T t by unfold side;ring]
  have hn := slant_nonzero h ht
  field_simp

end HeunSpectralTrees.LowContact.Hull
