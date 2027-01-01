module

public import HeunSpectralTrees.LowRadial.Parameter
public import HeunSpectralTrees.LowRadial.Bending
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! # Continuous differentiability under an arm integral -/

namespace HeunSpectralTrees.LowRadial
open MeasureTheory Set Filter Topology ContinuousLinearMap
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {K : Set E} {G : E × ℂ → ℂ} {a : Arm}

def Arm.response (a : Arm) (G : E × ℂ → ℂ) (x : E) :=
  a.eval fun z => G (x,z)

def armDerivative (G : E × ℂ → ℂ) (x : E) (z : ℂ) : E →L[ℂ] ℂ :=
  (fderiv ℂ G (x,z)).comp (inl ℂ E ℂ)

theorem armDerivative_spec {x : E} {z : ℂ} (h : AnalyticAt ℂ G (x,z)) :
    HasFDerivAt (fun u => G (u,z)) (armDerivative G x z) x :=
  h.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x z)

theorem Arm.variation (hK : IsCompact K) (h0 : K ∈ 𝓝 (0:E))
    (ha : ∀ x ∈ K, ∀ s ∈ Icc (0:ℝ) 1, AnalyticAt ℂ G (x,a.curve s)) :
    ContDiffAt ℂ 1 (a.response G) 0 ∧
    ∀ v : E, fderiv ℂ (a.response G) 0 v = a.eval (fun z => armDerivative G 0 z v) := by
  let I := Icc (0:ℝ) 1
  let J := Ioo (0:ℝ) 1
  let H (x : E) (s : ℝ) := a.weight s • armDerivative G x (a.curve s)
  have ht : ContinuousOn (fun p : E × ℝ => (p.1,a.curve p.2)) (K ×ˢ I) :=
    continuousOn_fst.prodMk (a.continuous.comp continuousOn_snd fun _ h => h.2)
  have hc : ContinuousOn (fun p : E × ℝ => armDerivative G p.1 (a.curve p.2)) (K ×ˢ I) := by
    rintro ⟨x,s⟩ ⟨hx,hs⟩
    have ha' : ContDiffAt ℂ 1 G (x,a.curve s) := (ha x hx s hs).contDiffAt
    have h := (ha'.continuousAt_fderiv one_ne_zero).comp_continuousWithinAt (f := fun p : E × ℝ => (p.1,a.curve p.2))
      (ht (x,s) ⟨hx,hs⟩)
    exact h.clm_comp continuousWithinAt_const
  have hg : ContinuousOn (fun p : E × ℝ => G (p.1,a.curve p.2)) (K ×ˢ I) := by
    rintro ⟨x,s⟩ ⟨hx,hs⟩
    exact (ha x hx s hs).continuousAt.comp_continuousWithinAt (f := fun p : E × ℝ => (p.1,a.curve p.2)) (ht (x,s) ⟨hx,hs⟩)
  obtain ⟨C,hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hi (x) (hx : x ∈ K) : MapsTo (fun s => (x,s)) I (K ×ˢ I) := fun _ hs => ⟨hx,hs⟩
  have hme (x) (hx : x ∈ K) :
      IntegrableOn (fun s => a.weight s * G (x,a.curve s)) J :=
    a.integrable.mul_continuousOn_of_subset (hg.comp (by fun_prop) (hi x hx))
      measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have he := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
  have hm (x) (hx : x ∈ K) : IntegrableOn (H x) J := by
    refine a.integrable.smul_bdd C ((hc.comp (by fun_prop) (hi x hx)).mono
      Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [he] with s hs using hC (x,s) ⟨hx,Ioo_subset_Icc_self hs⟩
  have hb : ∀ᵐ s ∂volume.restrict J, ∀ x ∈ K, ‖H x s‖ ≤ ‖a.weight s‖ * C := by
    filter_upwards [he] with s hs
    intro x hx
    dsimp only [H]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC (x,s) ⟨hx,Ioo_subset_Icc_self hs⟩) (norm_nonneg _)
  have hd (x) (hx : x ∈ interior K) :
      HasFDerivAt (a.response G) (∫ s in J, H x s) x := by
    have hn : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
      (F := fun y s => a.weight s * G (y,a.curve s)) (F' := H)
      hn (eventually_of_mem hn fun y hy => (hme y hy).aestronglyMeasurable)
      (hme x (interior_subset hx)) (hm x (interior_subset hx)).aestronglyMeasurable
      hb (a.integrable.norm.mul_const C) ?_
    filter_upwards [he] with s hs
    intro y hy
    exact (armDerivative_spec (ha y hy s (Ioo_subset_Icc_self hs))).const_smul (a.weight s)
  constructor
  · refine contDiffAt_one_iff.mpr ⟨_,interior K,interior_mem_nhds.mpr h0,?_,hd⟩
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hn : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
    refine tendsto_integral_filter_of_dominated_convergence (F := H)
      (fun s => ‖a.weight s‖ * C)
      (eventually_of_mem hn fun y hy => (hm y hy).aestronglyMeasurable)
      (eventually_of_mem hn fun y hy => hb.mono fun s hs => hs y hy)
      (a.integrable.norm.mul_const C) ?_
    filter_upwards [he] with s hs
    have hs' := Ioo_subset_Icc_self hs
    have ha' : ContDiffAt ℂ 1 G (x,a.curve s) := (ha x (interior_subset hx) s hs').contDiffAt
    have h := (ha'.continuousAt_fderiv one_ne_zero).comp_of_eq
      (f := fun y => (y,a.curve s)) (by fun_prop) rfl
    have ha0 : ContinuousAt (fun y => armDerivative G y (a.curve s)) x :=
      h.clm_comp continuousAt_const
    exact tendsto_const_nhds.smul ha0.tendsto
  · intro v
    rw [(hd 0 (mem_interior_iff_mem_nhds.mpr h0)).fderiv,
      ContinuousLinearMap.integral_apply (hm 0 (mem_of_mem_nhds h0))]
    rfl

end
end HeunSpectralTrees.LowRadial
