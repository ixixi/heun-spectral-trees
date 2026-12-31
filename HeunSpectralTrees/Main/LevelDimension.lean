module

public import HeunSpectralTrees.Main.LabelDerivative
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Regular level sets in the plane have Hausdorff dimension at most one -/
@[expose] public noncomputable section
namespace HeunSpectralTrees

open Filter Topology Set Module

theorem plane_kernel_dimension (L : ℂ →L[ℝ] ℝ) (h : L ≠ 0) :
    dimH {z | L z = 0} ≤ 1 := by
  let K := LinearMap.ker L.toLinearMap
  have hn : K ≠ ⊤ := by
    intro hh
    apply h
    ext z
    exact show z ∈ K from hh.symm ▸ Submodule.mem_top
  have hd : finrank ℝ K ≤ 1 := by
    have h' := Submodule.finrank_lt hn
    rw [Complex.finrank_real_complex] at h'
    exact Nat.le_of_lt_succ h'
  have hsub : {z | L z = 0} ⊆ range K.subtypeL := fun z hz => ⟨⟨z,hz⟩,rfl⟩
  refine (dimH_mono hsub).trans (K.subtypeL.differentiable.dimH_range_le.trans ?_)
  exact_mod_cast hd

theorem regular_level_dimension (f : ℂ → ℝ) :
    dimH {z | AnalyticAt ℝ f z ∧ f z = 0 ∧ fderiv ℝ f z ≠ 0} ≤ 1 := by
  by_contra! h
  obtain ⟨x,⟨ha,_,hn⟩,hx⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  let L := fderiv ℝ f x
  obtain ⟨w,hw⟩ := not_forall.mp (show ¬∀ z, L z = 0 from fun he => hn
    (ContinuousLinearMap.ext fun z => he z))
  let v : ℂ := (L w)⁻¹ • w
  have hv : L v = 1 := by rw [show v = _ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ hw]
  let F := fun z : ℂ => z + (f z - L z) • v
  have hA : AnalyticAt ℝ F x :=
    analyticAt_id.add ((ha.sub (L.analyticAt x)).smul analyticAt_const)
  let e := ContinuousLinearEquiv.refl ℝ ℂ
  have hd : HasFDerivAt F e.toContinuousLinearMap x := by
    have hh := (hasFDerivAt_id (𝕜:=ℝ) x).add
      ((ha.differentiableAt.hasFDerivAt.sub L.hasFDerivAt).smul_const v)
    have h0 : (0 : ℂ →L[ℝ] ℝ).smulRight v = 0 := by ext z; simp
    simpa only [L,sub_self,h0,add_zero] using! hh
  have hs : HasStrictFDerivAt F e.toContinuousLinearMap x := hd.fderiv ▸ hA.hasStrictFDerivAt
  let R := hs.toOpenPartialHomeomorph F
  have hr : x ∈ R.source := hs.mem_toOpenPartialHomeomorph_source
  have hi : AnalyticAt ℝ R.symm (F x) := R.analyticAt_symm' (i:=e) hr hA hd.fderiv
  let T := {z | L z = 0 ∧ AnalyticAt ℝ R.symm z}
  have ht : DifferentiableOn ℝ R.symm T :=
    fun _ hy => hy.2.differentiableAt.differentiableWithinAt
  refine (hx (R.symm '' T) ?_).not_ge (ht.dimH_image_le.trans
    ((dimH_mono (show T ⊆ {z | L z = 0} from fun _ hz => hz.1)).trans
      (plane_kernel_dimension L hn)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (R.open_source.mem_nhds hr),
    mem_nhdsWithin_of_mem_nhds (hA.continuousAt.eventually hi.eventually_analyticAt)] with y hy hy' hy''
  refine ⟨F y,⟨?_,hy''⟩,R.left_inv hy'⟩
  rw [show F y = _ from rfl,map_add,map_smul,hv,smul_eq_mul,mul_one,hy.2.1]
  simp

end HeunSpectralTrees
