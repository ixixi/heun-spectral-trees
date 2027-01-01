module

public import HeunSpectralTrees.Finite.HighSchwarzPrimitive
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! # Openness and the connected target of the strip map -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ}

theorem H_convex (k : ℕ) (r : ℝ) : Convex ℝ (H k r) := by
  let L : ℂ →ₗ[ℝ] ℝ := Real.cos (π/k) • imCLM.toLinearMap - Real.sin (π/k) • reCLM.toLinearMap
  have he : H k r = {w : ℂ | 0 < w.im} ∩
      ({w : ℂ | w.im < r*π/k} ∩ {w : ℂ | L w < 0}) := by
    ext w
    simp only [H,mem_ofPred_eq,mem_inter_iff,L,LinearMap.sub_apply,LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe,imCLM_apply,reCLM_apply,smul_eq_mul,sub_neg]
    rw [mul_comm (Real.sin _),mul_comm (Real.cos _)]
  rw [he]
  exact (convex_halfSpace_gt imCLM.toLinearMap.isLinear 0).inter
    ((convex_halfSpace_lt imCLM.toLinearMap.isLinear _).inter (convex_halfSpace_lt L.isLinear _))

theorem U_analytic (hk : 1 < k) (hr : 0 < r) : AnalyticOnNhd ℂ (U k r) (slit k) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz => (U_deriv hk hr hz).differentiableAt.differentiableWithinAt) (open_slit _)

theorem U_strict (hk : 1 < k) (hr : 0 < r) {z : ℂ} (hz : z ∈ slit k) :
    HasStrictDerivAt (U k r) (D k r z) z := by
  rw [← (U_deriv hk hr hz).deriv]
  exact (U_analytic hk hr z hz).hasStrictDerivAt

theorem U_open (hk : 1 < k) (hr : 0 < r) : IsOpen (U k r '' slit k) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  rw [← (U_strict hk hr hz).map_nhds_eq (D_ne _ hr _)]
  exact image_mem_map ((open_slit k).mem_nhds hz)

end
end HeunSpectralTrees.Finite.High.Strip
