module

public import HeunSpectralTrees.Finite.HighSchwarzPrimitive
public import HeunSpectralTrees.Finite.HighSchwarzTrace
public import HeunSpectralTrees.Finite.HighSchwarzEnd

@[expose] public section

/-! # Uniform transverse difference from the real seam at infinity -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r x u v L : ℝ}

theorem U_along (hk : 1 < k) (hr : 0 < r) (x : ℝ) :
    ContinuousOn (fun y : ℝ => U k r (x+y*I)) (Icc 0 (π/k)) := by
  refine (U_continuous hk hr).comp (f := fun y : ℝ => (x:ℂ)+y*I)
    (by fun_prop) (fun y hy => ?_)
  simpa [enclosed]

theorem vertical_bound (hk : 1 < k) (hr : 0 < r) (hL : 0 < L)
    (h : ∀ y ∈ Icc 0 (π/k), ‖D k r (x+y*I)-r‖ ≤ L)
    (hu : u ∈ Ioo 0 (π/k)) (hv : v ∈ Ioo 0 (π/k)) :
    ‖U k r (x+v*I)-U k r (x+u*I)-I*((v-u)*r)‖ ≤ L*(π/k) := by
  have hd : ContinuousOn (fun y : ℝ => D k r (x+y*I)) (uIcc u v) := by
    refine ContinuousOn.comp (g := D k r) (f := fun y : ℝ => (x:ℂ)+y*I)
      (s := uIcc u v) (t := slit k) (fun z hz =>
        (D_regular (by omega : 0 < k) hz).continuousAt.continuousWithinAt) (by fun_prop) ?_
    intro y hy
    simpa [slit] using Low.between_interior hu hv hy
  have hi : (∫ _ in u..v, (r:ℂ)) = (v-u)*r := by simp [intervalIntegral.integral_const,
    Complex.real_smul]
  rw [U_vertical hk hr hu hv,← hi,← mul_sub,← intervalIntegral.integral_sub
    hd.intervalIntegrable intervalIntegrable_const,norm_mul,norm_I,one_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y (hy : y ∈ uIoc u v) => h y (Ioo_subset_Icc_self
      (Low.between_interior hu hv (uIoc_subset_uIcc hy))))).trans ?_
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hu.2,hv.1],
    by linarith [hv.2,hu.1]⟩) hL.le

theorem vertical_closed (hk : 1 < k) (hr : 0 < r) (hL : 0 < L)
    (h : ∀ y ∈ Icc 0 (π/k), ‖D k r (x+y*I)-r‖ ≤ L)
    (hu : u ∈ Icc 0 (π/k)) (hv : v ∈ Icc 0 (π/k)) :
    ‖U k r (x+v*I)-U k r (x+u*I)-I*((v-u)*r)‖ ≤ L*(π/k) := by
  have hp : 0 < π/k := by positivity
  have hc := U_along hk hr x
  rw [← closure_Ioo hp.ne] at hc hu hv
  let f := fun a b : ℝ => ‖U k r (x+b*I)-U k r (x+a*I)-I*((b-a)*r)‖
  change f u v ≤ _
  refine le_on_closure (f := fun b => f u b) (g := fun _ => L*(π/k))
    (fun b hb => ?_) ?_ continuousOn_const hv
  · refine le_on_closure (f := fun a => f a b) (g := fun _ => L*(π/k))
      (fun a ha => vertical_bound hk hr hL h ha hb) ?_ continuousOn_const hu
    exact ((continuousOn_const.sub hc).sub (by fun_prop)).norm
  exact ((hc.sub continuousOn_const).sub (by fun_prop)).norm

theorem U_top (hk : 1 < k) (hr : 0 < r) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ y ∈ Icc 0 (π/k),
      ‖U k r (x+y*I)-arclength k r x-I*(y*r)‖ ≤ ε := by
  have hp : 0 < π/k := by positivity
  filter_upwards [D_top (by omega : 0 < k) r (ε/(π/k)) (by positivity)] with x hx
  intro y hy
  simpa [U_real,div_mul_cancel₀ _ hp.ne'] using
    vertical_closed hk hr (L := ε/(π/k)) (x := x) (by positivity) hx (left_mem_Icc.mpr hp.le) hy

end
end HeunSpectralTrees.Finite.High.Strip
