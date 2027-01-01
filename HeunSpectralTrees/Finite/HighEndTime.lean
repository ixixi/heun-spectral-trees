module

public import HeunSpectralTrees.Finite.HighCylinder

@[expose] public section

/-! # Asymptotic expansion of time at the cylindrical end -/

namespace HeunSpectralTrees.Finite.High.Sectors

open Real Filter Topology Set

noncomputable section

variable {k : ℕ} (x : Sectors k)

def lag (t : ℝ) := t-x.s t/x.cylinder
def lagBound (t : ℝ) := x.radiusSum/x.axial 0*x.fade t
def outerShift := ⨆ t, x.lag t

theorem lag_deriv (t : ℝ) :
    HasDerivAt x.lag ((x.cylinder-x.axial t)/x.cylinder) t := by
  have h : HasDerivAt x.s (x.axial t) t := x.ds t
  convert (hasDerivAt_id' t).fun_sub (h.div_const x.cylinder) using 1
  · rfl
  rw [sub_div,div_self x.cylinder_pos.ne']

theorem lag_mono : Monotone x.lag :=
  monotone_of_hasDerivAt_nonneg x.lag_deriv fun t =>
    div_nonneg (sub_nonneg.mpr (x.axial_lt t).le) x.cylinder_pos.le

theorem bound_pos (t : ℝ) : 0 < x.lagBound t :=
  mul_pos (div_pos x.radius_pos (x.axial_pos 0)) (exp_pos _)

theorem bound_deriv (t : ℝ) :
    HasDerivAt x.lagBound (-(x.axial t/x.axial 0*x.fade t)) t := by
  have h : HasDerivAt x.s (x.axial t) t := x.ds t
  convert ((h.div_const x.radiusSum).neg.exp.const_mul (x.radiusSum/x.axial 0)) using 1
  · rfl
  change _ = x.radiusSum/x.axial 0*(x.fade t*(-(x.axial t/x.radiusSum)))
  have := x.radius_pos
  have := x.axial_pos 0
  field_simp

theorem lag_anti : AntitoneOn (fun t => x.lag t+x.lagBound t) (Ici 0) := by
  have hd := fun t => (x.lag_deriv t).fun_add (x.bound_deriv t)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) ?_
  intro t ht
  rw [← sub_eq_add_neg,sub_nonpos]
  calc
    _ ≤ x.fade t := (div_le_iff₀ x.cylinder_pos).mpr (by rw [mul_comm]; exact x.axial_fade t)
    _ ≤ _ := le_mul_of_one_le_left (exp_pos _).le
      ((one_le_div (x.axial_pos 0)).mpr (x.axial_mono (interior_subset ht)))

theorem lag_bdd : BddAbove (range x.lag) := by
  refine ⟨x.lag 0+x.lagBound 0,?_⟩
  rintro _ ⟨t,rfl⟩
  rcases le_total t 0 with h|h
  · exact (x.lag_mono h).trans (le_add_of_nonneg_right (x.bound_pos 0).le)
  · exact (le_add_of_nonneg_right (x.bound_pos t).le).trans
      (x.lag_anti self_mem_Ici (mem_Ici.mpr h) h)

theorem lag_top : Tendsto x.lag atTop (𝓝 x.outerShift) :=
  tendsto_atTop_ciSup x.lag_mono x.lag_bdd

theorem fade_top : Tendsto x.fade atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (x.sTop.atTop_div_const x.radius_pos))

theorem lag_error {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ x.outerShift-x.lag t ∧ x.outerShift-x.lag t ≤ x.lagBound t := by
  have hn : Tendsto x.lagBound atTop (𝓝 0) := by
    unfold lagBound
    simpa using x.fade_top.const_mul (x.radiusSum/x.axial 0)
  constructor
  · exact sub_nonneg.mpr (le_ciSup x.lag_bdd t)
  have he : x.outerShift+0 ≤ x.lag t+x.lagBound t :=
    le_of_tendsto (x.lag_top.add hn) ((eventually_ge_atTop t).mono
      fun y hy => x.lag_anti ht (ht.trans hy) hy)
  linarith

end
end HeunSpectralTrees.Finite.High.Sectors
