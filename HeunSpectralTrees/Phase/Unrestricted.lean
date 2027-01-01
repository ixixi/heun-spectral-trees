module

public import HeunSpectralTrees.Phase.MassCorner

@[expose] public section

/-! The unrestricted estimate and the effect of the normalization on the actual integrals. -/

namespace HeunSpectralTrees.Phase

noncomputable section

theorem response_unit {x y : ℝ} (a : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖response a x y‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun t : ℝ => ((x+(y-x)*t:ℝ):ℂ)*kernel a t) (C := 1) (by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul,kernel_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact abs_blend hx hy ⟨ht.1.le,ht.2⟩)
  rw [response_eq]
  simpa using h

theorem pair_free {a b x y z r s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ 1)
    (ht : Slabs a b x y z) (hr : r ∈ Set.Icc (0:ℝ) 1) (hs' : s ∈ Set.Icc (0:ℝ) 1) :
    pair a b x y z r s ≤ 1050/1000 := by
  have hd : ‖contrast a b x y z‖ ≤ 1050/1000 := by
    have hD : (Grid.tab false 0:ℝ)/1000 = 1050/1000 := by norm_num [Grid.tab]
    rw [← hD]
    rcases le_total b a with hba|hab
    · exact phase_table (half := false) hb hba hs (by decide) (by simpa using hb.le) ht
    · rw [← contrast_mirror]
      rw [add_comm] at hs
      exact phase_table (half := false) ha hab hs (by decide) (by simpa using ha.le) ht.swap
  have h₀ : (1:ℝ) ≤ 1050/1000 := by norm_num
  rw [← one_mul (1050/1000 : ℝ)]
  exact mass_bound hr hs' (zero_le_one.trans h₀)
    ((response_unit a ht.seam ht.right).trans h₀)
    ((response_unit (-b) ht.seam ht.left).trans h₀) hd

def drift (v : ℝ → ℝ) (a : ℝ) := angularMean a
  (fun θ => ((velocityMean v-v θ:ℝ):ℂ)*Complex.exp (-Complex.I*θ))

theorem scale_norm {R C : ℝ} (hR : 0 < R) (hC : 0 < C) (r s : ℝ) (x y : ℂ) :
    ‖(r:ℂ)*((C:ℂ)*x)-(s:ℂ)*((C:ℂ)*y)‖ =
      R*C * ‖((r/R:ℝ):ℂ)*x-((s/R:ℝ):ℂ)*y‖ := by
  rw [show (r:ℂ)*((C:ℂ)*x)-(s:ℂ)*((C:ℂ)*y) =
      ((R*C:ℝ):ℂ)*(((r/R:ℝ):ℂ)*x-((s/R:ℝ):ℂ)*y) by
        have h : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
        push_cast
        field_simp]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hR hC)]

theorem drift_eq {v : ℝ → ℝ} {a b q u R : ℝ} (hR : 0 < R)
    (hC : 0 < Real.pi*q*(1-u)) (hl : LinearArc v (2*Real.pi*a))
    (hr : LinearArc v (2*Real.pi*(-b))) (r s : ℝ) :
    ‖(r:ℂ)*drift v a - (s:ℂ)*drift v (-b)‖ =
      R*(Real.pi*q*(1-u))*pair a b (velocity v q u 0) (velocity v q u a) (velocity v q u (-b))
        (r/R) (s/R) := by
  rw [drift,drift,response_weight hl hC,response_weight hr hC,scale_norm hR hC]
  rfl

end
end HeunSpectralTrees.Phase
