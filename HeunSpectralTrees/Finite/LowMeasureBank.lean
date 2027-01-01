module

public import HeunSpectralTrees.Finite.LowMultiplier

@[expose] public section

/-! # Exact normalization of the five integrals including one-sided limits -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion LowContact.Motion.Broken Set Complex MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

variable {q : ListOfLogs} {t : ℝ}

theorem stock_prod (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) (t : ℝ) :
    ∏ l, stock b i q j l t = view b (banks q (index b i j) t) := by
  have h : ∀ (b : Bool) (i j l : Label), index b i j = index b i l → j = l := by decide +kernel
  let σ := Equiv.ofBijective (index b i)
    (_root_.Finite.injective_iff_bijective.mp (fun j l => h b i j l))
  rw [banks,map_prod]
  exact Equiv.prod_comp σ (fun l => view b (sheet q (index b i j) l t))

theorem body_prefix (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) (ht : 0 < t) :
    site b i q j * liftPow ((t:ℂ)*site b i q j) (bearing b i q j) (4:ℝ)⁻¹ =
      rootFactor (level b i q j) * (t:ℂ)^((4:ℂ)⁻¹) := by
  have he := lift_exponential (level b i q j) ht 4
  have him : (level b i q j).im / π = bearing b i q j := by
    rw [level,add_im,ofReal_im,zero_add,mul_I_im,ofReal_re,mul_div_cancel_left₀ _ Real.pi_pos.ne']
  rw [exp_level,him,ofReal_ofNat] at he
  rw [he,rootFactor,exp_level]; ring

theorem body_scale (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) (ht : t ∈ core) :
    multiplier b i q j * body b i q j t =
      view b (phaseWeight (index b i j) * rawCut q (index b i j) 0 t) := by
  rw [body,body_prefix _ _ _ _ ht.1,stock_prod,multiplier,initialFactor,rawCut,prefactor,
    pow_zero,mul_one,Nat.cast_ofNat,show tips q (index b i j) * exp (q (index b i j) / 4) =
      rootFactor (q (index b i j)) from rfl]
  simp only [map_mul,view_root b ht.1.le]
  field_simp [root_ne]

theorem view_integrable {f : ℝ → ℂ} (hf : IntegrableOn f core) (b : Bool) :
    IntegrableOn (fun t => view b (f t)) core := by
  cases b
  · exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf
  exact hf

theorem body_integrable (h : Good q) (b : Bool) (i j : Label) :
    IntegrableOn (body b i q j) core := by
  have hv := view_integrable (f := fun t => phaseWeight (index b i j) *
    rawCut q (index b i j) 0 t) ((raw_integrable (by decide) h _ 0).const_mul _) b
  apply IntegrableOn.congr_fun (hv.const_mul (multiplier b i q j)⁻¹) _ measurableSet_Ioo
  intro t ht
  dsimp only
  rw [← body_scale _ _ _ _ ht,inv_mul_cancel_left₀ (multiplier_ne _ _ _ _)]

theorem value_scaled (h : Good q) (b : Bool) (i j : Label) :
    view b (radialVector q 0 (index b i j)) = multiplier b i q j * value b i q j := by
  rw [radialVector,← raw_integral h,← integral_const_mul,view_integral,value,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => (body_scale _ _ _ _ ht).symm)

end
end HeunSpectralTrees.Finite.Low.Five
