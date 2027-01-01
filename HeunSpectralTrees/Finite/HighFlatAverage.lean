module

public import HeunSpectralTrees.Finite.HighStrips

@[expose] public section

/-! # The seam difference as an angular average in flat arclength -/

namespace HeunSpectralTrees.Finite.High

open Velocity Real Set MeasureTheory

noncomputable section

variable {k : ℕ} {x : Sectors k} {a : ℂ} {f : StripField k}

def angularIntegral (f : StripField k) (j : Fin (k+1)) (s : ℝ) :=
  ∫ φ in (0:ℝ)..(2*π/k), f j s φ

theorem SectorMap.angular_integral {i : Fin (k+1)} {G : ℝ → ℝ → ℂ}
    (h : SectorMap x (order i) a f G) (t : ℝ) :
    (↑(2*π/k:ℝ):ℂ)*Phase.angularMean (Phase.width x (i+1) t) (G t) =
      (↑(exp t):ℂ)*a*angularIntegral f (i+1) (x.s t) := by
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (f (i+1) (x.s t)) (2*π/k)
  rw [mul_zero,mul_one,Complex.real_smul] at hs
  rw [angularIntegral,← hs,mul_left_comm]
  congr 1
  rw [Phase.angularMean,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le zero_le_one] at hy
  have hp : 0 < 2*π/k := by have := x.hkR; positivity
  have he := h.value 0 t (2*π/k*y)
    ⟨mul_nonneg hp.le hy.1,mul_le_of_le_one_right hp.le hy.2⟩
  rw [theta,position,cut_zero,zero_add,lengths,order_first,
    show (k:ℝ)*(2*π/k*y)/(2*π) = y by have := x.hkR; field_simp] at he
  exact he

def stripAverage (x : Sectors k) (f : StripField k) (j : Fin (k+1)) :=
  ∫ s in Ioi (0:ℝ), (x.A j (Function.invFun x.s s):ℂ)*angularIntegral f j s

theorem StripData.average_next (h : StripData x a f) (i : Fin (k+1)) :
    seamIntegral (seamValues f) (i+1+1) - seamIntegral (seamValues f) (i+1) =
      -Complex.I*stripAverage x f (i+1) := by
  obtain ⟨G,c,_,hG,h₀,h₁⟩ := h.sectors i
  obtain ⟨M,hM⟩ := field_bound hG.periodic hG.lip.continuous h₀.1 h₁.1
  let u := (hG.piecewise h.cauchy).field M hM
  let d := (trace x i).right
  let b := frames k a i
  have hp : 0 ≤ 2*π/k := by positivity
  have hf : d.fromSeam u = b*seamIntegral (seamValues f) (i+1) := by
    apply Transported.lineIntegral_eq
    intro t
    have he := hG.value 0 t 0 (left_mem_Icc.mpr hp)
    rw [theta_start,order_first] at he
    simp only [d,Trace.right,mul_zero]
    exact he
  have ht : d.toSeam u = b*seamIntegral (seamValues f) (i+1+1) := by
    apply Transported.lineIntegral_eq
    intro t
    have he := hG.value 0 t _ (right_mem_Icc.mpr hp)
    rw [theta_end,cut_zero,zero_add,lengths,order_first,h.match_seams _ _ (x.hs t)] at he
    simp only [d,Trace.right,zero_add]
    exact he
  have he : b*stripAverage x f (i+1) =
      (↑(2*π/k:ℝ):ℂ)*(((x.m (i+1)/x.factor:ℝ):ℂ)*(∫ t, d.charge u t)) := by
    rw [stripAverage,x.seam_substitution,← integral_const_mul,
      ← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [Function.leftInverse_invFun x.strict_s.injective t, AxisArc.charge,
      ← mul_assoc _ (↑(x.weight _ t):ℂ),← Complex.ofReal_mul,← x.rate_eq]
    change b*(_*(_*angularIntegral f (i+1) (x.s t))) =
      (↑(2*π/k:ℝ):ℂ)*(_*Phase.angularMean (Phase.width x (i+1) t) (G t))
    rw [mul_left_comm (↑(2*π/k:ℝ):ℂ),hG.angular_integral t]
    have ht' : (↑(exp (-t)):ℂ)*exp t = 1 := by
      rw [← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
    unfold Sectors.rate Sectors.raw b
    simp only [Complex.ofReal_mul]
    linear_combination -↑(x.s t)*↑(x.p t)*frames k a i*↑(x.A (i+1) t)*
      angularIntegral f (i+1) (x.s t)*ht'
  rw [d.average_identity u,hf,ht,show d.sign = 1 from rfl,Complex.ofReal_one,one_mul,
    ← mul_sub] at he
  apply mul_left_cancel₀ (show b ≠ 0 from frames_ne h.scale i)
  rw [mul_left_comm b (-Complex.I),he,← mul_assoc,← mul_assoc]
  have hc : (k:ℂ) ≠ 0 := by exact_mod_cast x.hk0.ne'
  have hr := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

theorem StripData.average (h : StripData x a f) (j : Fin (k+1)) :
    seamIntegral (seamValues f) (j+1) - seamIntegral (seamValues f) j =
      -Complex.I*stripAverage x f j := by
  simpa only [sub_add_cancel] using h.average_next (j-1)

end
end HeunSpectralTrees.Finite.High
