module

public import HeunSpectralTrees.Finite.HighMirror
public import HeunSpectralTrees.Finite.HighTipOrder
public import HeunSpectralTrees.Finite.HighSchwarzMap

@[expose] public section

/-! # The equation for the k-th power of the translated primitive -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped Real ENat

noncomputable section

variable {k : ℕ} {r : ℝ} {z : ℂ} {W : ℂ → ℂ}

theorem core_analytic (k : ℕ) (z : ℂ) : AnalyticAt ℂ (core k) z :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id).cexp

theorem core_order (hk : 0 < k) : analyticOrderAt (core k) (tipPoint k) = 1 := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  apply (core_analytic k _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · rw [core,tipPoint_exp hk,add_neg_cancel]
  have hd : HasDerivAt (core k) (exp (k*tipPoint k)*(k*1)) (tipPoint k) :=
    (((hasDerivAt_id' _).const_mul (k:ℂ)).cexp).const_add _
  rw [hd.deriv]
  exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero hn one_ne_zero)

theorem tip_frequent (hk : 0 < k) : ∃ᶠ w in 𝓝[≠] (tipPoint k), w ∈ slit k := by
  have hp : 0 < π/k := by positivity
  have ht : Tendsto (fun y : ℝ => (y:ℂ)*I) (𝓝[<] (π/k)) (𝓝[≠] (tipPoint k)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous (fun y : ℝ => (y:ℂ)*I) by
      fun_prop).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun he => (mem_Iio.mp hy).ne (by simpa [tipPoint] using congrArg im he)
  intro hn
  obtain ⟨y,hy,hy',he⟩ := ((ht.eventually hn).and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hp)))).exists
  exact hy (by simpa [slit] using (show y ∈ Ioo 0 (π/k) from ⟨he,hy'⟩))

theorem D_power (hk : 0 < k) (hz : z ∈ slit k) (r : ℝ) :
    D k r z ^ k * core k z = (r:ℂ)^k*exp (k*z) := by
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have he := slitPlane_ne_zero (core_interior hk hz)
  rw [D,mul_pow,← exp_nat_mul,mul_sub,mul_div_cancel₀ _ hn,exp_sub,exp_log he,
    mul_assoc,div_mul_cancel₀ _ he]

theorem translated_eq (hk : 1 < k) (hr : 0 < r)
    (he : ∀ z ∈ enclosed k, W z = (U k r z-U k r (tipPoint k))^k)
    (hz : z ∈ slit k) :
    (deriv W z)^k*core k z =
      ((k:ℂ)^k*(r:ℂ)^k*exp (k*z))*(W z)^(k-1) := by
  have hd : HasDerivAt W ((k:ℂ)*(U k r z-U k r (tipPoint k))^(k-1)*D k r z) z := by
    apply (((U_deriv hk hr hz).sub_const (U k r (tipPoint k))).pow k).congr_of_eventuallyEq
    filter_upwards [(open_slit k).mem_nhds hz] with w hw
    exact he w (slit_subset _ hw)
  rw [hd.deriv,he z (slit_subset _ hz),mul_pow,mul_pow,mul_assoc,D_power (by omega) hz,
    ← pow_mul,← pow_mul,Nat.mul_comm (k-1)]
  ring

theorem tip_inside (hk : 0 < k) : tipPoint k ∈ both k := by
  change (tipPoint k).im ∈ Ioo 0 _
  rw [tipPoint_im]
  have hp : 0 < π/k := by positivity
  exact ⟨hp,by linarith [show 2*π/k = 2*(π/k) by ring]⟩

theorem translated_order (hk : 2 < k) (hr : 0 < r)
    (hw : AnalyticAt ℂ W (tipPoint k))
    (he : ∀ z ∈ enclosed k, W z = (U k r z-U k r (tipPoint k))^k) :
    analyticOrderAt W (tipPoint k) = ((k-1:ℕ) : ℕ∞) := by
  have hk' : 0 < k := by omega
  let G := fun z : ℂ => (k:ℂ)^k*(r:ℂ)^k*exp (k*z)
  have ht : tipPoint k ∈ enclosed k := by
    simpa [enclosed,tipPoint_im] using (show (0:ℝ) ≤ π/k by positivity)
  have hp : W (tipPoint k) = 0 := by rw [he _ ht,sub_self,zero_pow hk'.ne']
  have hd : AnalyticAt ℂ G (tipPoint k) :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp
  have hg : G (tipPoint k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hk'.ne'))
      (pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne'))) (exp_ne_zero _)
  apply tip_order hk' hw hp _ (core_analytic k _) (core_order hk') hd hg
  · exact ((hw.deriv.pow k).mul (core_analytic k _)).frequently_eq_iff_eventually_eq
      (hd.mul (hw.pow (k-1))) |>.mp ((tip_frequent hk').mono fun _ hz =>
        translated_eq (by omega) hr he hz)
  intro hn
  have hz : ∀ᶠ z in 𝓝[≠] (tipPoint k), W z = 0 := (analyticOrderAt_eq_top.mp hn).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz',hz''⟩ := ((tip_frequent hk').and_eventually hz).exists
  have hu : U k r z = U k r (tipPoint k) :=
    sub_eq_zero.mp ((pow_eq_zero_iff hk'.ne').mp ((he _ (slit_subset k hz')).symm.trans hz''))
  have hu' := U_maps hk hr hz'
  rw [hu] at hu'
  exact (U_interior hk hr ht hu').2.ne (tipPoint_im k)

end
end HeunSpectralTrees.Finite.High.Strip
