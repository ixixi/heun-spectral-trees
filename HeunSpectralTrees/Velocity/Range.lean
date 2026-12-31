module
public import HeunSpectralTrees.Phase.Velocity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Occupation of an interval of values by a periodic function with one-sided slope bounds. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity

open Set intervalIntegral

theorem compare {F g : ℝ → ℝ} (hF : Continuous F) (hg : Continuous g)
    (h : ∀ x, ∃ d, HasDerivWithinAt F d (Ici x) x ∧ d ≤ g x)
    {a b : ℝ} (hab : a ≤ b) : F b - F a ≤ ∫ t in a..b, g t := by
  choose d hd hd' using h
  let G := fun y => F a + ∫ t in a..y, g t
  have hG (y : ℝ) : HasDerivAt G (g y) y :=
    (integral_hasDerivAt_right (hg.intervalIntegrable a y)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun y => (hG y).continuousAt
  have e := image_le_of_deriv_right_le_deriv_boundary (a := a) (b := b)
    (f := F) (f' := d) (B := G) (B' := g) hF.continuousOn (fun t _ => hd t)
    (by simp [G]) hc.continuousOn (fun t _ => (hG t).hasDerivWithinAt)
    (fun t _ => hd' t) (x := b) ⟨hab,le_rfl⟩
  unfold G at e
  linarith

def gap (c r y : ℝ) := r^2-(y-c)^2
def primitive (c r y : ℝ) := r^2*(y-c)-(y-c)^3/3

theorem dprimitive (c r y : ℝ) : HasDerivAt (primitive c r) (gap c r y) y := by
  have h := (hasDerivAt_id' y).sub_const c
  convert (h.const_mul (r^2)).fun_sub ((h.fun_pow 3).div_const 3) using 1
  · rfl
  · unfold gap
    norm_num

theorem range_points {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1) :
    ∃ c r a b : ℝ, 0 ≤ r ∧ a ≤ b ∧ b ≤ a+1 ∧ f a = c-r ∧ f b = c+r ∧
      ∀ y, 0 ≤ gap c r (f y) := by
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hc.continuousOn
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hc.continuousOn
  obtain ⟨b,hb,he⟩ := hp.exists_mem_Ico zero_lt_one t a
  have h₀ : f a ≤ f t := hmin ht
  refine ⟨(f a+f t)/2,(f t-f a)/2,a,b,by linarith,hb.1,hb.2.le,by ring,
    by rw [← he]; ring,?_⟩
  intro y
  obtain ⟨z,hz,e⟩ := hp.exists_mem_Ico zero_lt_one y 0
  rw [zero_add] at hz
  have h₁ : f a ≤ f y := e.symm ▸ hmin (Ico_subset_Icc_self hz)
  have h₂ : f y ≤ f t := e.symm ▸ hmax (Ico_subset_Icc_self hz)
  unfold gap
  linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem occupancy {f : ℝ → ℝ} {A B : ℝ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (hd : ∀ t, ∃ d ∈ Icc (-B) A, HasDerivWithinAt f d (Ici t) t)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ c r : ℝ, 0 ≤ r ∧ (4*r^3/3)*(1/A+1/B) ≤ ∫ t in (0:ℝ)..1, gap c r (f t) := by
  obtain ⟨c,r,a,b,hr,hab,hba,ha,hb,hg⟩ := range_points hc hp
  let g := fun t => gap c r (f t)
  let F := fun t => primitive c r (f t)
  have hF : Continuous F := by unfold F primitive; fun_prop
  have hG : Continuous g := by unfold g gap; fun_prop
  have h₁ : F b - F a ≤ ∫ t in a..b, A*g t := by
    refine compare hF (continuous_const.mul hG) ?_ hab
    intro t
    obtain ⟨d,hd,hf⟩ := hd t
    refine ⟨_,(dprimitive c r (f t)).comp_hasDerivWithinAt t hf,?_⟩
    exact (mul_le_mul_of_nonneg_left hd.2 (hg t)).trans_eq (mul_comm _ _)
  have h₂ : -F (a+1) - -F b ≤ ∫ t in b..(a+1), B*g t := by
    refine compare hF.neg (continuous_const.mul hG) ?_ hba
    intro t
    obtain ⟨d,hd,hf⟩ := hd t
    refine ⟨_,((dprimitive c r (f t)).comp_hasDerivWithinAt t hf).neg,?_⟩
    change -(gap c r (f t)*d) ≤ B*gap c r (f t)
    linarith only [mul_le_mul_of_nonneg_left hd.1 (hg t)]
  have hG' : Function.Periodic g 1 := fun x => by unfold g; rw [hp]
  have e := hG'.intervalIntegral_add_eq a 0
  rw [zero_add] at e
  refine ⟨c,r,hr,?_⟩
  change _ ≤ ∫ t in (0:ℝ)..1, g t
  rw [← e,← integral_add_adjacent_intervals (hG.intervalIntegrable a b)
    (hG.intervalIntegrable b (a+1)),mul_add,mul_one_div,mul_one_div]
  unfold F primitive at h₁ h₂
  rw [integral_const_mul,hb,ha] at h₁
  rw [integral_const_mul,hp,ha,hb] at h₂
  exact add_le_add ((div_le_iff₀ hA).mpr (by linarith only [h₁]))
    ((div_le_iff₀ hB).mpr (by linarith only [h₂]))

end HeunSpectralTrees.Velocity
