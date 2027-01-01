module

public import HeunSpectralTrees.LowContact.ArmLift

@[expose] public section

/-! # Transporting the differential by a polynomial motion -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial


variable {k d : ℕ} {x x' : Fin (k+1) → ℂ} {j : Fin (k+1)} {a : Arc} {c : Fin (d+1) → ℂ}

def bend (x : Fin (k+1) → ℂ) (a : Arc) (c : Fin (d+1) → ℂ) : Arc where
  z s := move c (a.z s)
  v s := speed c (a.z s)*a.v s
  y s := a.y s*multiplier x c (a.z s)

theorem ratio_bend (hk : 0 < k) (h : ∀ i, move c (x i) = x' i) (z : ℂ) :
    ratio x z * multiplier x c z ^ k = ratio x' (move c z) := by
  have he : poly Finset.univ x' (move c z) =
      (∏ i, factorAtTip c (x i) z) * poly Finset.univ x z := by
    unfold poly
    simp_rw [← h,move_sub,Finset.prod_mul_distrib]
  rw [ratio,ratio,he,multiplier_pow hk,div_mul_div_comm,mul_comm (poly _ _ z),move]

theorem multiplier_ne (hk : 0 < k) {z : ℂ} (h : Safe x c z) : multiplier x c z ≠ 0 := by
  have hn : multiplier x c z ^ k ≠ 0 := by
    rw [multiplier_pow hk]
    exact div_ne_zero (Complex.slitPlane_ne_zero h.1)
      (Finset.prod_ne_zero_iff.mpr fun i _ => Complex.slitPlane_ne_zero (h.2 i))
  exact fun e => hn (by rw [e,zero_pow hk.ne'])

theorem bend_admissible (hk : 0 < k) (ha : Admissible k (ratio x) (x j) a)
    (h : ∀ i, move c (x i) = x' i) (hs : ∀ s ∈ unit, Safe x c (a.z s)) :
    Admissible k (ratio x') (x' j) (bend x a c) := by
  have hT := continuousOn_const (c := c) |>.prodMk ha.cont
  refine ⟨(move_continuous d).comp_continuousOn hT,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [bend,ha.start,move]
  · simp only [bend,ha.finish,h]
  · simp [bend,ha.left]
  · simp [bend,ha.right]
  · refine ha.lift.mul ?_
    intro s hh
    have hi := Ioo_subset_Icc_self hh
    exact (multiplier_analytic (hs _ hi)).continuousAt.comp_continuousWithinAt
      (f := fun s => (c,a.z s)) ((hT.mono Ioo_subset_Icc_self) _ hh)
  · intro s hh
    exact (move_deriv c _).comp s (ha.deriv s hh)
  · intro s hh
    simp only [bend,mul_pow,ha.sheet _ hh]
    exact ratio_bend hk h _
  · exact fun s hh => mul_ne_zero (ha.nz _ hh) (multiplier_ne hk (hs _ (Ioo_subset_Icc_self hh)))
  · have hcl : ContinuousOn (fun s => densityChange x c (a.z s)) unit := fun s hh =>
      (change_analytic (hs s hh)).continuousAt.comp_continuousWithinAt (f := fun s => (c,a.z s)) (hT _ hh)
    have he : IntervalIntegrable (fun s => a.v s*a.y s) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ha.int
    have he' := he.mul_continuousOn (show ContinuousOn (fun s => densityChange x c (a.z s))
        (Set.uIcc (0:ℝ) 1) by rw [uIcc_of_le zero_le_one];exact hcl)
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp he').congr_fun _ measurableSet_Ioo
    intro s _
    simp only [bend,densityChange]
    ring

theorem bend_value {X : ℝ → Fin (k+1) → ℂ} {arms : ℝ → Fin (k+1) → Arm}
    {V Y : ℝ → Fin (k+1) → ℝ → ℂ} {t : ℝ}
    (h : LiftedStar X arms V Y) (ht : t ∈ unit) (j : Fin (k+1)) (n : ℕ) :
    (bend (X t) (lifted (arms t j) (V t j) (Y t j)) c).value n =
      transported (X t) (arms t j) c n := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [Arc.density,bend,lifted,ite_eq_left hs,h.weight _ ht j _ hs,densityChange]
  ring

end HeunSpectralTrees.LowContact.Motion
