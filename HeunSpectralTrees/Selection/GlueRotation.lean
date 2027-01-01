module

public import HeunSpectralTrees.LowRadial.FanParameter

@[expose] public section

/-! # Rotation of adjacent seams at equal length -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite

variable {X Y : Fin (k+1) → ℂ} {γ δ : Fin (k+1) → ℝ → ℂ}
    {j l : Fin (k+1)}

open HeunSpectralTrees.LowRadial HeunSpectralTrees.LowContact.Motion

variable {d : Cycle γ}

theorem equal_widths (h : Fan X γ)
    (hl : ∀ i j, lengths γ i = lengths γ j) (i : Fin (k+1)) :
    widths γ i = step k := by
  have hw (j) : widths γ j = widths γ i := by
    have e : lengths γ j * Real.sin (π/k) = lengths γ i * Real.sin (π/k) :=
      congrArg (· * Real.sin (π/k)) (hl j i)
    rw [lengths,lengths,sector_height_half h.order,sector_height_half h.order] at e
    linarith
  have hs := h.total_widths
  rw [Finset.sum_congr rfl (fun j _ ↦ hw j),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hs
  rw [step,eq_div_iff (by positivity),mul_comm,hs]

theorem shifted_fan (h : Fan X γ) : Fan X (fun j ↦ γ (j+1)) := by
  obtain ⟨a,ha⟩ := h.starts
  refine ⟨h.order,h.mult,h.mark,fun i ↦ h.ray _,a+step k,fun i ↦ ?_⟩
  have he := ha (i+1)
  change Tendsto _ _ (𝓝 (phase (a+(i+1).val*step k))) at he
  rw [detour_phase _ i,show a+(i+1).val*step k+detour i = a+step k+i.val*step k
    by linarith [departure_step a i]] at he
  exact he

theorem rotated_fan (h : Fan X γ) (hx : divisorProduct X ≠ 0) (a : ℝ) :
    Fan (phase a • X) (fun j ↦ phase a • γ j) := by
  have hn := phase_ne a
  have hy : divisorProduct (phase a • X) ≠ 0 := by
    rw [divisor_homogeneous]
    exact mul_ne_zero (pow_ne_zero _ hn) hx
  obtain ⟨b,hb⟩ := h.starts
  refine ⟨h.order,regular_multiplicity h.order (divisor_ne_zero.mp hy).2,
    divisor_nonroot hy,fun i ↦ (scale_shortest h.order hx (h.ray i) hn).1,a+b,fun i ↦ ?_⟩
  rw [add_assoc,phase_add]
  apply ((hb i).const_mul (phase a)).congr'
  filter_upwards with s
  simp only [sub_zero,Pi.smul_apply,smul_eq_mul,unitDirection_mul]
  rw [show unitDirection (phase a) = phase a by simp [unitDirection,phase_one]]

theorem equal_length_rotation (h : Fan X γ) (hd : PhysicalEquation X d)
    (hl : ∀ i j, lengths γ i = lengths γ j) (j : Fin (k+1)) (s : ℝ) :
    γ (j+1) s = phase (step k) * γ j s := by
  have htip : Fan d.tips γ := by
    have he := polynomial_tips h hd.tips
    exact ⟨h.order,by rw [he]; exact h.mult,by rw [he]; exact h.mark,
      by rw [he]; exact h.ray,h.starts⟩
  have hn := divisor_ne_zero.mpr ⟨d.nonzero h,d.distinct h⟩
  have hr : MatchedFans X (phase (step k) • d.tips) (fun i ↦ γ (i+1))
      (fun i ↦ phase (step k) • γ i) := by
    refine ⟨shifted_fan h,rotated_fan htip hn _,?_⟩
    intro i
    have he := (h.adjacent i).width.2.2
    rw [show seamWidth (pairAt γ i) = step k from equal_widths h hl i] at he
    exact he.symm.trans (scale_shortest h.order hn (htip.ray i) (phase_ne (step k))).2.symm
  exact congrFun (congrFun hr.ray_eq j) s

end HeunSpectralTrees.Selection
