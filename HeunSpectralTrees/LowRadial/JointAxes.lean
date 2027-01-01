module

public import HeunSpectralTrees.LowRadial.RescaledChart
public import HeunSpectralTrees.LowRadial.MovingAxes

@[expose] public section

/-! # Joint continuity of the physical axes, including both endpoints -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry HeunSpectralTrees.Finite HeunSpectralTrees.Finite.High.Strip
open LowContact.Hull LowContact.Motion
noncomputable section

variable {k : ℕ} {X : ℝ → Fin (k+1) → ℂ} {Γ : ℝ → Fin (k+1) → ℝ → ℂ}
    {d : ∀ t, Cycle (Γ t)}

theorem rescaled_control {x : Fin (k+1) → ℂ} {γ : Fin (k+1) → ℝ → ℂ}
    {D : Cycle γ} (h : Fan x γ) (hd : PhysicalEquation x D)
    {M : ℝ} (i : Fin (k+1)) (hl : lengths γ i ≤ M)
    {z : ℂ} (hz : z ∈ chartRegion (chartDir k)) :
    ‖rescaledChart D i z‖ * ‖deriv (rescaledChart D i) z‖ ^ k ≤
      M^k * ‖(rootPolynomial x).eval (rescaledChart D i z)‖ := by
  have he := congrArg norm (hd.regular i _ (chart_maps h i hz))
  rw [norm_mul,norm_pow] at he
  rw [(rescaled_deriv (d := D) h i hz).deriv]
  unfold rescaledChart
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h.lengths_pos i),
    ← mul_assoc,he,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.lengths_pos i).le hl k) (norm_nonneg _)

theorem joint_axes_of_bound {B : ℝ} (hB : ∀ t ∈ unit, ‖X t‖ ≤ B)
    (hr : ∀ i, ContinuousOn (fun p : ℝ × ℝ => Γ p.1 i p.2) (unit ×ˢ Ici 0))
    (hl : ∀ i, ContinuousOn (fun t => lengths (Γ t) i) unit)
    (hf : ∀ t ∈ unit, Fan (X t) (Γ t))
    (hd : ∀ t ∈ unit, PhysicalEquation (X t) (d t))
    (i : Fin (k+1)) :
    ContinuousOn (fun p : ℝ × ℝ => (d p.1).axis i p.2) (unit ×ˢ unit) := by
  let F (t : ℝ) := rescaledChart (d t) i
  have hk := (hf 0 (by simp [unit])).order
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hl i)
  let M := max 0 (max B L)
  have h₁ (t) (ht : t ∈ unit) (j) : ‖X t j‖ ≤ M :=
    (norm_le_pi_norm _ _).trans ((hB t ht).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h₂ (t) (ht : t ∈ unit) : lengths (Γ t) i ≤ M :=
    (Real.le_norm_self _).trans ((hL t ht).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hc (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 2) : ContinuousOn (fun t => F t x) unit := by
    refine ((hr i).comp (f := fun t => (t,lengths (Γ t) i*x))
      (continuousOn_id.prodMk ((hl i).mul continuousOn_const))
      (fun t ht => ⟨ht,mul_nonneg ((hf t ht).lengths_pos i).le hx.1.le⟩)).congr ?_
    exact fun t ht => rescaled_seam (d := d t) (hf t ht) _ hx.1.le
  have ht : 0 < (chartDir k).im := chartDir_positive hk
  have hf' : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (unit ×ˢ closure (chartRegion (chartDir k))) :=
    joint_of_equation (F := F) (by omega : 0 < k) ht
      (fun t h => rescaled_closed (hf _ h) i)
      (fun t h => by simp [F,rescaledChart,((d t i).zero ((hf t h).adjacent i)).1])
      (fun t h _ hz => (rescaled_deriv (hf _ h) i hz).differentiableAt)
      (le_max_left _ _) h₁ (fun t h _ hz => rescaled_control (hf _ h) (hd _ h) i (h₂ _ h) hz) hc
  exact (hf'.comp (f := fun p : ℝ × ℝ => (p.1,(p.2:ℂ)*chartDir k)) (by fun_prop)
    (fun _ h => ⟨h.1,chart_axis ht.ne' (chartDir_norm k) h.2⟩)).congr
      fun p _ => (rescaled_axis (d p.1) i p.2).symm

theorem joint_axes (hx : ContinuousOn X unit)
    (hr : ∀ i, ContinuousOn (fun p : ℝ × ℝ => Γ p.1 i p.2) (unit ×ˢ Ici 0))
    (hl : ∀ i, ContinuousOn (fun t => lengths (Γ t) i) unit)
    (hf : ∀ t ∈ unit, Fan (X t) (Γ t))
    (hd : ∀ t ∈ unit, PhysicalEquation (X t) (d t))
    (i : Fin (k+1)) :
    ContinuousOn (fun p : ℝ × ℝ => (d p.1).axis i p.2) (unit ×ˢ unit) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  exact joint_axes_of_bound hB hr hl hf hd i

end
end HeunSpectralTrees.LowRadial
