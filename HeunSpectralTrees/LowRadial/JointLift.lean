module

public import HeunSpectralTrees.LowRadial.RegularAxis

@[expose] public section

/-! # Joint continuity and lifting along moving regular axes -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry LowContact.Motion MeasureTheory
noncomputable section

variable {k : ℕ} {X : ℝ → Fin (k+1) → ℂ} {γ : ℝ → ℝ → ℂ} {W : ℝ → ℂ}

theorem regular_joint (hk : 0 < k) (hx : ContinuousOn X unit)
    (hc : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (unit ×ˢ unit))
    (hw : ContinuousOn W unit) (h : ∀ t ∈ unit, RegularAxis (X t) (γ t) (W t)) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (γ p.1) p.2) (unit ×ˢ core) := by
  refine joint_velocity hk hc (fun t ht => (h _ ht).inj.mono Ioo_subset_Icc_self)
    (fun t ht s hs => ((h _ ht).reg s hs).differentiableAt.hasDerivAt)
    (fun t ht s hs => ((h _ ht).reg s hs).deriv.continuousAt.continuousWithinAt)
    (fun t ht => (h t ht).nz) ?_
  have hr : MapsTo Prod.fst (unit ×ˢ core) unit := fun _ hp => hp.1
  have hg : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (unit ×ˢ core) :=
    hc.mono (fun _ hp => ⟨hp.1,mem_Icc_of_Ioo hp.2⟩)
  have ha : ContinuousOn (fun p : ℝ × ℝ => ∏ j, (γ p.1 p.2 - X p.1 j)) (unit ×ˢ core) := by
    apply continuousOn_finsetProd
    exact fun j _ => hg.sub ((continuous_apply j).comp_continuousOn (hx.comp continuous_fst.continuousOn hr))
  refine ((((hw.comp continuous_fst.continuousOn hr).pow k).mul ha).div hg
    (fun _ hp => (h _ hp.1).ne_zero hp.2)).congr ?_
  intro p hp
  apply (eq_div_iff ((h _ hp.1).ne_zero hp.2)).mpr
  rw [mul_comm,(h _ hp.1).identity _ hp.2,eval_rootPolynomial]
  rfl

theorem moving_lift (hk : 0 < k) (hx : ContinuousOn X unit)
    {g : ℝ → Fin (k+1) → ℝ → ℂ} {w : ℝ → Fin (k+1) → ℂ}
    (hc : ∀ j, ContinuousOn (fun p : ℝ × ℝ => g p.1 j p.2) (unit ×ˢ unit))
    (hw : ∀ j, ContinuousOn (fun t => w t j) unit)
    (hn : ∀ t ∈ unit, ∀ j, w t j ≠ 0)
    (h : ∀ t ∈ unit, ∀ j, RegularAxis (X t) (g t j) (w t j))
    (hf : ∀ t ∈ unit, ∀ j, g t j 1 = X t j) :
    ∃ arms : ℝ → Fin (k+1) → Arm, (∀ t ∈ unit, ∀ j, (arms t j).curve = g t j) ∧
    LiftedStar X arms (fun t j => deriv (g t j)) (fun t j s => w t j / deriv (g t j) s) := by
  have hg (t : ℝ) (ht : t ∈ unit) (j : Fin (k+1)) : ContinuousOn (g t j) unit :=
    (hc j).comp (f := fun s => (t,s)) (by fun_prop) (fun _ hs => ⟨ht,hs⟩)
  let arms (t : ℝ) (j : Fin (k+1)) : Arm :=
    ⟨if t ∈ unit then g t j else (fun _ => 0),fun _ => w t j,
      by split;exact hg _ (by assumption) _;exact continuousOn_const,
      integrableOn_const (measure_Ioo_lt_top.ne)⟩
  have he (t : ℝ) (ht : t ∈ unit) (j) : (arms t j).curve = g t j := by simp [arms,ht]
  refine ⟨arms,he,fun j => (hc j).congr (fun p hp => congrFun (he _ hp.1 j) _),?_,
    fun t ht j => (congrFun (he _ ht j) _).trans (h _ ht j).start,
    fun t ht j => (congrFun (he _ ht j) _).trans (hf _ ht j),?_,?_,?_,?_⟩
  · intro j
    exact ((hw j).comp continuous_fst.continuousOn (fun _ hp => hp.1)).div
      (regular_joint (γ := fun t => g t j) hk hx (hc j) (hw j) (fun t ht => h _ ht j))
      (fun p hp => (h _ hp.1 j).nz _ hp.2)
  · intro t ht j s hs
    rw [he t ht]
    exact ((h _ ht j).reg s hs).differentiableAt.hasDerivAt
  · intro t ht j s hs
    rw [he t ht]
    exact (h _ ht j).sheet hs
  · exact fun t ht j s hs => div_ne_zero (hn _ ht j) ((h _ ht j).nz _ hs)
  · exact fun t ht j s hs => (mul_div_cancel₀ _ ((h _ ht j).nz _ hs)).symm

end
end HeunSpectralTrees.LowRadial
