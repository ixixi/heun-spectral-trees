module

public import HeunSpectralTrees.LowRadial.RealProbe
public import HeunSpectralTrees.LowRadial.PrescribedLengths

@[expose] public section

/-! # A family of normalized axes over a first-countable parameter space -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry Selection HeunSpectralTrees.Finite
open WidthClosure LowContact.Hull LowContact.Motion
noncomputable section

variable {k : ℕ} {D : Type*} [TopologicalSpace D] [FirstCountableTopology D]
    {A X : D → Fin (k+1) → ℂ} {Γ : D → Fin (k+1) → ℝ → ℂ} {d : ∀ t, Cycle (Γ t)}

theorem parametric_axes (hk : 2 ≤ k) (ha : Continuous A)
    (hs : ∀ y, SortedEnds (A y)) (hx : ∀ y, Realizes A y (X y))
    (hf : ∀ y, Fan (X y) (Γ y)) (he : ∀ y i, terminalCoefficient (Γ y i) = A y i)
    (hd : ∀ y, PhysicalEquation (X y) (d y)) (hl : ∀ i, Continuous (fun y => lengths (Γ y) i))
    (i : Fin (k+1)) : Continuous (fun p : D × unit => (d p.1).axis i p.2) := by
  have hr := continuous_of_rigidity hk ha hs hx hf he i
  obtain ⟨B,hB⟩ := normalized_bound hk
  apply continuous_of_real_probes
  intro g S hS hg
  let y (t : ℝ) := (g t).1
  let F (t : ℝ) := rescaledChart (d (y t)) i
  have hu : ContinuousOn (fun t => lengths (Γ (y t)) i) S :=
    (hl i).comp_continuousOn hg.fst
  obtain ⟨L,hL⟩ := hS.exists_bound_of_continuousOn hu
  let M := max 0 (max B L)
  have h₁ (t) (_ : t ∈ S) (j) : ‖X (y t) j‖ ≤ M :=
    (norm_le_pi_norm _ _).trans ((hB _ (hx _).1).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h₂ (t) (ht : t ∈ S) : lengths (Γ (y t)) i ≤ M :=
    (Real.le_norm_self _).trans ((hL t ht).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hc (x : ℝ) (hx' : x ∈ Ioo (0:ℝ) 2) : ContinuousOn (fun t => F t x) S := by
    refine (hr.comp_continuousOn (f := fun t => (y t,lengths (Γ (y t)) i*x))
      (hg.fst.prodMk (hu.mul continuousOn_const))).congr ?_
    exact fun t _ => rescaled_seam (d := d (y t)) (hf _) _ hx'.1.le
  have ht := chartDir_positive hk
  have hf' : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (S ×ˢ closure (chartRegion (chartDir k))) :=
    joint_of_equation (F := F) (by omega : 0 < k) ht
      (fun _ _ => rescaled_closed (hf _) i)
      (fun t _ => by simp [F,rescaledChart,((d (y t) i).zero ((hf _).adjacent i)).1])
      (fun _ _ _ hz => (rescaled_deriv (hf _) i hz).differentiableAt)
      (le_max_left _ _) h₁ (fun t h _ hz => rescaled_control (hf _) (hd _) i (h₂ _ h) hz) hc
  have hv := continuous_subtype_val.comp_continuousOn hg.snd
  refine (hf'.comp (f := fun t => (t,(((g t).2.val):ℂ)*chartDir k))
    (continuousOn_id.prodMk ((Complex.continuous_ofReal.comp_continuousOn hv).mul continuousOn_const))
    (fun t h => ⟨h,chart_axis ht.ne' (chartDir_norm k) (g t).2.property⟩)).congr ?_
  exact fun t _ => (rescaled_axis (d (y t)) i (g t).2.val).symm

end
end HeunSpectralTrees.LowRadial
