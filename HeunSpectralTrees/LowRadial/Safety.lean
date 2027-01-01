module

public import HeunSpectralTrees.LowRadial.Motion

@[expose] public section

/-! # A uniform choice of logarithm for small displacements -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k d : ℕ} {c : Fin (d+1) → ℂ} {X : Fin (k+1) → ℂ} {z : ℂ}

def Safe (X : Fin (k+1) → ℂ) (c : Fin (d+1) → ℂ) (z : ℂ) :=
  factorAtZero c z ∈ slitPlane ∧ ∀ j, factorAtTip c (X j) z ∈ slitPlane

theorem safe_open (X : Fin (k+1) → ℂ) (d : ℕ) :
    IsOpen {p : (Fin (d+1) → ℂ) × ℂ | Safe X p.1 p.2} := by
  unfold Safe
  rw [ofPred_and,ofPred_forall]
  refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun i => ?_)
  · exact isOpen_slitPlane.preimage
      (show Continuous (fun p : (Fin (d+1) → ℂ) × ℂ => factorAtZero p.1 p.2) by
        unfold factorAtZero; fun_prop)
  · exact isOpen_slitPlane.preimage
      (show Continuous (fun p : (Fin (d+1) → ℂ) × ℂ => factorAtTip p.1 (X i) p.2) by
        unfold factorAtTip powerChord; fun_prop)

theorem eventually_safe (X : Fin (k+1) → ℂ) (d : ℕ) {K : Set ℂ} (hK : IsCompact K) :
    ∀ᶠ c : Fin (d+1) → ℂ in 𝓝 0, ∀ z ∈ K, Safe X c z := by
  have h : ({0} : Set (Fin (d+1) → ℂ)) ×ˢ K ⊆ {p | Safe X p.1 p.2} := by
    rintro ⟨c,z⟩ ⟨hc,_⟩
    change c = 0 at hc
    simp [hc,Safe,factorAtZero,factorAtTip,slitPlane]
  obtain ⟨U,V,hU,_,hu,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton hK
    (safe_open X d) h
  exact eventually_of_mem (hU.mem_nhds (hu (mem_singleton _))) fun c hc z hz =>
    hUV (show (c,z) ∈ U ×ˢ V from ⟨hc,hv hz⟩)

theorem analytic_coordinate (c : Fin (d+1) → ℂ) (z : ℂ) (i : Fin (d+1)) :
    AnalyticAt ℂ (fun p : (Fin (d+1) → ℂ) × ℂ => p.1 i) (c,z) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d+1) => ℂ) i).analyticAt _).comp
    analyticAt_fst

theorem multiplier_analytic (h : Safe X c z) :
    AnalyticAt ℂ (fun p : (Fin (d+1) → ℂ) × ℂ => multiplier X p.1 p.2) (c,z) := by
  unfold multiplier
  refine AnalyticAt.mul (AnalyticAt.cpow ?_ analyticAt_const h.1) ?_
  · unfold factorAtZero
    exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ =>
      (analytic_coordinate c z i).mul (analyticAt_snd.pow _))
  · refine Finset.analyticAt_fun_prod _ fun j _ => AnalyticAt.cpow ?_ analyticAt_const (h.2 j)
    unfold factorAtTip powerChord
    exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ =>
      (analytic_coordinate c z i).mul (Finset.analyticAt_fun_sum _ fun r _ =>
        (analyticAt_snd.pow _).mul analyticAt_const))

theorem change_analytic (h : Safe X c z) :
    AnalyticAt ℂ (fun p : (Fin (d+1) → ℂ) × ℂ => densityChange X p.1 p.2) (c,z) := by
  refine AnalyticAt.mul ?_ (multiplier_analytic h)
  unfold speed
  exact analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ =>
    ((analytic_coordinate c z i).mul analyticAt_const).mul (analyticAt_snd.pow _))

theorem move_analytic (c : Fin (d+1) → ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun p : (Fin (d+1) → ℂ) × ℂ => move p.1 p.2) (c,z) := by
  unfold move factorAtZero
  exact analyticAt_snd.mul (analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ =>
    (analytic_coordinate c z i).mul (analyticAt_snd.pow _)))

end
end HeunSpectralTrees.LowRadial
