module

public import HeunSpectralTrees.LowContact.MarkedArc
public import HeunSpectralTrees.LowContact.MarkedNode
public import HeunSpectralTrees.LowContact.RadialLift
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! # Simultaneous motion of rays with arbitrary moving marked crossings -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)} {t : ℝ}

theorem marks_zero (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) : (0:ℝ) ∈ marks Q i :=
  Or.inl rfl

theorem marks_one (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) : (1:ℝ) ∈ marks Q i :=
  Or.inr ⟨i,by simp⟩

theorem radial_clear (hk : k ≠ 0) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    Clear (marks Q i) (radialArc Q i) :=
  ⟨marks_finite Q i, marks_zero Q i, marks_one Q i,fun _ h => (radial_zero hk).mpr h⟩

theorem radial_track (hk : 1 < k) (hQ : Good Q) (i : Fin (k+1)) :
    Track k (ratio (tips Q)) (tips Q i) (marks Q i) (radialArc Q i) := by
  have hn : k ≠ 0 := by omega
  refine ⟨by unfold radialArc; fun_prop,by simp [radialArc],by simp [radialArc],
    (radial_zero hn).mpr (marks_zero Q i),(radial_zero hn).mpr (marks_one Q i),?_,?_,
    fun s _ => radial_sheet hn Q i s,fun _ _ he hz => he ((radial_zero hn).mp hz),?_⟩
  · intro t ht hy
    have hj := radial_joint hQ ht (i := i) (fun he => hy ((radial_zero hn).mpr he))
    exact hj.comp (f := fun t => (Q,t)) (continuousAt_const.prodMk continuousAt_id)
  · intro t _ _
    simpa [radialArc] using (hasDerivAt_id' t).ofReal_comp.mul_const (tips Q i)
  · have hh := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (kernel_integrableOn hk i hQ)
    have hi := hh.mul_continuousOn
      (show ContinuousOn (fun t : ℝ =>
        tips Q i * (scalar Q * Complex.exp (Q i/(k:ℂ))) * (t:ℂ)) (uIcc 0 1) by fun_prop)
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hi).congr ?_
    filter_upwards with t
    simp only [radialArc]
    ring

variable {ι : Type*} {L : Filter ι} {P : ι → Fin (k+1) → ℂ}

theorem radial_follows (hk : 1 < k) (hQ : Good Q) (hP : Tendsto P L (𝓝 Q))
    (hg : ∀ᶠ x in L, Good (P x)) (i : Fin (k+1)) :
    Follows k L (fun x => ratio (tips (P x))) (fun x => tips (P x) i)
      (fun x => radialArc (P x) i) (radialArc Q i) (marks Q i) := by
  refine ⟨hg.mono fun x hx => ⟨_,marks_finite _ _,radial_track hk hx i⟩,?_,?_⟩
  · intro t _
    exact ((Complex.continuous_ofReal.continuousWithinAt.tendsto).comp tendsto_snd).mul
      (((tendsto_pi_nhds.mp hP i).cexp).comp tendsto_fst)
  · intro t ht hs
    have hj := radial_joint (i := i) (t := t) hQ ht hs
    have h₂ : Tendsto (fun u : ι × ℝ => u.2) (L ×ˢ 𝓝[unit] t) (𝓝 t) :=
      (show Tendsto Prod.snd (L ×ˢ 𝓝[unit] t) (𝓝[unit] t) from tendsto_snd).mono_right nhdsWithin_le_nhds
    have h₁ : Tendsto (fun u : ι × ℝ => P u.1) (L ×ˢ 𝓝[unit] t) (𝓝 Q) := hP.comp tendsto_fst
    have hl := hj.tendsto.comp (h₁.prodMk_nhds h₂)
    simpa only [Function.comp_def] using hl

end Broken
end HeunSpectralTrees.LowContact.Motion
