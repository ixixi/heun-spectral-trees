module

public import HeunSpectralTrees.Periods.VerticalOrdinary
import Mathlib.Tactic.Linarith

/-! # The real, nonzero jump period on the whole open arm -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Planar Transfer Selection Polynomial MeasureTheory Filter Set Complex
open scoped Topology

theorem quartic_star_selection
    (hc : IsPreconnected {x ∈ oneRayDomain 3 | (monicPolynomial x.1).Separable})
    (h : IsPreconnected (spectralTree 3 (X^4-X))ᶜ) :
    spectralTree 3 (X^4-X) = radialStar 3 := by
  let P := (X^4-X : ℂ[X])
  have hd : P.natDegree = 3+1 :=
    (natDegree_sub_eq_left_of_natDegree_lt (by simp)).trans (by simp)
  have hm : P.Monic := (monic_X_pow 4).sub_of_left (by simp)
  let A : Operator 3 := ⟨fun i => if i = 3 then P else 0,by decide,
    fun i _ => by split <;> simp_all only [natDegree_zero,le_refl,Nat.zero_le],hd,hm⟩
  exact (selected_star A (by decide) rfl hc h).1

theorem vertical_period (hF : FullOrientation 3)
    (hc : IsPreconnected {x ∈ oneRayDomain 3 | (monicPolynomial x.1).Separable})
    (h : IsPreconnected (spectralTree 3 (X^4-X))ᶜ)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    let Q := (X^4+C I*X : ℂ[X])
    let t := I*x
    ordinaryPoint 3 Q t ∧
      ∃ γ δ A B n, PairAt 3 Q t γ δ ∧ TwoBranches 3 Q t γ δ A B ∧
        IntegralBranch 3 Q t γ A ∧ IntegralBranch 3 Q t δ B ∧
        PairedPeriod 3 Q t (liftedAction (A-B) n) (jumpEta 3 A B) ∧
        (liftedAction (A-B) n t).re = 0 ∧
        (jumpEta 3 A B t).im = 0 ∧ (jumpEta 3 A B t).re ≠ 0 := by
  intro Q t
  let P := (X^4-X : ℂ[X])
  have hd : P.natDegree = 3+1 :=
    (natDegree_sub_eq_left_of_natDegree_lt (by simp)).trans (by simp)
  have hp : P.Monic := (monic_X_pow 4).sub_of_left (by simp)
  have h₀ : P.scaleRoots I = Q := quartic_rotation
  have hQ : Q.Monic := by rw [← h₀]; exact (monic_scaleRoots_iff I).mpr hp
  have hd' : Q.natDegree = 3+1 := by rw [← h₀,natDegree_scaleRoots,hd]
  have hm : ∀ z, Q.rootMultiplicity z < 3 := by
    intro z
    rw [← h₀,← mul_inv_cancel_left₀ I_ne_zero z,rootMultiplicity_scaleRoots P
      (show IsLeftRegular I from fun _ _ h => mul_left_cancel₀ I_ne_zero h)]
    exact arm_multiplicity (by decide) rfl hp _
  have ht := vertical_ordinary hF (quartic_star_selection hc h) hx
  obtain ⟨γ,δ,hg⟩ := pair_exists (by decide) hd' hQ hm ht
  obtain ⟨A,B,ha,hA,hB⟩ := two_integral_branches (by decide) hd' hQ hm hg
  obtain ⟨n,hn,hr,hne,_,_,hi⟩ := ha.jump_period hg hA hB (by decide) hd' hQ hm
  let c := fun s : ℝ => I*((x+s:ℝ):ℂ)
  have h₁ : HasDerivAt c I 0 := by
    simpa only [ofReal_one,mul_one] using
      ((hasDerivAt_id' (0:ℝ)).const_add x).ofReal_comp.const_mul I
  have h₂ : ∀ᶠ s in 𝓝 (0:ℝ), c s ∈ spectralTree 3 Q := by
    have hc : ContinuousAt (fun s : ℝ => x+s) 0 := by fun_prop
    filter_upwards [hc.eventually (Ioo_mem_nhds (by simpa using hx.1) (by simpa using hx.2))]
      with s hs
    exact vertical_arm _ (Ioo_subset_Icc_self hs)
  have him := hi c I (by simp [c]) h₁ h₂
  rw [I_mul_re,neg_eq_zero] at him
  exact ⟨ht,γ,δ,A,B,n,hg,ha,hA,hB,hn,hr,him,fun he => hne (Complex.ext he him)⟩

end HeunSpectralTrees.Periods
