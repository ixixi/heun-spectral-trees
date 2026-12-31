module

public import HeunSpectralTrees.Main.RayDiscrete
public import HeunSpectralTrees.Main.RayActive
import Mathlib.Tactic.Ring

/-! # Separation on the fixed polynomial slice -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Set Filter Topology Complex
open scoped ComplexConjugate Real
variable {k m : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {a b : ℝ}

theorem kernel_zero (k : ℕ) : boundaryKernel k 0 = rayKernel k 0 := by
  simp only [boundaryKernel,phase,ofReal_zero,zero_mul,Complex.exp_zero,one_mul]

theorem kernel_return (hk : 0 < k) (hm : m ≤ k+1)
    (hu : coneExponent k * (b-a) = 2*m*(π/k)) :
    boundaryKernel k (coneExponent k * (a-b+2*π)) = rayKernel k (k+1-m) := by
  rw [show a-b+2*π = 2*π-(b-a) by ring,kernel_reverse hk hm hu,kernel_at]

/-- Distinct shortest rays give distinct derivatives even when the leading
polynomial is kept fixed and the marked point alone is varied. -/
theorem distinct_rayMoment (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) (hne : γ ≠ δ) :
    Selection.rayMoment γ t ≠ Selection.rayMoment δ t := by
  have hk' : 0 < k := by omega
  obtain ⟨a,_,ha⟩ := starts_arg hγ hk' hd hQ hm hq
  obtain ⟨b,hb,hb'⟩ := starts_after hγ hδ hk' hd hQ hm hq hne ha
  have hab := sub_pos.mp hb.1
  obtain ⟨m,hm₁,hm₂,hgap⟩ := discrete_gap hγ hδ hk' hd hQ hm hq ha hb' hb
  apply distinct_of_pair_energy hk hm₁ hm₂
  intro u v hc ht hn
  let Γ : Bool → ℝ → ℂ := fun i => if i then γ else δ
  let a' : Bool → ℝ := fun i => if i then a else b
  let c : Bool → ℂ := fun i => if i then u else v
  have hr (i : Bool) : IsShortestRay k Q t (Γ i) := by cases i; exact hδ; exact hγ
  have hi : Function.Injective Γ := by
    intro i j
    cases i <;> cases j <;> simp [Γ,hne,hne.symm]
  have ho : OrderedAngles a' := by
    constructor
    · intro i j
      cases i <;> cases j <;> simp [a',hab.ne,hab.ne']
    · intro i j
      cases i <;> cases j <;> simp [a'] <;> linarith [hb.2,Real.pi_pos]
  have hs (i : Bool) : Starts (Γ i) t (a' i) := by cases i; exact hb'; exact ha
  have hp := discrete_energy hr hk hd hQ hm hq hi
    (show ∑ i, c i = 0 by rw [Fintype.sum_bool];exact hc)
    (by rw [Fintype.sum_bool];exact ht) ⟨false,hn⟩ ho hs
  have hrev := kernel_return hk' (Nat.le_succ_of_le hm₂) hgap
  simp only [Fintype.sum_bool,endModel,tipModel,forwardGap,a',c,Bool.false_eq_true,
    ite_false,ite_true,ite_eq_left le_rfl,ite_eq_left hab.le,ite_eq_right hab.not_ge,
    sub_self,mul_zero,kernel_zero,hgap,kernel_at,hrev] at hp
  unfold chargeEnergy
  rw [map_zero]
  convert hp using 2
  ring

theorem active_at_tie (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : t ∈ spectralTree k Q) (hq : Q.eval t ≠ 0) :
    Selection.DistinctActiveAt (fun w => metricHeight k Q w - heightConstant k) t := by
  rcases ht with ht|⟨_,γ,δ,hγ,hδ,hne⟩
  · exact (hq (mem_roots hQ.ne_zero |>.mp (Multiset.mem_toFinset.mp ht))).elim
  · exact active_at_moments (by omega) hd hQ hm hq hγ hδ
      (distinct_rayMoment hγ hδ hk hd hQ hm hq hne)

end HeunSpectralTrees.Energy
