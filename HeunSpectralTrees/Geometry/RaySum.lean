module

public import HeunSpectralTrees.Geometry.TangentTurn
public import HeunSpectralTrees.Geometry.TipCount
public import HeunSpectralTrees.Geometry.Labelled
import Mathlib.Tactic.Linarith

/-! # Total angular displacement about the principal roots -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology Real

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ} {a b : ℝ}

theorem phase_sum {ι : Type*} (I : Finset ι) (A : ι → ℝ) :
    phase (∑ i ∈ I, A i) = ∏ i ∈ I, phase (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [phase]
  | @insert i I hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,phase_add,ih]

theorem phase_nat_mul (n : ℕ) (u : ℝ) : phase (n*u) = phase u ^ n := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,phase_add,ih,pow_succ]

theorem unitDirection_prod {ι : Type*} (I : Finset ι) (z : ι → ℂ) :
    unitDirection (∏ i ∈ I, z i) = ∏ i ∈ I, unitDirection (z i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [unitDirection]
  | @insert i I hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,unitDirection_mul,ih]

theorem RadialAngles.velocity (h : RadialAngles γ t a b) (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    Tendsto (fun s => unitDirection (deriv γ s)) (𝓝[>] 0) (𝓝 (phase a)) := by
  obtain ⟨P,hP,hpP⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ.ne_zero t
  have hp : P.eval t ≠ 0 := fun h => hpP (dvd_iff_isRoot.mpr h)
  have hmt := hm t
  have he : Q.rootMultiplicity t + (k-Q.rootMultiplicity t+1) = k+1 := by omega
  obtain ⟨D,_,hl⟩ := cancelled_labels hk hd hQ hm hP hp he
  have hu := (hl ⟨γ,hγ⟩).2
  rw [tendsto_nhds_unique h.initial hu.1]
  exact hu.2

theorem RayTurn.radial {d : ℝ} (h : RayTurn γ t d) : ∃ a, RadialAngles γ t a (a+d) := by
  obtain ⟨A,hA,ha,ht⟩ := h
  exact ⟨A 0,A,hA.mono Ioi_subset_Ici_self,fun s hs => ha s hs.le,
    (hA 0 le_rfl).mono Ioi_subset_Ici_self,ht⟩

/-- The open-ray version includes the case of a principal root at the tip.
Each occurrence of that root contributes exactly the radial turn. -/
theorem RadialAngles.root_sum (h : RadialAngles γ t a b) (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    {ξ : Fin (k+1) → ℂ} (hξ : Q.roots = ↑(List.ofFn ξ)) {f : Fin (k+1) → ℝ}
    (hf : ∀ i, ∃ x, RadialAngles γ (ξ i) x (x+f i)) :
    ∑ i, f i = (k+1:ℝ)*(b-a) := by
  choose x hx using hf
  unfold RadialAngles at hx
  choose R hr he h₀ hTop using hx
  obtain ⟨T,ht,he',ht₀,htTop⟩ := h.tangent hγ hk hd hQ hm (h.velocity hγ hk hd hQ hm)
  obtain ⟨A,ha,hA,ha₀,haTop⟩ := h
  let F := fun s => (∑ i, R i s) - (A s + (k:ℝ)*T s)
  have hc : ContinuousOn F (Ioi 0) :=
    (continuousOn_finsetSum _ (fun i _ => hr i)).sub (ha.add (continuousOn_const.mul ht))
  have hp : ∀ s ∈ Ioi 0, phase (F s) = 1 := by
    intro s hs
    have hu := congrArg unitDirection (hγ.arclength hk hd hQ hm hs)
    rw [unitDirection_mul,unitDirection_pow,hA _ hs,he' _ hs,
      ← rootPolynomial_of_monic hQ hξ,eval_rootPolynomial,unitDirection_prod] at hu
    simp only [fun i => he i s hs] at hu
    unfold F
    rw [phase_sub,phase_sum,phase_add,phase_nat_mul,hu]
    exact div_self (hu ▸ mul_ne_zero (phase_ne _) (pow_ne_zero _ (phase_ne _)))
  have h₁ : (∑ i, x i) - (a+(k:ℝ)*a) = F 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_finsetSum _ (fun i _ => h₀ i)).sub (ha₀.add (ht₀.const_mul _)))
      tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact phase_const isPreconnected_Ioi hc hp hs zero_lt_one
  have h₂ : (∑ i, (x i+f i)) - (b+(k:ℝ)*b) = F 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_finsetSum _ (fun i _ => hTop i)).sub (haTop.add (htTop.const_mul _)))
      tendsto_const_nhds ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact phase_const isPreconnected_Ioi hc hp hs zero_lt_one
  rw [Finset.sum_add_distrib] at h₂
  linarith

theorem RadialAngles.rayTurn_sum (h : RadialAngles γ t a b) (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    {ξ : Fin (k+1) → ℂ} (hξ : Q.roots = ↑(List.ofFn ξ)) {f : Fin (k+1) → ℝ}
    (hf : ∀ i, RayTurn γ (ξ i) (f i)) : ∑ i, f i = (k+1:ℝ)*(b-a) :=
  h.root_sum hγ hk hd hQ hm hξ (fun i => (hf i).radial)

end HeunSpectralTrees.Geometry
