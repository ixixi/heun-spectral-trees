module

public import HeunSpectralTrees.LowContact.ActedDerivative
public import HeunSpectralTrees.LowContact.MarkedOne
public import HeunSpectralTrees.LowRadial.MomentChart

@[expose] public section

/-! # Recovering the second differential from ordinary moments -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial


namespace Broken
variable {k m : ℕ} {u : Fin (k+1) → ℂ} {a : Arc} {S : Set ℝ} {j : Fin (k+1)}

def eta (a : Arm) := ∫ s in core, a.weight s / a.curve s

def HasEta (a : Arm) := IntegrableOn (fun s => a.weight s/a.curve s) core

theorem eta_moment (hk : 2 ≤ k) (hS : S.Finite) (h : Track k (ratio u) (u j) S a)
    (hi : HasEta (arm h)) :
    poly Finset.univ u 0 * eta (arm h) = - (arm h).eval (test k (poly Finset.univ u)) := by
  let P := poly Finset.univ u
  let f := fun t => P 0 * ((arm h).weight t / (arm h).curve t)
  let g := fun t => (arm h).weight t * test k P ((arm h).curve t)
  have hf : IntegrableOn f core := Integrable.const_mul hi _
  have hg : IntegrableOn g core :=
    (arm h).integrable_eval (test_entire (poly_entire u)).continuous
  have he := integral_split (a := 0) (b := 1) hS zero_le_one
    (W := fun t => (k:ℂ)*acted P a t) (continuousOn_const.mul (h.acted_cont hk))
    (f := fun t => f t + g t)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hf.add hg))
    (fun t ht hs => h.acted_deriv (by omega) ht hs)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    integral_add hf hg] at he
  simp only [acted,h.left,h.right,zero_mul,mul_zero,sub_zero] at he
  unfold f at he
  rw [integral_const_mul] at he
  exact eq_neg_of_add_eq_zero_left he

theorem eta_relation (hk : 2 ≤ k) (hu : ∀ j, u j ≠ 0)
    {A : Fin (m+1) → Arm} {L : (Fin (m+1) → ℂ) →L[ℂ] ℂ}
    (ha : ∀ i, ∃ j, ∃ S : Set ℝ, ∃ a, S.Finite ∧ ∃ h : Track k (ratio u) (u j) S a, arm h=A i)
    (hi : ∀ i, HasEta (A i)) (hl : Vanishes A L) :
    L (fun i => eta (A i))=0 := by
  let P := poly Finset.univ u
  obtain ⟨r,hr⟩ := arm_radius A
  have hh : L (fun i => (A i).eval (test k P))=0 :=
    holomorphic_tests (R := r+1) hl (by simp) hr (test_entire (poly_entire u)).differentiableOn
  have hn : P 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hu i).symm
  apply mul_left_cancel₀ hn
  rw [mul_zero,← smul_eq_mul,← map_smul]
  have he : P 0 • (fun i => eta (A i)) = -(fun i => (A i).eval (test k P)) := by
    ext1 i
    obtain ⟨j,S,a,hS,h,e⟩ := ha i
    rw [Pi.smul_apply,Pi.neg_apply,smul_eq_mul,← e]
    exact eta_moment hk hS h (e.symm ▸ hi i)
  rw [he,map_neg,hh,neg_zero]

end Broken

end HeunSpectralTrees.LowContact.Motion
