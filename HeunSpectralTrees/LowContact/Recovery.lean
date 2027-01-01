module

public import HeunSpectralTrees.LowContact.ArmLift
public import HeunSpectralTrees.LowContact.EtaMoment

@[expose] public section

/-! # The reciprocal moment on physical arms -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k m : ℕ} {A : ℝ → Fin (k+1) → Arm} {X : ℝ → Fin (k+1) → ℂ}
  {V Y : ℝ → Fin (k+1) → ℝ → ℂ} {t : ℝ} {u : Fin (k+1) → ℂ}

theorem lifted_track (hk : k ≠ 0) (h : LiftedStar X A V Y) (ht : t ∈ unit)
    (j : Fin (k+1)) :
    Track k (ratio (X t)) (X t j) ∅ (lifted (A t j) (V t j) (Y t j)) := by
  have ha := lifted_flow h ht j
  refine ⟨ha.cont,ha.start,ha.finish,ha.left,ha.right,
    fun s hs _ => ha.lift.continuousAt (isOpen_Ioo.mem_nhds hs),
    fun s hs _ => ha.deriv s hs,?_,fun s hs _ => ha.nz s hs,ha.int⟩
  intro s hs
  rcases hs.1.eq_or_lt with he|he
  · rw [← he,ha.left,ha.start,zero_pow hk,ratio,zero_div]
  rcases hs.2.eq_or_lt with he'|he'
  · rw [he',ha.right,ha.finish,zero_pow hk,ratio_tip _ j,sub_self,div_zero]
  exact ha.sheet s ⟨he,he'⟩

def Recovered (u : Fin (k+1) → ℂ) (a : Arm) :=
  poly Finset.univ u 0 * eta a = -a.eval (test k (poly Finset.univ u))

theorem recovered_physical (hk : 2 ≤ k) (h : LiftedStar X A V Y) (ht : t ∈ unit)
    (j : Fin (k+1)) (hi : HasEta (A t j)) : Recovered (X t) (A t j) := by
  have ha := lifted_track (by omega) h ht j
  have he (s) (hs : s ∈ core) : (arm ha).weight s = (A t j).weight s := by
    simp only [arm,lifted,ite_eq_left hs,h.weight _ ht _ _ hs]
  have hi' : HasEta (arm ha) := by
    apply hi.congr_fun _ measurableSet_Ioo
    intro s hs
    dsimp only
    rw [he s hs]; rfl
  have hx : eta (A t j) = eta (arm ha) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [he s hs]; rfl
  have hv (F : ℂ → ℂ) : (A t j).eval F = (arm ha).eval F := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [he s hs]; rfl
  rw [Recovered,hx,hv]
  exact eta_moment hk Set.finite_empty ha hi'

theorem recover_relation (hu : ∀ j, u j ≠ 0)
    {B : Fin (m+1) → Arm} {f : (Fin (m+1) → ℂ) →L[ℂ] ℂ}
    (h : ∀ i, Recovered u (B i)) (hl : Vanishes B f) :
    f (fun i => eta (B i))=0 := by
  let P := poly Finset.univ u
  obtain ⟨r,hr⟩ := arm_radius B
  have hh : f (fun i => (B i).eval (test k P))=0 :=
    holomorphic_tests (R := r+1) hl (by simp) hr (test_entire (poly_entire u)).differentiableOn
  have hn : P 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hu i).symm
  apply mul_left_cancel₀ hn
  rw [mul_zero,← smul_eq_mul,← map_smul]
  have he : P 0 • (fun i => eta (B i)) = -(fun i => (B i).eval (test k P)) :=
    funext fun i => h i
  rw [he,map_neg,hh,neg_zero]

end Broken
end HeunSpectralTrees.LowContact.Motion
