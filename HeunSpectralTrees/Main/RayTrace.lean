module

public import HeunSpectralTrees.Main.RayTransverse
public import HeunSpectralTrees.Main.RayJump
public import HeunSpectralTrees.Main.RayFTC
import Mathlib.Tactic.Ring

/-! # The jump and differential law of traces on every open ray -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex
open scoped Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {a σ : ℝ}
variable {γ : ℝ → ℂ} {F D W V G : ℂ → ℂ} {L R : ℂ}

theorem BankChart.normal (h : BankChart F D γ a W V G L R) (hc : Continuous γ) (hs : σ ≠ 0) :
    Tendsto (fun ε => F (perpendicular γ a σ ε)) (𝓝[>] 0) (𝓝 (bankValue F γ a σ)) := by
  have hv := right_ne_zero_of_mul (h.line.self_of_nhds.2.1.trans_ne one_ne_zero)
  exact h.transverse hc (perpendicular_deriv γ a σ) (by simp [perpendicular]) (by
    rw [mul_div_cancel_right₀ _ hv]
    simpa using mul_self_pos.mpr hs)

theorem BankChart.trace_derivative (h : BankChart F D γ a W V G L R)
    (hc : Continuous γ) (hd : DifferentiableAt ℝ γ a) (hs : σ ≠ 0) :
    HasDerivAt (bankTrace F γ σ) (deriv γ a ^ 2 * D (γ a)) a := by
  have hg := (h.regular.self_of_nhds.2.2.comp a hd.hasDerivAt).add_const
    (if 0 < σ then L else R)
  rw [h.line.self_of_nhds.2.2,show deriv γ a * D (γ a) * deriv γ a =
    deriv γ a ^ 2 * D (γ a) by ring] at hg
  exact hg.congr_of_eventuallyEq (h.local_trace hc hs)

theorem weighted_jump (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hinj : Function.Injective Γ) (c : ι → ℂ) (ha : 0 < a) (i : ι) :
    let F := weightedField Γ c
    Tendsto (fun ε => deriv (Γ i) a * (F (perpendicular (Γ i) a 1 ε) -
      F (perpendicular (Γ i) a (-1) ε))) (𝓝[>] 0) (𝓝 ((-2*I)*(π:ℂ)*c i)) := by
  classical
  intro F
  let p := perpendicular (Γ i) a 1
  let q := perpendicular (Γ i) a (-1)
  have hp : Tendsto p (𝓝[>] 0) (𝓝 (Γ i a)) := by
    have h := (perpendicular_deriv (Γ i) a 1).continuousAt.continuousWithinAt (s := Ioi 0)
    exact (show p 0 = Γ i a by simp [p,perpendicular]) ▸ h
  have hq' : Tendsto q (𝓝[>] 0) (𝓝 (Γ i a)) := by
    have h := (perpendicular_deriv (Γ i) a (-1)).continuousAt.continuousWithinAt (s := Ioi 0)
    exact (show q 0 = Γ i a by simp [q,perpendicular]) ▸ h
  have h (j : ι) : Tendsto (fun ε => deriv (Γ i) a *
      (rayField (Γ j) (p ε) - rayField (Γ j) (q ε)))
      (𝓝[>] 0) (𝓝 (if i = j then (-2*I)*(π:ℂ) else 0)) := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      refine (normal_jump (hγ i) hk hd hQ hm hq ha).congr' (Eventually.of_forall fun ε => ?_)
      dsimp only
      rw [show p ε = leftPoint (Γ i) a ε by unfold p leftPoint perpendicular; simp; ring,
        show q ε = rightPoint (Γ i) a ε by unfold q rightPoint perpendicular; simp; ring]
    rw [ite_eq_right he]
    have hx := avoids_other_ray (hγ i) (hγ j) hk hd hm ha (hinj.ne he)
    have hc : ContinuousAt (rayField (Γ j)) (Γ i a) := by
      rw [rayField_eq]
      exact (Selection.rayMoment_derivative (hγ j) hk hd hQ hm hx).2.continuousAt.neg
    have ht := ((hc.tendsto.comp hp).sub (hc.tendsto.comp hq')).const_mul (deriv (Γ i) a)
    rw [sub_self,mul_zero] at ht
    exact ht
  have ht := tendsto_finsetSum Finset.univ (fun j _ => (h j).mul_const (c j))
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at ht
  refine ht.congr' (Eventually.of_forall fun ε => ?_)
  unfold F weightedField p q
  dsimp only
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem bank_jump (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ))
    (hinj : Function.Injective Γ) (c : ι → ℂ) (ha : 0 < a) (i : ι) :
    let F := weightedField Γ c
    bankTrace F (Γ i) 1 a - bankTrace F (Γ i) (-1) a = (-2*I)*(π:ℂ)*c i := by
  intro F
  obtain ⟨W,V,G,L,R,h⟩ := bank_chart hγ hk hd hQ hm hq hξ c ha i
  unfold bankTrace
  rw [←mul_sub]
  exact tendsto_nhds_unique (((h.normal (hγ i).2.1 one_ne_zero).sub
    (h.normal (hγ i).2.1 (neg_ne_zero.mpr one_ne_zero))).const_mul (deriv (Γ i) a))
    (weighted_jump hγ hk hd hQ hm hq hinj c ha i)

end HeunSpectralTrees.Energy
