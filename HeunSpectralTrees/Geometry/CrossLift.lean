module

public import HeunSpectralTrees.Geometry.HalfPlane
public import HeunSpectralTrees.Geometry.AngularLimit
import Mathlib.Tactic.Linarith

/-! # An angle of the secant between two distinct rays -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology Real

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ δ : ℝ → ℂ}

def CrossLift (γ δ : ℝ → ℂ) (B : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn B {x | 0 < x.1 + x.2} ∧
  ∀ r s, 0 < r + s → unitDirection (γ r - δ s) = phase (B (r,s))

theorem IsShortestRay.cross_lift (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hne : γ ≠ δ) : ∃ B, CrossLift γ δ B := by
  let U := {x : ℝ × ℝ | 0 < x.1 + x.2}
  have hc : Convex ℝ U := by
    intro x hx y hy a b ha hb hsum
    change 0 < x.1 + x.2 at hx
    change 0 < y.1 + y.2 at hy
    change 0 < a*x.1 + b*y.1 + (a*x.2 + b*y.2)
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul,zero_add,zero_add,show b = 1 by linarith,one_mul,one_mul]
      exact hy
    · linarith [mul_pos h hx,mul_nonneg hb hy.le]
  have h₀ : ∀ x ∈ U, γ x.1 - δ x.2 ≠ 0 := by
    intro x h
    change 0 < x.1 + x.2 at h
    apply sub_ne_zero.mpr
    rcases le_or_gt x.1 0 with h₁|h₁
    · rw [hγ.1 _ h₁]
      exact (hδ.regular hk hd hm (show 0 < x.2 by linarith)).1.symm
    rcases le_or_gt x.2 0 with h₂|h₂
    · rw [hδ.1 _ h₂]
      exact (hγ.regular hk hd hm h₁).1
    exact fun he => hne (hγ.eq_of_meeting hδ hk hd hm h₁ h₂ he)
  obtain ⟨B,hb,he⟩ := phase_lift hc
    (isOpen_lt continuous_const (continuous_fst.add continuous_snd))
    ⟨(1,0),by change (0:ℝ) < 1+0; norm_num⟩
    ((hγ.2.1.comp continuous_fst).sub (hδ.2.1.comp continuous_snd)).continuousOn h₀
  exact ⟨B,hb,fun r s h => he (r,s) h⟩

theorem CrossLift.width {B : ℝ × ℝ → ℝ} (hb : CrossLift γ δ B)
    {s : ℝ} (hs : 0 < s) {a : ℂ}
    (h₁ : ∀ r ∈ Icc 0 s, 0 < (a * (γ s - δ r)).re)
    (h₂ : ∀ r ∈ Icc 0 s, 0 < (a * (γ r - δ s)).re)
    (hγ : Continuous γ) (hδ : Continuous δ) :
    |B (s,0) - B (0,s)| < π := by
  let U := (fun r => (s,r)) '' Icc 0 s ∪ (fun r => (r,s)) '' Icc 0 s
  have hc : IsPreconnected U := by
    have hp := right_mem_Icc.mpr hs.le
    exact IsPreconnected.union (s,s) ⟨s,hp,rfl⟩ ⟨s,hp,rfl⟩
      (isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn)
      (isPreconnected_Icc.image _ (continuous_id.prodMk continuous_const).continuousOn)
  have hU : U ⊆ {x : ℝ × ℝ | 0 < x.1 + x.2} := by
    rintro _ (⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩)
    · exact add_pos_of_pos_of_nonneg hs hr.1
    · exact add_pos_of_nonneg_of_pos hr.1 hs
  refine halfPlane_turn hc
    ((hγ.comp continuous_fst).sub (hδ.comp continuous_snd)).continuousOn (hb.1.mono hU)
    (fun x hx => hb.2 _ _ (hU hx)) (a := a) ?_
    (Or.inl ⟨0,left_mem_Icc.mpr hs.le,rfl⟩)
    (Or.inr ⟨0,left_mem_Icc.mpr hs.le,rfl⟩)
  rintro _ (⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩)
  · exact h₁ r hr
  · exact h₂ r hr

end HeunSpectralTrees.Geometry
