module

public import HeunSpectralTrees.Geometry.RadialAngles
import Mathlib.Tactic.Linarith

/-! # The circular order at the tip and at infinity agree -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology Real

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ δ : ℝ → ℂ} {a b c d : ℝ}

theorem phase_gap_ne (h : a-b ∈ Ioo 0 (2*π)) : phase a ≠ phase b := by
  intro he
  have hx : phase (a-b) = phase 0 := by
    rw [phase_sub,he,div_self (phase_ne _)]
    simp [phase]
  have heq : a-b = 0 :=
    Circle.exp_injOn_Ico (show 2*π - 0 ≤ 2*π by simp)
      ⟨h.1.le,h.2⟩ ⟨le_rfl,Real.two_pi_pos⟩ (Subtype.ext hx)
  exact h.1.ne heq.symm

private theorem width_limit {F : Filter ℝ} [F.NeBot] {f : ℝ → ℝ} {x : ℝ}
    (hf : Tendsto f F (𝓝 x)) (h : ∀ᶠ s in F, |f s| < π) (hn : phase x ≠ -1) :
    |x| < π := by
  have he : phase x ≠ -phase 0 := by simpa [phase] using hn
  have ht := halfPlane_limit hf (tendsto_const_nhds (x := (0:ℝ))) (by simpa using h) he
  simpa using ht

private theorem cross_gap (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    {B : ℝ × ℝ → ℝ} (h : CrossLift γ δ B)
    {A C : ℝ → ℝ} (ha : ContinuousOn A (Ioi 0)) (hc : ContinuousOn C (Ioi 0))
    (he : ∀ s > 0, unitDirection (γ s-t) = phase (A s))
    (hf : ∀ s > 0, unitDirection (δ s-t) = phase (C s)) :
    ∃ v : ℝ, phase v = -1 ∧ ∀ s > 0, B (s,0)-B (0,s) = A s-C s+v := by
  let g := fun s => B (s,0)-B (0,s)-(A s-C s)
  have hg : ContinuousOn g (Ioi 0) :=
    ((h.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => add_pos_of_pos_of_nonneg hs le_rfl)).sub
    (h.1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => add_pos_of_nonneg_of_pos le_rfl hs))).sub (ha.sub hc)
  have hv : ∀ s ∈ Ioi 0, phase (g s) = -1 := by
    intro s hs
    have h₁ := h.2 s 0 (add_pos_of_pos_of_nonneg hs le_rfl)
    have h₂ := h.2 0 s (add_pos_of_nonneg_of_pos le_rfl hs)
    rw [hγ.1 0 le_rfl,← neg_sub,unitDirection_neg,hf _ hs] at h₂
    rw [hδ.1 0 le_rfl,he _ hs] at h₁
    unfold g
    rw [phase_sub,phase_sub,← h₁,← h₂,div_neg,neg_div,phase_sub,
      div_self (div_ne_zero (phase_ne _) (phase_ne _))]
  refine ⟨g 1,hv _ zero_lt_one,?_⟩
  intro s hs
  have heq := phase_const isPreconnected_Ioi hg hv hs zero_lt_one
  change B (s,0)-B (0,s)-(A s-C s) = g 1 at heq
  linarith

theorem RadialAngles.order (hA : RadialAngles γ t a b) (hC : RadialAngles δ t c d)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (h : a-c ∈ Ioo 0 (2*π)) : b-d ∈ Ioo 0 (2*π) := by
  have he := phase_gap_ne h
  have hn : γ ≠ δ := by
    intro h
    subst δ
    exact he (tendsto_nhds_unique hA.initial hC.initial)
  obtain ⟨B,hB⟩ := hγ.cross_lift hδ hk hd hm hn
  have h₁ := hB.atZero_width hγ hδ (phase_one a) (phase_one c) he hA.initial hC.initial
  have h₂ := hB.atTop_width hγ hδ hk hd hQ hm hn
  have hne : phase b ≠ phase d := by
    rw [hA.terminal hγ hk hd hQ hm,hC.terminal hδ hk hd hQ hm]
    exact fun hu => hn (hγ.eq_of_terminal hδ hk hd hQ hm hu)
  obtain ⟨A,ha,he₁,h₃,h₄⟩ := hA
  obtain ⟨C,hc,he₂,h₅,h₆⟩ := hC
  obtain ⟨v,hv,hs⟩ := cross_gap hγ hδ hB ha hc he₁ he₂
  have hi : |a-c+v| < π := by
    refine width_limit ((h₃.sub h₅).add_const v) ?_ ?_
    · filter_upwards [h₁,self_mem_nhdsWithin] with s hw hq
      exact (hs _ hq) ▸ hw
    · rw [phase_add,hv,mul_neg_one,ne_eq,neg_inj,phase_sub,div_eq_iff (phase_ne _),one_mul]
      exact he
  have hj : |b-d+v| < π := by
    refine width_limit ((h₄.sub h₆).add_const v) ?_ ?_
    · filter_upwards [h₂,eventually_gt_atTop 0] with s hw hq
      exact (hs _ hq) ▸ hw
    · rw [phase_add,hv,mul_neg_one,ne_eq,neg_inj,phase_sub,div_eq_iff (phase_ne _),one_mul]
      exact hne
  have hq : a-c+v+π = a-c := by
    refine phase_inj_of_Ioo ?_ h ?_
    · exact ⟨by linarith [(abs_lt.mp hi).1],by linarith [(abs_lt.mp hi).2]⟩
    · rw [phase_add,phase_add,hv,phase_pi,mul_neg_one,mul_neg_one,neg_neg]
  exact ⟨by linarith [(abs_lt.mp hj).1],by linarith [(abs_lt.mp hj).2]⟩

end HeunSpectralTrees.Geometry
