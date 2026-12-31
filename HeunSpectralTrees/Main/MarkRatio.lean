module

public import HeunSpectralTrees.Main.MarkVariation
public import HeunSpectralTrees.Main.RayUniform
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Extending the marked ratio by differentiating the action germs -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Energy Set Filter Topology Complex
open scoped Real
variable {k : ℕ} {p : Marked k} {γ δ ε : ℝ → ℂ}

def momentBranch (f : Marked k → ℂ) (q : Marked k) : ℂ :=
  (k:ℂ) * fderiv ℂ f q (0,1)

def ratioBranch (f g h : Marked k → ℂ) (q : Marked k) : ℂ :=
  (momentBranch h q - momentBranch f q) / (momentBranch g q - momentBranch f q)

theorem FirstVariation.moment {f : Marked k → ℂ} (hd : FirstVariation p γ f) (hk : 0 < k) :
    momentBranch f p = rayMoment γ p.2 := by
  rw [momentBranch,hd]
  simp only [one_mul,Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero,
    ← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne' : (k:ℂ) ≠ 0)]

theorem analytic_momentBranch {f : Marked k → ℂ} (ha : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (momentBranch f) p :=
  analyticAt_const.mul
    (((ContinuousLinearMap.apply ℂ ℂ ((0,1):Marked k)).analyticAt _).comp
      (f := fderiv ℂ f) ha.fderiv)

def LongTriple (k : ℕ) (t : ℂ) (γ δ ε : ℝ → ℂ) : Prop :=
  ∃ a b d, Starts γ t a ∧ Starts δ t b ∧ Starts ε t d ∧
    a < b ∧ b < d ∧ d < a + 2*π ∧ 2*(π/k) < coneExponent k * (b-a)

theorem LongTriple.distinct {t : ℂ} (h : LongTriple k t γ δ ε) :
    γ ≠ δ ∧ δ ≠ ε ∧ γ ≠ ε := by
  obtain ⟨_,_,_,ha,hb,hc,_,_,_,_⟩ := h
  exact ⟨rays_ne ha hb ⟨by linarith,by linarith⟩,rays_ne hb hc ⟨by linarith,by linarith⟩,
    rays_ne ha hc ⟨by linarith,by linarith⟩⟩

theorem LongTriple.rotate {s t : ℂ} {θ : ℝ} {γ' δ' ε' : ℝ → ℂ}
    (ha : ∀ a, Starts γ s a ↔ Starts γ' t (a+θ))
    (hb : ∀ b, Starts δ s b ↔ Starts δ' t (b+θ))
    (hc : ∀ d, Starts ε s d ↔ Starts ε' t (d+θ)) :
    LongTriple k s γ δ ε ↔ LongTriple k t γ' δ' ε' := by
  constructor
  · rintro ⟨a,b,d,h₁,h₂,h₃,hab,hbd,hda,h⟩
    refine ⟨_,_,_,(ha _).mp h₁,(hb _).mp h₂,(hc _).mp h₃,by linarith,by linarith,by linarith,?_⟩
    simpa only [add_sub_add_right_eq_sub] using h
  · rintro ⟨a,b,d,h₁,h₂,h₃,hab,hbd,hda,h⟩
    refine ⟨a-θ,b-θ,d-θ,(ha _).mpr ?_,(hb _).mpr ?_,(hc _).mpr ?_,
      by linarith,by linarith,by linarith,?_⟩
    · simpa only [sub_add_cancel] using h₁
    · simpa only [sub_add_cancel] using h₂
    · simpa only [sub_add_cancel] using h₃
    · rw [show b-θ-(a-θ) = b-a by ring];exact h

theorem analytic_ratio {f g h : Marked k → ℂ}
    (hk : 1 < k) (hr : RegularMark p) (hγ : RayAt p γ) (hδ : RayAt p δ)
    (hne : γ ≠ δ) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (hh : AnalyticAt ℂ h p)
    (h₁ : FirstVariation p γ f) (h₂ : FirstVariation p δ g) :
    AnalyticAt ℂ (ratioBranch f g h) p := by
  have hn := distinct_rayMoment hγ hδ hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial _) hr.1 hr.2 hne
  refine ((analytic_momentBranch hh).sub (analytic_momentBranch hf)).div
    ((analytic_momentBranch hg).sub (analytic_momentBranch hf)) ?_
  change momentBranch g p - momentBranch f p ≠ 0
  rw [h₂.moment (by omega),h₁.moment (by omega)]
  exact sub_ne_zero.mpr hn.symm

end HeunSpectralTrees.Transfer
