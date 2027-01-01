module

public import HeunSpectralTrees.Selection.GlueModelLift

@[expose] public section

/-! # Simple analytic models of the real traces at both ends -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite.High.Strip

theorem cut_simple {g : ℂ → ℂ} {b : ℂ} (hg : Simple g) (hb : b ≠ 0) :
    Simple (fun z ↦ g (b*z)) := by
  have hb' : HasDerivAt (fun z ↦ b*z) b 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0:ℂ)).const_mul b
  have ha : AnalyticAt ℂ g (b*0) := by rw [mul_zero]; exact hg.1
  refine ⟨ha.comp (analyticAt_const.mul analyticAt_id),by simp [hg.2.1],?_⟩
  exact (ha.differentiableAt.hasDerivAt.comp 0 hb').deriv.trans_ne
    (mul_ne_zero (by rw [mul_zero]; exact hg.2.2) hb)

theorem inverse_simple (ha : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0)
    (h₀ : F 0 = 0) (he : ∀ᶠ z in 𝓝 (0:ℂ), G (F z) = z) : Simple G := by
  have h₁ : AnalyticAt ℂ G (F 0) := h₀.symm ▸ hg
  have h₂ := h₁.differentiableAt.hasDerivAt.comp 0 ha.differentiableAt.hasDerivAt
  have h₃ := h₂.unique ((hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq he)
  rw [h₀] at h₃
  exact ⟨hg,by simpa only [h₀] using he.self_of_nhds,left_ne_zero_of_mul (h₃.trans_ne one_ne_zero)⟩

theorem apexPower_eq (k : ℕ) : apexPower k = (stretch k:ℂ) := by
  rw [apexPower,HeunSpectralTrees.Finite.High.P,one_div,inv_div,stretch]

theorem AdjacentPair.real_apex (h : AdjacentPair ξ 0 Γ) (i : Bool) :
    ∃ g : ℂ → ℂ, Simple g ∧
      ∀ᶠ (s : ℝ) in 𝓝[>] (0:ℝ), g ((s:ℂ) ^ apexPower k) = Γ i s := by
  obtain ⟨F,G,ha⟩ := apex_chart h.pos h.mark
  obtain ⟨D,hD⟩ := h.apex_lines ha
  have hg := inverse_simple ha.local_left.self_of_nhds.1 ha.local_right.self_of_nhds.1
    ha.base (ha.local_left.mono fun _ h ↦ h.2.1)
  let b := phase (edgeHeight (apexGap k) i) * D
  have hb : b ≠ 0 := mul_ne_zero (phase_ne _) (fun e ↦ zero_ne_one
    (by simpa only [e,zero_pow (Nat.succ_ne_zero k)] using hD.1))
  refine ⟨_,cut_simple hg hb,?_⟩
  filter_upwards [hD.2 i,self_mem_nhdsWithin] with s hs hs'
  rw [apexPower_eq,← Complex.ofReal_cpow (show 0 < s from hs').le]
  exact hs.2

theorem AdjacentPair.real_cylinder (h : AdjacentPair ξ t Γ) (i : Bool) :
    ∃ g : ℂ → ℂ, Simple g ∧
      ∀ᶠ (s : ℝ) in atTop, (g (Complex.exp (-(s:ℂ))))⁻¹ = Γ i s := by
  have hQ := monic_rootPolynomial ξ
  have hd := natDegree_rootPolynomial ξ
  obtain ⟨R,V,hV,h₀,ha,_,hp⟩ := endMap_local k hQ t
  have he : AnalyticAt ℂ (endMap R) 0 := analyticAt_id.mul ha.cexp
  have hd₀ : deriv (endMap R) 0 ≠ 0 := by
    rw [(hp _ (mem_of_mem_nhds hV)).deriv,h₀,Complex.exp_zero,endFactor_zero k hQ t]
    simp

  let J := he.hasStrictDerivAt.localInverse _ _ _ hd₀
  have he₀ : endMap R 0 = 0 := by simp [endMap]
  have hj : AnalyticAt ℂ J 0 := he₀ ▸ he.analyticAt_localInverse hd₀
  have hl : ∀ᶠ u in 𝓝 0, J (endMap R u) = u := he.hasStrictDerivAt.eventually_left_inverse hd₀
  have hg := inverse_simple he hj he₀ hl
  obtain ⟨hb,_,hr⟩ := (h.ray i).terminal_formula h.pos hd hQ h.mult hV h₀ ha hp
  refine ⟨_,cut_simple hg (inv_ne_zero hb),?_⟩
  filter_upwards [hr,((h.ray i).inverse_limit h.pos hd hQ h.mult).eventually hl] with s hs hs'
  have he' := Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'
  rw [Complex.exp_neg,← Complex.ofReal_exp,← hs,mul_comm _ ((Real.exp s:ℂ)⁻¹),
    inv_mul_cancel_left₀ he',hs',inv_inv]

end HeunSpectralTrees.Selection
