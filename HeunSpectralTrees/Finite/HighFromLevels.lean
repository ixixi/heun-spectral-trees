module

public import HeunSpectralTrees.Finite.HighBasic
public import HeunSpectralTrees.Finite.HighLevels
public import HeunSpectralTrees.Finite.HighVirialBound
public import HeunSpectralTrees.Finite.HighConclusion
public import HeunSpectralTrees.Finite.HighConvolution

@[expose] public section

/-! # From angular moment identities to the weighted gap -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {s : ℝ → Profile k} {r : Fin 6} {W : ℝ → ℝ}

namespace Levels

variable (u : Levels s)

theorem reduce (h : Dynamics s) (e : Ends s)
    (hr : (constants r).HasOrder k) (hv : Verified r (constants r).initial)
    (hw : AEStronglyMeasurable W volume)
    (hW : ∀ t, 0 ≤ W t) (hW' : ∀ t, W t ≤ ((s t).datum r hr).W)
    (hiS : Integrable (spatialTerm s r W)) :
    Integrable (basic s r hr u.A u.E W) ∧
    (∫ x, basic s r hr u.A u.E W x) ≤ B*(∫ x, u.E x)+multiplier r+
      (∫ x, spatialTerm s r W x)+∫ x, costDensity s r hr x := by
  have hiE := (u.total h e).1
  have hiB := basic_local h hr u.measurable_A u.measurable_E hw hiE
    u.area_le u.E_nonneg hW hW'
  have hmb : Tendsto (fun x => ‖u.m x‖^2) atBot (𝓝 1) := by simpa using u.mb.norm.pow 2
  exact virial_integral h e hr hv (fun x => (u.area_pos x).le) u.E_nonneg
    u.dA (fun x => mode_deriv (u.dm x)) u.Ab hmb u.At (u.mt.norm.pow 2) u.m_sq
    (fun x => mode_work (s x) (u.E_nonneg x) (u.m_sq x) (u.res_le x))
    hW' hiE hiS hiB (fun x => basic_nonneg s hr u.A u.E (hW x))

theorem gap (h : Dynamics s) (e : Ends s)
    (hr : (constants r).HasOrder k) (hv : Verified r (constants r).initial)
    (hw : AEStronglyMeasurable W volume)
    (hW : ∀ t, 0 ≤ W t) (hW' : ∀ t, W t ≤ ((s t).datum r hr).W)
    (hiS : Integrable (spatialTerm s r W))
    (hs : (∫ x, spatialTerm s r W x) ≤ Spatial.rowPrice r) :
    (∫ x, basic s r hr u.A u.E W x) < target k - 2/100 :=
  gap_of_reduction h e hr hv hs (u.total h e).2 (u.reduce h e hr hv hw hW hW' hiS).2

end Levels

theorem close_of_levels (x : Sectors k) (u : Levels x.mass.profile) {z w : ℂ}
    (hr : (constants r).HasOrder k) (hv : Verified r (constants r).initial)
    (h : ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → ∃ W : ℝ → ℝ,
      AEStronglyMeasurable W volume ∧ (∀ t, 0 ≤ W t) ∧
      (∀ t, W t ≤ ((x.mass.profile t).datum r hr).W) ∧
      Integrable (spatialTerm x.mass.profile r W) ∧
      (∫ t, spatialTerm x.mass.profile r W t) ≤ Spatial.rowPrice r ∧
      error x.hk z w p q ≤ ∫ t, basic x.mass.profile r hr u.A u.E W t) :
    (nominal x.hk).Close z w := by
  intro p q hp hp' hq hq'
  obtain ⟨W,hw,hW,hW',hi,hs,he⟩ := h p q hp hp' hq hq'
  rw [goal_eq]
  exact he.trans_lt (u.gap x.mass.dynamics x.mass.ends hr hv hw hW hW' hi hs)

end
end HeunSpectralTrees.Finite.High
