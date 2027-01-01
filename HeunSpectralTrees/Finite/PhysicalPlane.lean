module

public import HeunSpectralTrees.Finite.PhysicalUnivalent
public import HeunSpectralTrees.Finite.PhysicalDecay
public import HeunSpectralTrees.LowContact.StripFormula

@[expose] public section

/-! # From local end models to plane charts -/

namespace HeunSpectralTrees.Finite.OpenHalf

open High.Strip LowContact.Hull Set Filter Topology MeasureTheory Real

noncomputable section

variable {k : ℕ} {T : ℂ} {V Ω : Set ℂ} {A : ℂ → ℂ}

theorem far (h : OpenHalf k T V A Ω) (M : ℝ) :
    ∃ R : ℝ, ∀ w ∈ closure V, R < w.re → M < ‖A w‖ := by
  obtain ⟨G,hG,he⟩ := h.ends.cylinder
  have ht := exp_limit (closure V \ {0})
  have hg : Tendsto (fun w => ‖G (Complex.exp (-w))‖)
      (endOf (closure V \ {0}) atTop) (𝓝 0) := by
    have hg := (hG.1.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)).norm
    rw [hG.2.1,norm_zero] at hg
    exact hg
  let N : ℝ := |M|+1
  have hn : 0 < N := by unfold N; positivity
  have hb : ∀ᶠ w in endOf (closure V \ {0}) atTop, M < ‖A w‖ := by
    filter_upwards [he,ht.eventually hG.near,hg.eventually (gt_mem_nhds (inv_pos.mpr hn))]
      with w hw hw' hw''
    rw [hw,norm_inv]
    have hmn : M ≤ N := (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)
    exact hmn.trans_lt ((lt_inv_comm₀ hn (norm_pos_iff.mpr hw')).mpr hw'')
  obtain ⟨R,hR⟩ := eventually_atTop.mp (along_iff.mp hb)
  refine ⟨max R 0,fun w hw hw' => hR _ ((le_max_left _ _).trans hw'.le) _ rfl ⟨hw,?_⟩⟩
  intro e
  rw [show w = 0 from e,Complex.zero_re] at hw'
  exact (le_max_right _ _).not_gt hw'

theorem plane (h : OpenHalf k T V A Ω) (ho : IsOpen V) : PlaneChart V A :=
  ⟨h.reg,h.closed,fun _ ha _ hz hne e => hne (h.inj hz (subset_closure ha) e),
    fun _ hw => derivative_of_inj ho h.reg (h.inj.mono subset_closure) hw,h.far⟩

end
end HeunSpectralTrees.Finite.OpenHalf
