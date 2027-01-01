module

public import HeunSpectralTrees.Finite.HighSeamEnds

@[expose] public section

/-! # Boundedness and nonvanishing of the pullback from its strip representation -/

namespace HeunSpectralTrees.Finite.High

open Velocity Real Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {e : Equiv.Perm (Fin (k+1))} {G : ℝ → ℝ → ℂ}

theorem turn_reduce (hp : ∀ t, Function.Periodic (G t) (2*π)) (t y : ℝ) :
    ∃ z ∈ Ico 0 (2*π), G t z = G t y := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico turn_pos y 0
  rw [zero_add] at hm
  exact ⟨_,hm,(hp t).sub_zsmul_eq m⟩

theorem EndValues.bounded {L : Filter ℝ} {c : ℂ} (h : EndValues G L c) :
    ∀ᶠ t in L, ∀ y ∈ Ico 0 (2*π), ‖G t y‖ ≤ ‖c‖+1 := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 one_pos] with t ht y hy
  have hw : y/(2*π) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hy.1 turn_pos.le,(div_le_one turn_pos).mpr hy.2.le⟩
  have he := ht _ hw
  rw [mul_div_cancel₀ _ turn_pos.ne',dist_comm,dist_eq_norm] at he
  have hu := (norm_sub_norm_le _ _).trans he.le
  rw [norm_mul,phaseFactor_norm,mul_one] at hu
  linarith

theorem field_bound (hp : ∀ t, Function.Periodic (G t) (2*π))
    (hc : Continuous (Function.uncurry G)) {a b : ℂ}
    (h₀ : EndValues G atBot a) (h₁ : EndValues G atTop b) :
    ∃ M : ℝ, ∀ t y, ‖G t y‖ ≤ M := by
  obtain ⟨A,hA⟩ := eventually_atBot.1 h₀.bounded
  obtain ⟨B,hB⟩ := eventually_atTop.1 h₁.bounded
  have hK : IsCompact (Icc A B ×ˢ Icc 0 (2*π)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C (max (‖a‖+1) (‖b‖+1)),?_⟩
  intro t y
  obtain ⟨z,hz,he⟩ := turn_reduce hp t y
  rw [← he]
  rcases le_total t A with h|h
  · exact (hA t h z hz).trans (le_max_of_le_right (le_max_left _ _))
  rcases le_total B t with h'|h'
  · exact (hB t h' z hz).trans (le_max_of_le_right (le_max_right _ _))
  exact (hC (t,z) ⟨⟨h,h'⟩,Ico_subset_Icc_self hz⟩).trans (le_max_left _ _)

theorem sector_turn (x : Sectors k) (e : Equiv.Perm (Fin (k+1))) (t : ℝ)
    {y : ℝ} (hy : y ∈ Ico 0 (2*π)) :
    ∃ i : Fin (k+1), ∃ φ ∈ Icc (0:ℝ) (2*π/k), theta x e i φ t = y := by
  obtain ⟨i,hi⟩ := cover (w := lengths x e t) (z := y) (by rw [lengths_sum]; exact hy)
  rcases hi.1.eq_or_lt with he|he
  · refine ⟨i,0,left_mem_Icc.mpr (by positivity),?_⟩
    simp [theta,position,he]
  obtain ⟨φ,hφ,hh⟩ := inside_angle x e t i ⟨he,hi.2⟩
  exact ⟨i,φ,Ioo_subset_Icc_self hφ,hh⟩

def StripNonzero (f : StripField k) := ∀ j, ∀ s > 0, ∀ φ ∈ Icc (0:ℝ) (2*π/k), f j s φ ≠ 0

theorem SectorMap.nonzero {a : ℂ} {f : StripField k} (h : SectorMap x e a f G)
    (ha : a ≠ 0) (hf : StripNonzero f) (t y : ℝ) : G t y ≠ 0 := by
  obtain ⟨z,hz,he⟩ := turn_reduce h.periodic t y
  obtain ⟨i,φ,hφ,rfl⟩ := sector_turn x e t hz
  rw [← he,h.value _ _ _ hφ]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos t).ne') ha)
    (hf _ _ (x.hs t) _ hφ)

end
end HeunSpectralTrees.Finite.High
