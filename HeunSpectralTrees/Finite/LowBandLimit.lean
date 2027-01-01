module

public import HeunSpectralTrees.Finite.LowPrimitive

@[expose] public section

/-! # Limits of the primitive and exhaustions of the angular interval -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Filter Topology Complex

noncomputable section

variable {F : ℂ → ℂ} {a b u v : ℝ}

theorem primitive_bot {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (shorePrimitive f) atBot (𝓝 (tipValue f)) := by
  have h : Tendsto (fun t : ℝ => ∫ x in Iic t, f x) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero tendsto_id
  have ht := h.const_add (tipValue f)
  rw [add_zero] at ht
  exact ht.congr fun t => (primitive_Iic hf t).symm

theorem SectorData.tip_interior (d : SectorData F a b) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    tipValue (lineAt F v) = tipValue (lineAt F u) := by
  have hu' := Ioo_subset_Icc_self hu
  have hv' := Ioo_subset_Icc_self hv
  have h := (primitive_bot (d.lines v hv')).sub (primitive_bot (d.lines u hu'))
  have hl := ((d.neg.vertical hu' hv').const_mul I).congr fun x => (d.vertical hu hv x).symm
  rw [mul_zero] at hl
  exact sub_eq_zero.mp (tendsto_nhds_unique h hl)

def sectorGap (a b : ℝ) (n : ℕ) := (b-a)/((n:ℝ)+3)

theorem gap_zero (a b : ℝ) : Tendsto (sectorGap a b) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)

theorem gap_inside (h : a < b) (n : ℕ) :
    a + sectorGap a b n ∈ Ioo a b ∧ b - sectorGap a b n ∈ Ioo a b ∧
      a + sectorGap a b n < b - sectorGap a b n := by
  have hp : 0 < sectorGap a b n := div_pos (sub_pos.mpr h) (by positivity)
  have he : sectorGap a b n ≤ (b-a)/3 :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr h.le) (by norm_num) (by simp)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith⟩

theorem gap_limits (a b : ℝ) :
    Tendsto (fun n => a + sectorGap a b n) atTop (𝓝 a) ∧
    Tendsto (fun n => b - sectorGap a b n) atTop (𝓝 b) := by
  exact ⟨by simpa using (gap_zero a b).const_add a,
    by simpa using (gap_zero a b).const_sub b⟩

theorem SectorData.tip_equal (d : SectorData F a b) (hab : a ≤ b) :
    tipValue (lineAt F b) = tipValue (lineAt F a) := by
  rcases hab.eq_or_lt with rfl|h
  · rfl
  have h₁ := (d.continuous_tip a (left_mem_Icc.mpr h.le)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(gap_limits a b).1,
      Eventually.of_forall fun n => Ioo_subset_Icc_self (gap_inside h n).1⟩)
  have h₂ := (d.continuous_tip b (right_mem_Icc.mpr h.le)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(gap_limits a b).2,
      Eventually.of_forall fun n => Ioo_subset_Icc_self (gap_inside h n).2.1⟩)
  exact tendsto_nhds_unique (h₂.congr
    fun n => d.tip_interior (gap_inside h n).1 (gap_inside h n).2.1) h₁

end
end HeunSpectralTrees.Finite.Low
