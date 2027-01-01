module

public import HeunSpectralTrees.Finite.HighDeficit

@[expose] public section

/-! # The additive constant of the common logarithmic coordinate -/

namespace HeunSpectralTrees.Finite.High.Sectors

open Real Filter Topology Set

noncomputable section

variable {k : ℕ} (x : Sectors k)

def offset (t : ℝ) := t-log (x.s t)/P k
def correction (t : ℝ) := x.s t^k*x.K/(P k*(k:ℝ))
def shift := ⨅ t, x.offset t

include x in
theorem pmax_pos : 0 < P k := (x.hp 0).trans_le (x.p_le 0)

theorem doffset (t : ℝ) :
    HasDerivAt x.offset ((P k-x.p t)/P k) t := by
  have hd : HasDerivAt x.s (x.s t*x.p t) t := x.ds t
  convert (hasDerivAt_id' t).fun_sub ((hd.log (x.hs t).ne').div_const (P k)) using 1
  · rfl
  have := x.hs t
  have := x.pmax_pos
  field_simp

theorem dcorrection (t : ℝ) :
    HasDerivAt x.correction (x.s t^k*x.K*x.p t/P k) t := by
  have hd : HasDerivAt x.s (x.s t*x.p t) t := x.ds t
  convert (((hd.pow k).mul_const x.K).div_const (P k*(k:ℝ))) using 1
  · rfl
  have := x.hkR
  have := x.pmax_pos
  field_simp
  have he : x.s t^(k-1)*x.s t = x.s t^k := by
    rw [← pow_succ,Nat.sub_add_cancel x.hk0]
  linear_combination -x.K*x.p t * he

theorem offset_mono : Monotone x.offset :=
  monotone_of_hasDerivAt_nonneg x.doffset fun t =>
    div_nonneg (sub_nonneg.mpr (x.p_le t)) x.pmax_pos.le

theorem corrected_anti : Antitone (fun t => x.offset t-x.correction t) :=
  antitone_of_hasDerivAt_nonpos (fun t => (x.doffset t).fun_sub (x.dcorrection t))
    (fun t => sub_nonpos.mpr (div_le_div_of_nonneg_right (x.deficit t) x.pmax_pos.le))

theorem offset_bdd : BddBelow (range x.offset) := by
  have hn (t : ℝ) : 0 ≤ x.correction t :=
    div_nonneg (mul_nonneg (pow_pos (x.hs t) _).le x.K_pos.le)
      (mul_pos x.pmax_pos x.hkR).le
  refine ⟨x.offset 0-x.correction 0, ?_⟩
  rintro _ ⟨t,rfl⟩
  rcases le_total t 0 with h | h
  · exact (x.corrected_anti h).trans (sub_le_self _ (hn t))
  · exact (sub_le_self _ (hn 0)).trans (x.offset_mono h)

theorem offset_bot : Tendsto x.offset atBot (𝓝 x.shift) :=
  tendsto_atBot_ciInf x.offset_mono x.offset_bdd

theorem offset_error (t : ℝ) : 0 ≤ x.offset t-x.shift ∧
    x.offset t-x.shift ≤ x.correction t := by
  have hm : Tendsto x.correction atBot (𝓝 0) := by
    unfold correction
    simpa [x.hk0.ne'] using
      (((x.sBot.pow k).mul_const x.K).div_const (P k*(k:ℝ)))
  constructor
  · exact sub_nonneg.mpr (ciInf_le x.offset_bdd t)
  have he : x.offset t-x.correction t ≤ x.shift-0 :=
    ge_of_tendsto (x.offset_bot.sub hm) ((eventually_le_atBot t).mono
      fun y hy => x.corrected_anti hy)
  linarith

end
end HeunSpectralTrees.Finite.High.Sectors
