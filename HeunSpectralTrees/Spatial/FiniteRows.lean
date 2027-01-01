module

public import HeunSpectralTrees.Spatial.Cover
public import HeunSpectralTrees.Spatial.Cutoffs
public import HeunSpectralTrees.Spatial.CheckRow

@[expose] public section

/-! # Soundness of the exact finite row certificate -/

namespace HeunSpectralTrees.Spatial

noncomputable section

variable {k : ℕ} {d target : ℤ} {p : Parameters} {z : Certificate}

theorem within_real (h : p.within k d target) (hp : p.ok) (hk : 5 ≤ k) :
    p.e/(p.s:ℝ) = d/(2000:ℝ) ∧
    angularUpper k ≤ p.A/(p.s:ℝ) ∧
    p.A/(p.s:ℝ)*(p.U/(p.s:ℝ))+p.V/(p.s:ℝ)+shift k ≤ 4*(target/(40000000000:ℝ)) := by
  have hs := (Parameters.props hp).1
  have hk' : (0:ℝ) < k := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 5) hk)
  simp only [Parameters.within, decide_eq_true_eq] at h
  obtain ⟨he,hA,hV⟩ := h
  constructor
  · rw [div_eq_div_iff hs.ne' (by norm_num),mul_comm]
    exact_mod_cast he
  constructor
  · unfold angularUpper
    dsimp only
    rw [div_le_div_iff₀ (by positivity) hs, mul_comm (p.A:ℝ)]
    exact_mod_cast hA
  · have h₁ : (10:ℝ)^10*((p.A*p.U + p.V*p.s : ℝ)*(1000*(k:ℝ)^3) + 3691*(p.s:ℝ)^2) ≤
        target*(1000*(k:ℝ)^3)*(p.s:ℝ)^2 := by exact_mod_cast hV
    unfold shift
    field_simp
    linarith only [h₁]

theorem Certificate.row_sound (hk : 5 ≤ k) (h : z.row k d target) :
    CutBound k (d/(2000:ℝ)) (angularUpper k) (target/(40000000000:ℝ)) := by
  simp only [Certificate.row, Bool.and_eq_true] at h
  have h₀ := h.1
  simp only [Certificate.ok, Bool.and_eq_true] at h₀
  have hp := h₀.1.1
  obtain ⟨he,hA,hV⟩ := within_real h.2 hp hk
  obtain ⟨hs,he₀,hu,hg,ha,hv⟩ := Parameters.props hp
  rw [← he]
  refine CutBound.mono ?_ (div_nonneg he₀ hs.le) hA
  exact of_envelope (div_nonneg he₀ hs.le) (div_nonneg (hg.trans ha) hs.le)
    (div_pos hu hs) (div_nonneg hv hs.le) hV (fun _ hw => Certificate.bound hk h.1 hw)

end
end HeunSpectralTrees.Spatial
