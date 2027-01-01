module

public import HeunSpectralTrees.Finite.HighAlgebra

@[expose] public section

/-! # Scalar domain of the four-variable computation

The input inequalities are those of the pointwise certificate.
The auxiliary variables below are recovered, including the one-sided
bounds used when the interval for t* meets zero.
-/

namespace HeunSpectralTrees.Finite.High

noncomputable section

theorem range_order {k : ℕ} (hk : 5 ≤ k) :
    let P := ((k : ℝ)+1)/k
    let iN := 1/((k : ℝ)+1)
    0 < iN ∧ iN ≤ 1 ∧ P ≤ 6/5 ∧ (1-iN)*P = 1 := by
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  dsimp only
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ hk0]
    linarith
  · field_simp
    ring

theorem recover_bounds {p z D v P iN : ℝ} (hi : 0 < iN) (hi' : iN ≤ 1)
    (hP : P ≤ 6/5) (hpP : (1-iN)*P = 1)
    (hp : 0 < p) (hp' : p ≤ P) (hz : 0 < z) (hz' : z ≤ 1)
    (hD : 0 < D) (hD' : D ≤ 1) (hv : 0 < v) (hv' : v ≤ 1)
    (hρ : 0 ≤ 1-p+p*z) :
    let ρ := 1-p+p*z
    let t := ρ+p*iN
    let R := D*p/t
    let G := R*z
    let F := G*v
    let H := D*ρ/t
    let b := p*(1-z*v)
    ρ ≤ 1 ∧ iN ≤ t ∧ 0 < R ∧ 0 < G ∧ G ≤ D ∧ 0 < F ∧ F ≤ G ∧
      0 ≤ H ∧ H ≤ 1 ∧ 0 ≤ b ∧ b ≤ 6/5 := by
  let ρ := 1-p+p*z
  let t := ρ+p*iN
  have tlo : iN ≤ t := by
    unfold t ρ
    rcases le_total p 1 with h|h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi'), mul_pos hp hz]
    · nlinarith [mul_le_mul_of_nonneg_right h hi.le]
  have ht : 0 < t := hi.trans_le tlo
  have hpt : p*z ≤ t := by
    unfold t ρ
    nlinarith [mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hi')]
  have hρt : ρ ≤ t := le_add_of_nonneg_right (mul_pos hp hi).le
  have hR := div_pos (mul_pos hD hp) ht
  have hG := mul_pos hR hz
  have hGD : D*p/t*z ≤ D := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left hpt hD.le
  have hH : D*ρ/t ≤ D := by
    rw [div_le_iff₀ ht]
    exact mul_le_mul_of_nonneg_left hρt hD.le
  have hu : z*v ≤ 1 := (mul_le_mul_of_nonneg_left hv' hz.le).trans (by simpa using hz')
  refine ⟨?_,tlo,hR,hG,hGD,mul_pos hG hv,?_,div_nonneg (mul_nonneg hD.le hρ) ht.le,
    hH.trans hD',mul_nonneg hp.le (sub_nonneg.mpr hu),?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hz' hp.le]
  · exact mul_le_of_le_one_right hG.le hv'
  · exact (mul_le_of_le_one_right hp.le
      (sub_le_self 1 (mul_pos hz hv).le)).trans (hp'.trans hP)

theorem r₂_domain {k : ℕ} (hk : 5 ≤ k) {p z D v d : ℝ}
    (hp : 0 < p) (hp' : p ≤ ((k : ℝ)+1)/k) (hz : 0 < z) (hz' : z ≤ 1)
    (hD : 0 < D) (hD' : D ≤ 1) (hv : 0 < v) (hv' : v ≤ 1)
    (hρ : 0 ≤ 1-p+p*z) (hd : 33/20 ≤ d) :
    let ρ := 1-p+p*z
    let t := ρ+p*(1/((k : ℝ)+1))
    let R := D*p/t
    let G := R*z
    r₂ R ρ d G v (p*(1-z*v)) (G*v) < d := by
  obtain ⟨hi,hi',hP,hκ⟩ := range_order hk
  obtain ⟨hρ',_,_,hG,hGD,_,hFG,_,_,hb,hb'⟩ :=
    recover_bounds hi hi' hP hκ hp hp' hz hz' hD hD' hv hv' hρ
  exact r₂_strict hρ' hd hG.le hv' hb hb' (hFG.trans (hGD.trans hD'))

end
end HeunSpectralTrees.Finite.High
