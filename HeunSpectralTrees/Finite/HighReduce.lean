module

public import HeunSpectralTrees.Finite.HighAlgebra

@[expose] public section

/-! # The two square completions in the higher-order argument -/

namespace HeunSpectralTrees.Finite.High

noncomputable section

def mixed (b W : ℝ) := C*b*W/2
def r₀ (b F V W Y : ℝ) := (mixed b W*V + quad b F*V^2)/Y
def r₁ (b F V W Y R L : ℝ) := L + (J*R/Y)*(mixed b W + 2*quad b F*V)
def spatialDenom (R ρ d G : ℝ) := B + J*R^2*(1-ρ/2) + d*G/2

theorem spatialDenom_bounds {R ρ d G ν : ℝ}
    (hρ : ρ ≤ 1) (hd : 0 ≤ d) (hG : 0 ≤ G) (hν : ν ≤ 1) :
    0 < spatialDenom R ρ d G ∧ spatialDenom R ρ d G ≤ denom R ρ d G ν := by
  have hdG := mul_nonneg hd hG
  have hJ : 0 ≤ J*R^2 := mul_nonneg (by unfold J; norm_num) (sq_nonneg _)
  have hg : 0 ≤ 1-ρ/2 := by linarith
  have hrest : 0 ≤ 2-3/2*ν-1/2 := by linarith
  unfold spatialDenom denom
  constructor
  · have hB : 0 < B := by unfold B; norm_num
    linarith [mul_nonneg hJ hg]
  · linarith [mul_nonneg hdG hrest]

theorem first_square {X W W' Y Z F b s : ℝ}
    (hW : W ≤ W') (hZ : 0 < Z) (hY : Z ≤ Y)
    (hF : 0 ≤ F) (hb : 0 ≤ b) (hX : 0 ≤ X) :
    (W+C*F*b*X)*s-Y*s^2 ≤ W^2/(4*Z)+F*r₀ b F X W' Y := by
  have hY' := hZ.trans_le hY
  have hC : 0 ≤ C := by unfold C; norm_num
  calc
    _ ≤ (W+C*F*b*X)^2/(4*Y) := upper_square _ _ _ hY'
    _ = W^2/(4*Y)+F*r₀ b F X W Y := by
      unfold r₀ mixed quad
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add
      · exact div_le_div_of_nonneg_left (sq_nonneg W) (by positivity)
          (mul_le_mul_of_nonneg_left hY (by norm_num))
      · apply mul_le_mul_of_nonneg_left _ hF
        apply div_le_div_of_nonneg_right _ hY'.le
        exact add_le_add_left
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (mul_nonneg hC hb))
              (by norm_num)) hX) _

theorem second_square {T L d R Y b F V W : ℝ}
    (hY : 0 < Y) (hr : (J*R)^2*quad b F/Y < d) :
    L*T-d*T^2 + r₀ b F (V+J*R*T) W Y ≤
      r₀ b F V W Y + (r₁ b F V W Y R L)^2/(4*(d-(J*R)^2*quad b F/Y)) := by
  calc
    _ = r₀ b F V W Y + (r₁ b F V W Y R L*T - (d-(J*R)^2*quad b F/Y)*T^2) := by
      unfold r₀ r₁
      field_simp
      ring
    _ ≤ _ := add_le_add_right (upper_square _ _ _ (sub_pos.mpr hr)) _

theorem reduce_integrand {T L d R ρ G ν b F V W W' s : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hρ : ρ ≤ 1) (hd : 33/20 ≤ d) (hG : 0 ≤ G)
    (hν : ν ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 6/5) (hF : 0 ≤ F) (hF' : F ≤ 1)
    (hV : 0 ≤ V) (hW : W ≤ W') :
    let Y := denom R ρ d G ν
    F*(L*T-d*T^2)+(W+C*F*b*(V+J*R*T))*s-Y*s^2 ≤
      W^2/(4*spatialDenom R ρ d G) +
        F*(r₀ b F V W' Y + (r₁ b F V W' Y R L)^2/(4*(d-r₂ R ρ d G ν b F))) := by
  have hY := spatialDenom_bounds (R := R) hρ (show 0 ≤ d by linarith) hG hν
  have hX : 0 ≤ V+J*R*T := by unfold J; positivity
  have h1 := first_square (s := s) hW hY.1 hY.2 hF hb hX
  have hr := r₂_strict (R := R) hρ hd hG hν hb hb' hF'
  have h2 := second_square (T := T) (L := L) (V := V) (W := W') (hY.1.trans_le hY.2) hr
  dsimp only
  unfold r₂
  linarith only [h1, mul_le_mul_of_nonneg_left h2 hF]

end
end HeunSpectralTrees.Finite.High
