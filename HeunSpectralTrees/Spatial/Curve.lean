module

public import HeunSpectralTrees.Spatial.Bernstein
public import HeunSpectralTrees.Spatial.Separation

/-! # Bernstein certificate for the three simultaneous tail estimates -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Spatial

/-- The scale s is shared by the two endpoints D, E of d, the four
coefficients a,b,c,f of the cubic, and the parameters A,U,g,V. -/
def curveCheck (s A U g V D E a b c f : ℤ) : Bool :=
  let m := D^2 + 2*D*E
  let n := 2*D*E + E^2
  let K := 2000*A - 2325*s
  let l := A*s - g*D
  let r := A*s - g*E
  decide (s^2*a ≤ U*D^2 ∧ s^2*b ≤ U*m ∧ s^2*c ≤ U*n ∧ s^2*f ≤ U*E^2 ∧
    1000*A*s^2*a ≤ 1000*(A-g)*U*D^2 + K*U*s*D ∧
    1000*A*s^2*b ≤ 1000*(A-g)*U*m + K*U*s*(2*D+E) ∧
    1000*A*s^2*c ≤ 1000*(A-g)*U*n + K*U*s*(D+2*E) ∧
    1000*A*s^2*f ≤ 1000*(A-g)*U*E^2 + K*U*s*E ∧
    l*a ≤ V*D^2 ∧ l*b+r*a ≤ V*D^2+V*m ∧ l*c+r*b ≤ V*m+V*n ∧
    l*f+r*c ≤ V*n+V*E^2 ∧ r*f ≤ V*E^2)

theorem raw_curve (s A U g V D E a b c f : ℤ) (h : curveCheck s A U g V D E a b c f)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v=1) :
    let d := lin D E u v
    let F := cube a b c f u v
    (s:ℝ)^2*F ≤ U*d^2 ∧
    1000*A*(s:ℝ)^2*F ≤ 1000*((A:ℝ)-g)*U*d^2 + (2000*(A:ℝ)-2325*s)*U*s*d ∧
    ((A:ℝ)*s-g*d)*F ≤ V*d^2 := by
  simp only [curveCheck, decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ := h
  dsimp only
  rw [lin_sq_cube hw, lin_sub hw, lin_mul_cube, lin_cube hw]
  constructor
  · rw [scale_cube, scale_cube]
    apply cube_mono hu hv
    all_goals exact_mod_cast (by assumption)
  constructor
  · rw [scale_cube, scale_cube, scale_cube, add_cube]
    apply cube_mono hu hv
    all_goals exact_mod_cast (by assumption)
  · rw [scale_cube, cube_quart hw]
    apply quart_mono hu hv
    all_goals exact_mod_cast (by assumption)

theorem scale_envelope {A U g V d F s : ℝ} (hs : 0 < s)
    (h₁ : s^2*F ≤ U*d^2)
    (h₂ : 1000*A*s^2*F ≤ 1000*(A-g)*U*d^2 + (2000*A-2325*s)*U*s*d)
    (h₃ : (A*s-g*d)*F ≤ V*d^2) :
    Envelope (A/s) (U/s) (g/s) (V/s) (d/s) (F/s) := by
  constructor
  · field_simp
    linarith only [h₁]
  · unfold pairBound
    field_simp
    linarith only [h₂]
  · field_simp
    linarith only [h₃]

theorem curve_sound (s A U g V D E a b c f : ℤ) (hs : 0 < (s:ℝ))
    (h : curveCheck s A U g V D E a b c f)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v=1) :
    Envelope (A/(s:ℝ)) (U/(s:ℝ)) (g/(s:ℝ)) (V/(s:ℝ))
      (lin D E u v / s) (cube a b c f u v / s) := by
  obtain ⟨h₁,h₂,h₃⟩ := raw_curve s A U g V D E a b c f h hu hv hw
  exact scale_envelope hs h₁ h₂ h₃

end HeunSpectralTrees.Spatial
