module
public import HeunSpectralTrees.Phase.Remainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Interpolation of each of the thirteen tests along a line. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real Complex intervalIntegral

def slope (a x y da dx dy : ℝ) := ∫ t in (0:ℝ)..1, firstOrder a x y da dx dy t

theorem shift_response {x y da dx dy A L : ℝ} (hx : |x| ≤ 3) (hy : |y| ≤ 3)
    (ha : |da| ≤ A) (hdx : |dx| ≤ L) (hdy : |dy| ≤ L) (a r : ℝ) :
    ‖response (a+r*da) (x+r*dx) (y+r*dy) - response a x y - (r:ℂ)*slope a x y da dx dy‖ ≤
      (20*A^2+(16/5)*A*L)*r^2 := by
  have h := kernel_cont a
  have h' := kernel_cont (a+r*da)
  have h₁ : Continuous (firstOrder a x y da dx dy) := by
    unfold firstOrder blend
    fun_prop
  unfold slope
  rw [response_eq,response_eq,← integral_const_mul,
    ← integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
      (Continuous.intervalIntegrable (by fun_prop) ..),
    ← integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
      (Continuous.intervalIntegrable (by fun_prop) ..)]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, 60*A^2*r^2*t^2 + (32/5)*A*L*r^2*t := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · exact Filter.Eventually.of_forall fun t ht =>
          perturb_le hx hy ha hdx hdy ⟨ht.1.le,ht.2⟩ a r
      · exact Continuous.intervalIntegrable (by fun_prop) ..
    _ = _ := by
      rw [integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
        (Continuous.intervalIntegrable (by fun_prop) ..),
        integral_const_mul,integral_pow,integral_const_mul,integral_id]
      push_cast
      ring

def move (a b x y z da db dx dy dz r : ℝ) :=
  contrast (a+r*da) (b+r*db) (x+r*dx) (y+r*dy) (z+r*dz)

theorem shift_contrast {x y z da db dx dy dz A B L : ℝ}
    (hx : |x| ≤ 3) (hy : |y| ≤ 3) (hz : |z| ≤ 3) (ha : |da| ≤ A) (hb : |db| ≤ B)
    (hdx : |dx| ≤ L) (hdy : |dy| ≤ L) (hdz : |dz| ≤ L) (a b r : ℝ) :
    ‖move a b x y z da db dx dy dz r - contrast a b x y z -
      (r:ℂ)*(slope a x y da dx dy - slope (-b) x z (-db) dx dz)‖ ≤
      (20*(A^2+B^2)+(16/5)*(A+B)*L)*r^2 := by
  have hbr : |-db| ≤ B := by rwa [abs_neg]
  have h := (norm_sub_le _ _).trans
    (add_le_add (shift_response hx hy ha hdx hdy a r)
      (shift_response hx hz hbr hdx hdz (-b) r))
  unfold move contrast
  rw [mul_sub,show -(b+r*db) = -b+r*(-db) by ring]
  convert h using 1
  · congr 1
    ring
  · ring

theorem linear_error {z z₀ z₁ v : ℂ} {t W E : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hE : 0 ≤ E) (h₀ : ‖z₀‖ ≤ W) (h₁ : ‖z₁‖ ≤ W)
    (e₀ : ‖z₀-z-((-t:ℝ):ℂ)*v‖ ≤ E*(-t)^2)
    (e₁ : ‖z₁-z-((1-t:ℝ):ℂ)*v‖ ≤ E*(1-t)^2) : ‖z‖ ≤ W + E/4 := by
  have aux {c : ℝ} {w : ℂ} (hw : ‖w‖ ≤ W)
      (he : ‖w-z-(c:ℂ)*v‖ ≤ E*c^2) : ‖z+(c:ℂ)*v‖ ≤ W+E*c^2 := by
    rw [show z+(c:ℂ)*v = w-(w-z-(c:ℂ)*v) by ring]
    exact (norm_sub_le ..).trans (add_le_add hw he)
  rw [show z = ((1-t:ℝ):ℂ)*(z+((-t:ℝ):ℂ)*v) + (t:ℂ)*(z+((1-t:ℝ):ℂ)*v) by
    push_cast; ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left (aux h₀ e₀) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (aux h₁ e₁) ht.1)).trans ?_
  linarith only [mul_nonneg hE (sq_nonneg (t-1/2))]

theorem interpolate {a b x y z da db dx dy dz A B L W t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : |x| ≤ 3) (hy : |y| ≤ 3) (hz : |z| ≤ 3)
    (ha : |da| ≤ A) (hb : |db| ≤ B) (hdx : |dx| ≤ L) (hdy : |dy| ≤ L) (hdz : |dz| ≤ L)
    (h₀ : ‖move a b x y z da db dx dy dz (-t)‖ ≤ W)
    (h₁ : ‖move a b x y z da db dx dy dz (1-t)‖ ≤ W) :
    ‖contrast a b x y z‖ ≤ W + (20*(A^2+B^2)+(16/5)*(A+B)*L)/4 := by
  have hA := (abs_nonneg _).trans ha
  have hB := (abs_nonneg _).trans hb
  have hL := (abs_nonneg _).trans hdx
  exact linear_error ht (by positivity) h₀ h₁
    (shift_contrast hx hy hz ha hb hdx hdy hdz a b _)
    (shift_contrast hx hy hz ha hb hdx hdy hdz a b _)

end HeunSpectralTrees.Phase
