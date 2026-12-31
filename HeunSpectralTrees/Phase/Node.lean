module
public import HeunSpectralTrees.Phase.Numeric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Interpretation of one integer test at a node of the mesh. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase.Grid
open Real Complex
open scoped ComplexConjugate

def approx (i : ℕ) (x y : ℝ) := embed (rx i)/(scale:ℂ)*x + embed (ry i)/(scale:ℂ)*y

theorem approx_error {i : ℕ} {x y : ℝ} (hi : i ≤ 600) (hx : |x| ≤ 3) (hy : |y| ≤ 3) :
    ‖response (frac i) x y - approx i x y‖ ≤ 18/10^8 := by
  unfold response approx
  rw [add_sub_add_comm,← sub_mul,← sub_mul]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul (approximate_X hi) hx (abs_nonneg _) (by norm_num))
    (mul_le_mul (approximate_Y hi) hy (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem contrast_error {i j : ℕ} {x y z : ℝ} (hi : i ≤ 600) (hj : j ≤ 600)
    (hx : |x| ≤ 3) (hy : |y| ≤ 3) (hz : |z| ≤ 3) :
    ‖contrast (frac i) (frac j) x y z - (approx i x y - conj (approx j x z))‖ ≤ 1/10^6 := by
  unfold contrast
  rw [response_neg,sub_sub_sub_comm,← map_sub]
  refine (norm_sub_le ..).trans ?_
  rw [norm_conj]
  exact (add_le_add (approx_error hi hx hy) (approx_error hj hx hz)).trans (by norm_num)

theorem encode (p : Form) (i j : ℕ) : (p.num i j:ℝ) = 600 * p.val (frac i) (frac j) := by
  unfold Form.num Form.val frac
  push_cast
  ring

def reInt (i j : ℕ) (e : Entry) :=
  realNum i j (e.x.num i j) (e.y.num i j) (e.z.num i j)

def imInt (i j : ℕ) (e : Entry) :=
  imagNum i j (e.x.num i j) (e.y.num i j) (e.z.num i j)

def model (i j : ℕ) (e : Entry) :=
  approx i (e.x.val (frac i) (frac j)) (e.y.val (frac i) (frac j)) -
    conj (approx j (e.x.val (frac i) (frac j)) (e.z.val (frac i) (frac j)))

theorem model_eq (i j : ℕ) (e : Entry) :
    ((reInt i j e:ℤ):ℂ)+((imInt i j e:ℤ):ℂ)*I = (600*(scale:ℂ))*model i j e := by
  have h (p : Form) : (p.num i j:ℂ) = 600 * (p.val (frac i) (frac j):ℂ) := by
    exact_mod_cast encode p i j
  have hs : (scale:ℂ) ≠ 0 := by exact_mod_cast (show scale ≠ 0 by decide)
  unfold reInt imInt realNum imagNum model approx embed
  simp only [map_add,map_mul,map_div₀,map_intCast,map_natCast,conj_I,conj_ofReal]
  push_cast
  rw [h,h,h]
  field_simp
  ring

theorem model_le {i j w : ℕ} {e : Entry} (h : fits i j w e = true) :
    ‖model i j e‖ ≤ (w:ℝ)/10^6 := by
  have aux : (reInt i j e^2+imInt i j e^2)*10^12 ≤ (600*(w:ℤ)*scale)^2 := by
    unfold fits at h
    dsimp only at h
    exact_mod_cast of_decide_eq_true h
  have hr : ((reInt i j e:ℝ)^2+(imInt i j e:ℝ)^2)*10^12 ≤ (600*(w:ℝ)*scale)^2 :=
    by exact_mod_cast aux
  have e₁ : ‖((reInt i j e:ℤ):ℂ)+((imInt i j e:ℤ):ℂ)*I‖^2 =
      (reInt i j e:ℝ)^2+(imInt i j e:ℝ)^2 := by
    rw [← normSq_eq_norm_sq,normSq_apply]
    simp [sq]
  rw [← e₁,model_eq,norm_mul,← Complex.ofReal_natCast,
    ← Complex.ofReal_ofNat,← Complex.ofReal_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg
      (by positivity : (0:ℝ) ≤ 600*scale)] at hr
  have hs : (0:ℝ) < scale := by norm_num [scale]
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<600^2*(scale:ℝ)^2*10^12)).mp
  linarith only [hr]

theorem node {i j w : ℕ} {e : Entry} (hg : e.good = true) (hd : i+j ≤ 600)
    (h : fits i j w e = true) :
    ‖e.value (frac i) (frac j)‖ ≤ ((w:ℝ)+1)/10^6 := by
  simp only [Entry.good,Bool.and_eq_true] at hg
  obtain ⟨⟨hx,hy⟩,hz⟩ := hg
  have hi : 0 ≤ frac i := by unfold frac; positivity
  have hj : 0 ≤ frac j := by unfold frac; positivity
  have hs : frac i + frac j ≤ 1 := by
    have h' : (i:ℝ)+j ≤ 600 := by exact_mod_cast hd
    unfold frac
    linarith
  have he : ‖e.value (frac i) (frac j)-model i j e‖ ≤ 1/10^6 :=
    contrast_error (by omega) (by omega) (Form.bound hx hi hj hs)
      (Form.bound hy hi hj hs) (Form.bound hz hi hj hs)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he (model_le h)).trans
    (le_of_eq (by ring)))

end HeunSpectralTrees.Phase.Grid
