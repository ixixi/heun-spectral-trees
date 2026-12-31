module
public import HeunSpectralTrees.Phase.Interpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Integer coordinates of the affine tests and their bounds on the triangle. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase.Grid

structure Form where
  c : ℤ
  u : ℤ
  v : ℤ

def Form.val (p : Form) (a b : ℝ) := (p.c:ℝ)+p.u*a+p.v*b
def Form.delta (p : Form) (da db : ℝ) := (p.u:ℝ)*da+p.v*db
def Form.num (p : Form) (i j : ℕ) : ℤ := p.c*600 + p.u*i + p.v*j

def Form.good (p : Form) : Bool :=
  decide (|p.c| ≤ 3 ∧ |p.c+p.u| ≤ 3 ∧ |p.c+p.v| ≤ 3 ∧
    |p.u| ≤ 4 ∧ 2* |p.u| + |p.v| ≤ 10)

theorem Form.bound {p : Form} (h : p.good = true) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b ≤ 1) : |p.val a b| ≤ 3 := by
  unfold good at h
  obtain ⟨hc,hu,hv,_⟩ := of_decide_eq_true h
  have h₀ : |(p.c:ℝ)| ≤ 3 := by exact_mod_cast hc
  have h₁ : |(p.c:ℝ)+p.u| ≤ 3 := by exact_mod_cast hu
  have h₂ : |(p.c:ℝ)+p.v| ≤ 3 := by exact_mod_cast hv
  rw [abs_le] at h₀ h₁ h₂ ⊢
  unfold val
  have hz := sub_nonneg.mpr hs
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₀.1 hz,mul_le_mul_of_nonneg_right h₁.1 ha,
      mul_le_mul_of_nonneg_right h₂.1 hb]
  · linarith only [mul_le_mul_of_nonneg_right h₀.2 hz,mul_le_mul_of_nonneg_right h₁.2 ha,
      mul_le_mul_of_nonneg_right h₂.2 hb]

theorem Form.horizontal {p : Form} (h : p.good = true) {da e : ℝ} (ha : |da| ≤ e) :
    |p.delta da 0| ≤ 4*e := by
  unfold good at h
  have hu : |(p.u:ℝ)| ≤ 4 := by exact_mod_cast (of_decide_eq_true h).2.2.2.1
  rw [delta,mul_zero,add_zero,abs_mul]
  exact mul_le_mul hu ha (abs_nonneg _) (by norm_num)

theorem Form.vertical {p : Form} (h : p.good = true) {da db e : ℝ} (ha : |da| ≤ 2*e)
    (hb : |db| ≤ e) : |p.delta da db| ≤ 10*e := by
  unfold good at h
  have hu : 2* |(p.u:ℝ)| + |(p.v:ℝ)| ≤ 10 := by exact_mod_cast (of_decide_eq_true h).2.2.2.2
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_right hu ((abs_nonneg _).trans hb),
    mul_le_mul_of_nonneg_left ha (abs_nonneg (p.u:ℝ)),
    mul_le_mul_of_nonneg_left hb (abs_nonneg (p.v:ℝ))]

theorem Form.shift (p : Form) (a b da db r : ℝ) :
    p.val a b + r*p.delta da db = p.val (a+r*da) (b+r*db) := by
  unfold val delta
  ring

structure Entry where
  x : Form
  y : Form
  z : Form

def Entry.good (p : Entry) := p.x.good && p.y.good && p.z.good

def Entry.value (p : Entry) (a b : ℝ) :=
  contrast a b (p.x.val a b) (p.y.val a b) (p.z.val a b)

theorem Entry.shift (p : Entry) (a b da db r : ℝ) :
    move a b (p.x.val a b) (p.y.val a b) (p.z.val a b)
        da db (p.x.delta da db) (p.y.delta da db) (p.z.delta da db) r =
      p.value (a+r*da) (b+r*db) := by
  rw [move,Form.shift,Form.shift,Form.shift]
  rfl

theorem Entry.interpolate {p : Entry} {a b da db t A B L W : ℝ} (h : p.good = true)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hda : |da| ≤ A) (hdb : |db| ≤ B)
    (hd : ∀ (q : Form), q.good = true → |q.delta da db| ≤ L)
    (h₀ : ‖p.value (a + (-t)*da) (b + (-t)*db)‖ ≤ W)
    (h₁ : ‖p.value (a+(1-t)*da) (b+(1-t)*db)‖ ≤ W) :
    ‖p.value a b‖ ≤ W + (20*(A^2+B^2)+(16/5)*(A+B)*L)/4 := by
  simp only [good,Bool.and_eq_true] at h
  obtain ⟨⟨hx,hy⟩,hz⟩ := h
  rw [← Entry.shift] at h₀ h₁
  exact Phase.interpolate ht (Form.bound hx ha hb hs) (Form.bound hy ha hb hs)
    (Form.bound hz ha hb hs) hda hdb (hd _ hx) (hd _ hy) (hd _ hz) h₀ h₁

def tests (upper : Bool) : List Entry :=
  [⟨⟨1,0,0⟩,⟨-1,0,0⟩,⟨-1,0,0⟩⟩,
   ⟨⟨1,0,0⟩,⟨1,-2,0⟩,⟨-1,0,0⟩⟩,
   ⟨⟨1,0,0⟩,⟨1,-2,0⟩,⟨1,-4,-2⟩⟩,
   ⟨⟨1,-2,0⟩,⟨1,0,0⟩,⟨-1,0,0⟩⟩,
   ⟨⟨-1,0,2⟩,⟨1,0,0⟩,⟨-1,0,0⟩⟩,
   ⟨⟨1,-2,-2⟩,⟨1,0,0⟩,⟨1,0,0⟩⟩,
   ⟨⟨1,-2,0⟩,⟨1,0,0⟩,⟨1,-2,-2⟩⟩,
   ⟨⟨-3,2,4⟩,⟨1,0,0⟩,⟨1,-2,-2⟩⟩,
   ⟨⟨-3,4,2⟩,⟨1,-2,-2⟩,⟨1,0,0⟩⟩,
   ⟨⟨1,0,-2⟩,⟨1,-2,-2⟩,⟨1,0,0⟩⟩] ++
  if upper then [⟨⟨1,0,0⟩,⟨-1,0,0⟩,⟨3,-2,-6⟩⟩]
  else [⟨⟨1,0,0⟩,⟨-1,0,0⟩,⟨1,0,-2⟩⟩,
        ⟨⟨1,0,0⟩,⟨1,-2,-4⟩,⟨1,0,-2⟩⟩]

theorem tests_good {u : Bool} {p : Entry} (h : p ∈ tests u) : p.good = true := by
  have hh : (tests u).all Entry.good = true := by cases u <;> decide +kernel
  exact List.all_eq_true.mp hh p h

end HeunSpectralTrees.Phase.Grid
