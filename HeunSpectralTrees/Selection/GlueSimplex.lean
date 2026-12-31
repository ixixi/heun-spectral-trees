module

public import HeunSpectralTrees.Selection.GlueArc
public import HeunSpectralTrees.WidthClosure.Open
public import Mathlib.Data.Finset.Sort

/-!
# The positive width simplex in lifted terminal angles
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open scoped Real Classical

def terminalSimplex (k : ℕ) : Set (Fin (k+1) → ℝ) :=
  {θ | θ 0 = 0 ∧ StrictMono θ ∧ ∀ i, θ i < 2*π}

theorem terminalSimplex_convex (k : ℕ) : Convex ℝ (terminalSimplex k) := by
  rintro x ⟨hx,hx',hx''⟩ y ⟨hy,hy',hy''⟩ a b ha hb hab
  refine ⟨by simp [hx,hy],?_,?_⟩
  · intro i j hij
    change a * x i + b * y i < a * x j + b * y j
    rcases ha.eq_or_lt with he|he
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx' hij).le ha)
        (mul_lt_mul_of_pos_left (hy' hij) (by linarith))
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx' hij) he)
      (mul_le_mul_of_nonneg_left (hy' hij).le hb)
  intro i
  change a * x i + b * y i < 2 * π
  have hh : a * (2*π) + b * (2*π) = 2*π := by rw [←add_mul,hab,one_mul]
  rw [← hh]
  rcases ha.eq_or_lt with he|he
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx'' i).le ha)
      (mul_lt_mul_of_pos_left (hy'' i) (by linarith))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx'' i) he)
    (mul_le_mul_of_nonneg_left (hy'' i).le hb)

def prescribedEnds {k : ℕ} (θ : terminalSimplex k) (j : Fin (k+1)) : ℂ :=
  phase (θ.val j)

theorem continuous_prescribedEnds (k : ℕ) : Continuous (prescribedEnds (k:=k)) :=
  continuous_pi fun j ↦ continuous_phase.comp ((continuous_apply j).comp continuous_subtype_val)

theorem tie_angles {k : ℕ} {X : Fin (k+1) → ℂ} (hk : 2 ≤ k)
    (hx : X ∈ normalizedTies k) :
    ∃ θ : terminalSimplex k, WidthClosure.Realizes prescribedEnds θ X := by
  let R := {γ // RayAt (X,(0:ℂ)) γ}
  have hr : Nat.card R = k+1 := hx.2.1
  let : Finite R := Nat.finite_of_card_ne_zero (hr ▸ Nat.succ_ne_zero k)
  let := Fintype.ofFinite R
  let b : R → ℂ := fun r ↦ terminalCoefficient r.val
  let g : R → ℝ := fun r ↦ if b r = 1 then 0 else arcParam 1 (b r)
  have hu (r : R) : g r ∈ Ico 0 (2*π) ∧ phase (g r) = b r := by
    by_cases he : b r = 1
    · simp [g,he,phase,Real.pi_pos]
    obtain ⟨hv,hv'⟩ := arcParam_spec norm_one (WidthClosure.terminal_unit hk hx r.property) he
    exact ⟨by rw [show g r = arcParam 1 (b r) from ite_eq_right he]; exact ⟨hv.1.le,hv.2⟩,
      by rw [show g r = arcParam 1 (b r) from ite_eq_right he]; simpa only [mul_one] using hv'⟩
  have hi : Function.Injective g := by
    intro u v e
    have he : b u = b v := by rw [← (hu u).2,e,(hu v).2]
    exact Subtype.ext (u.property.eq_of_terminal v.property (by omega)
      (natDegree_rootPolynomial X) (monic_rootPolynomial X) (WidthClosure.regular hk hx)
      (congrArg unitDirection he))
  let S := Finset.univ.image g
  have hs : S.card = k+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,
      ← Nat.card_eq_fintype_card,hr]
  let θ := S.orderEmbOfFin hs
  have hθ (i : Fin (k+1)) : θ i ∈ Ico 0 (2*π) ∧ phase (θ i) ∈ rayEnds X := by
    obtain ⟨r,_,he⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hs i)
    change g r = θ i at he
    rw [← he]
    exact ⟨(hu r).1,r.val,r.property,(hu r).2.symm⟩
  have h₀ : θ 0 = 0 := by
    obtain ⟨γ,hγ,he⟩ := hx.2.2
    have hm : (0:ℝ) ∈ S := Finset.mem_image.mpr
      ⟨⟨γ,hγ⟩,Finset.mem_univ _,ite_eq_left (show b ⟨γ,hγ⟩ = 1 from he)⟩
    have heq : range θ = S := S.range_orderEmbOfFin hs
    obtain ⟨i,hi⟩ := (show (0:ℝ) ∈ range θ by rw [heq]; exact hm)
    exact le_antisymm ((θ.monotone (Fin.zero_le i)).trans_eq hi) (hθ 0).1.1
  exact ⟨⟨θ,h₀,θ.strictMono,fun i ↦ (hθ i).1.2⟩,hx,fun i ↦ (hθ i).2⟩

end HeunSpectralTrees.Selection
