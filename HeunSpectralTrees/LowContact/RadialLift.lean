module

public import HeunSpectralTrees.LowContact.BranchPowers
public import HeunSpectralTrees.LowRadial.Continuity

@[expose] public section

/-! # Marked lifts of the ordered radial periods -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)} {t : ℝ}

def radialArc (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) : Arc where
  z t := (t:ℂ)*tips Q i
  v _ := tips Q i
  y t := scalar Q * Complex.exp (Q i/(k:ℂ)) * ((t:ℂ)*LowRadial.kernel i Q t)

theorem tips_ne (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) : tips Q i ≠ 0 :=
  Complex.exp_ne_zero _

theorem radial_sheet (hk : k ≠ 0) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (t : ℝ) :
    (radialArc Q i).y t ^ k = ratio (tips Q) ((radialArc Q i).z t) := by
  have he (j : Fin (k+1)) : (-tips Q j)⁻¹ * (LowRadial.side Q i j t)⁻¹ =
      ((t:ℂ)*tips Q i - tips Q j)⁻¹ := by
    rw [← mul_inv,LowRadial.side,Complex.exp_sub]
    unfold tips
    congr 1
    have hn := Complex.exp_ne_zero (Q j)
    field_simp
    ring
  simp only [radialArc,ratio,poly,mul_pow,exp_root_pow hk,scalar_power hk]
  rw [← mul_pow (t:ℂ) (LowRadial.kernel i Q t),kernel_power hk,div_eq_mul_inv,← Finset.prod_inv_distrib]
  simp_rw [← he]
  rw [Finset.prod_mul_distrib]
  unfold tips
  ring

def marks (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :=
  {t : ℝ | t=0 ∨ ∃ j, (t:ℂ)*tips Q i=tips Q j}

theorem marks_finite (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) : (marks Q i).Finite := by
  refine ((Set.finite_range (fun j => (tips Q j/tips Q i).re)).insert 0).subset ?_
  rintro t (rfl|⟨j,hj⟩)
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ ⟨j,by dsimp only;rw [← hj,mul_div_cancel_right₀ _ (tips_ne Q i),Complex.ofReal_re]⟩

theorem radial_zero (hk : k ≠ 0) :
    (radialArc Q i).y t = 0 ↔ t ∈ marks Q i := by
  rw [← pow_eq_zero_iff hk,radial_sheet hk,ratio,poly]
  change ((t:ℂ)*tips Q i) / (∏ j, ((t:ℂ)*tips Q i - tips Q j)) = 0 ↔ _
  simp only [div_eq_zero_iff,mul_eq_zero,Complex.ofReal_eq_zero,tips_ne,or_false,
    Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]
  rfl

theorem radial_joint (hQ : Good Q) (ht : t ∈ core) (he : t ∉ marks Q i) :
    ContinuousAt (fun p : (Fin (k+1) → ℂ) × ℝ => (radialArc p.1 i).y p.2) (Q,t) := by
  have hj (j : Fin (k+1)) : ContinuousAt
      (fun p : (Fin (k+1) → ℂ) × ℝ => LowRadial.term i p.1 p.2 j) (Q,t) :=
    LowRadial.term_cont (i := i) (j := j) hQ (Ioo_subset_Icc_self ht)
      ⟨fun _ => ht,fun _ hz => he (Or.inr ⟨j,(side_zero hz).symm⟩)⟩
  have hc := LowRadial.product_continuousAt (X := (Fin (k+1) → ℂ) × ℝ) (ι := Fin (k+1))
    (x := (Q,t)) (g := fun p j => LowRadial.term i p.1 p.2 j) Finset.univ (fun j _ => hj j)
  have he' : ContinuousAt (fun p : (Fin (k+1) → ℂ) × ℝ =>
      scalar p.1 * Complex.exp (p.1 i/(k:ℂ))) (Q,t) := by unfold scalar;fun_prop
  have he'' : ContinuousAt (fun p : (Fin (k+1) → ℂ) × ℝ => (p.2:ℂ)) (Q,t) := by fun_prop
  exact he'.mul (he''.mul hc)

end Broken
end HeunSpectralTrees.LowContact.Motion
