module

public import HeunSpectralTrees.Main.RayFubini
import Mathlib.Tactic.Ring

/-! # Duality for the rational connection term -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology
variable {φ : ℂ → ℂ} {k : ℕ} {Q : ℂ[X]} {t u : ℂ} {γ : ℝ → ℂ} {ξ : Fin (k+1) → ℂ}

def pairing (ξ : Fin (k+1) → ℂ) (t : ℂ) (F G : ℂ → ℂ) : ℂ :=
  ((∑ i, F (ξ i)*G (ξ i)) - F t * G t)/(k:ℂ)

theorem pairing_comm (ξ : Fin (k+1) → ℂ) (t : ℂ) (F G : ℂ → ℂ) :
    pairing ξ t F G = pairing ξ t G F := by
  simp only [pairing,mul_comm (F _) (G _)]

theorem pairing_integral (ξ : Fin (k+1) → ℂ) (t : ℂ) (F : ℂ → ℂ)
    (hc : HasCompactSupport φ) (hp : Continuous φ) :
    Integrable (fun z => rationalPart ξ t F z * φ z) volume ∧
    (∫ z, rationalPart ξ t F z * φ z) = pairing ξ t F (poleMoment φ) := by
  have h (x : ℂ) := (pole_test_integrable hp hc.isCompact (subset_tsupport _) x).const_mul (F x)
  have hj := integrable_finsetSum Finset.univ (fun i _ => h (ξ i))
  have he (z : ℂ) : rationalPart ξ t F z * φ z =
      ((∑ i, F (ξ i)*(1/(z-ξ i)*φ z)) - F t*(1/(z-t)*φ z))/(k:ℂ) := by
    unfold rationalPart
    rw [div_mul_eq_mul_div,sub_mul, Finset.sum_mul]
    simp only [div_eq_mul_inv,one_mul,mul_assoc]
  simp_rw [he]
  refine ⟨(hj.sub (h t)).div_const _,?_⟩
  rw [integral_div,integral_sub hj (h t), integral_finsetSum _ (fun i _ => h (ξ i))]
  simp_rw [integral_const_mul]
  rfl

theorem pairing_on_ray (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (F : ℂ → ℂ) :
    IntegrableOn (fun s => rationalPart ξ t F (γ s)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), rationalPart ξ t F (γ s)) = -pairing ξ t F (rayField γ) := by
  have h (x : ℂ) (hx : ∀ s : ℝ, 0 < s → x ≠ γ s) :=
    (rayField_integrable hγ hk hd hQ hm hq hx).const_mul (F x)
  have hj (i : Fin (k+1)) := h (ξ i)
    (fun s hs => (labelled_ne hξ (hγ.regular hk hd hm hs).2 i).symm)
  have ht := h t (fun s hs => (hγ.regular hk hd hm hs).1.symm)
  have hi := integrable_finsetSum Finset.univ (fun i _ => hj i)
  have he (s : ℝ) : rationalPart ξ t F (γ s) =
      -(((∑ i, F (ξ i)*(1/(ξ i-γ s))) - F t*(1/(t-γ s)))/(k:ℂ)) := by
    have aux (w : ℂ) : F w/(γ s-w) = -(F w*(1/(w-γ s))) := by
      rw [← neg_sub w (γ s),div_neg_eq_neg_div,mul_one_div]
    simp_rw [rationalPart,aux,Finset.sum_neg_distrib]
    ring
  simp_rw [he]
  refine ⟨((hi.sub ht).div_const _).neg,?_⟩
  rw [integral_neg,integral_div,integral_sub hi ht,integral_finsetSum _ (fun i _ => hj i)]
  simp_rw [integral_const_mul]
  rfl

end HeunSpectralTrees.Energy
