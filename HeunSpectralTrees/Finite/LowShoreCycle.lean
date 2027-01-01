module

public import HeunSpectralTrees.Finite.LowFluxJump
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! # Summing the cuts round the apex -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Complex
open scoped ComplexConjugate

noncomputable section

theorem shore_path {n : ℕ} (k : ℕ) (P : ℕ → ℂ) (V : Fin n → ℂ)
    (hP : ∀ i : Fin n, P (i.val+1) = P i.val + increment k * V i) :
    shoreEnd k (P 0) (List.ofFn V) = P n ∧
    shoreSum k (P 0) (List.ofFn V) =
      ∑ i, (-conj (P i.val)+(phase k 2)⁻¹*conj (P (i.val+1)))*V i := by
  induction n generalizing P with
  | zero => simp [shoreEnd,shoreSum]
  | succ n ih =>
    obtain ⟨he,hs⟩ := ih (fun t => P (t+1)) (fun i => V i.succ) (fun i => hP i.succ)
    have h₀ : P 1 = P 0 + increment k * V 0 := hP 0
    rw [List.ofFn_succ,shoreEnd,shoreSum,← h₀,Fin.sum_univ_succ]
    exact ⟨he,congrArg (_+·) hs⟩

theorem shore_cycle {k : ℕ} (hk : k = 3 ∨ k = 4) (P V : Fin (k+1) → ℂ)
    (hP : ∀ i, P (i+1) = P i + increment k * V i) :
    (List.ofFn V).sum = 0 ∧
    (∑ i, (-conj (P i)+(phase k 2)⁻¹*conj (P (i+1)))*V i).im/2 =
      Real.sin (angle k)*area k (List.ofFn V) := by
  let T (t : ℕ) := P (Fin.ofNat (k+1) t)
  have he (i : Fin (k+1)) : T i.val = P i := by simp [T]
  have hs (i : Fin (k+1)) : T (i.val+1) = P (i+1) := congrArg P (Fin.add_ofNat i 1).symm
  have h : ∀ i : Fin (k+1), T (i.val+1) = T i.val + increment k * V i :=
    fun i => by rw [hs,he,hP]
  obtain ⟨hc,hv⟩ := shore_path k T V h
  have ht : T (k+1) = T 0 := by
    unfold T
    congr 1
    ext
    simp
  have ha := shore_area hk (T 0) (List.ofFn V) (hc.trans ht)
  simp only [hv,hs,he] at ha
  exact ha

theorem shore_flux_cycle {k : ℕ} (hk : k = 3 ∨ k = 4) (V : Fin (k+1) → ℂ)
    (f g : Fin (k+1) → ℝ → ℂ) (a : Fin (k+1) → ℝ)
    (hf : ∀ i, Integrable (f i)) (hg : ∀ i, Integrable (g i))
    (h₁ : ∀ i x, x < a i → g i x = (phase k 2)⁻¹*f i x)
    (h₂ : ∀ i x, x > a i → g i x = f i x)
    (hV : ∀ i, (∫ x in Iic (a i), f i x) = V i)
    (hP : ∀ i, tipValue (f (i+1)) = tipValue (g i)) :
    (List.ofFn V).sum = 0 ∧
    (∑ i, (shoreFlux (g i)-shoreFlux (f (i+1))).im/2) =
      Real.sin (angle k)*area k (List.ofFn V) := by
  have ht (i) : tipValue (f (i+1)) = tipValue (f i)+increment k * V i := by
    rw [hP,tip_jump (hf i) (hg i) (h₁ i) (h₂ i),hV]
  obtain ⟨hc,hs⟩ := shore_cycle hk (fun i => tipValue (f i)) V ht
  refine ⟨hc,?_⟩
  have he (i) : shoreFlux (g i)-shoreFlux (f i) =
      (-conj (tipValue (f i))+(phase k 2)⁻¹*conj (tipValue (f (i+1))))*V i := by
    rw [hP,flux_jump (hf i) (hg i) (h₁ i) (h₂ i),hV,add_sub_cancel_left]
  have hr : ∑ i, shoreFlux (f (i+1)) = ∑ i, shoreFlux (f i) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i => shoreFlux (f i))
  rw [← hs,← Finset.sum_div,← Complex.im_sum,Finset.sum_sub_distrib,hr,← Finset.sum_sub_distrib]
  simp only [he]

end
end HeunSpectralTrees.Finite.Low
