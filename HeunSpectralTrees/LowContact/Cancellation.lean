module

public import HeunSpectralTrees.LowContact.BoundaryFlux
public import HeunSpectralTrees.LowRadial.AxisField

@[expose] public section

/-! # Cancellation around the seam cycle -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial


variable {k : ℕ}
  {A B : Fin (k+1) → ℂ → ℂ} {T S : Fin (k+1) → ℂ}
  {ℓ : Fin (k+1) → ℝ} {γ : Fin (k+1) → ℝ → ℂ} {s : ℝ}

structure Joined (T S : Fin (k+1) → ℂ) (A B : Fin (k+1) → ℂ → ℂ)
    (ℓ : Fin (k+1) → ℝ) (γ : Fin (k+1) → ℝ → ℂ) (s : ℝ) : Prop where
  positive : 0 < s
  rise : ∀ j, 0 < (T j).im
  fall : ∀ j, (S j).im < 0
  gap : ∀ j, T j-S j=2*Complex.I*s*ℓ j
  upper : ∀ j, Chart (T j) (A j)
  lower : ∀ j, Chart (S j) (B j)
  base : ∃ σ : Equiv.Perm (Fin (k+1)), ∀ j, ∀ u : ℝ, 0 ≤ u → A j u = B (σ j) u
  top : ∀ j, ∀ u : ℝ, 0 ≤ u → A j (T j+u)=B j (S j+u)
  first : ∀ j, ∀ t ∈ time, A j (t*T j)=γ j t
  second : ∀ j, ∀ t ∈ time, B j (t*S j)=γ j t

def circulation (T : Fin (k+1) → ℂ) (A : Fin (k+1) → ℂ → ℂ) (z : ℂ) (R : ℝ) :=
  ∑ j, flux (T j) (A j) z R

theorem cancel (h : Joined T S A B ℓ γ s) (z : ℂ) {R : ℝ} (hr : 0 ≤ R) :
    circulation T A z R - circulation S B z R = -(2*Complex.I*s)*axisField ℓ γ z := by
  obtain ⟨σ,hb⟩ := h.base
  have he : (∑ j, bottom (A j) z R) = ∑ j, bottom (B j) z R := by
    simp_rw [fun j => bottom_eq (hb j) z hr]
    exact Equiv.sum_comp σ (fun j => bottom (B j) z R)
  have he' : (∑ j, roof (T j) (A j) z R) = ∑ j, roof (S j) (B j) z R :=
    Finset.sum_congr rfl fun j _ => roof_eq (h.top j) z hr
  unfold circulation flux
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,he,he',
    Finset.sum_sub_distrib,Finset.sum_sub_distrib,sub_sub_sub_cancel_left,← Finset.sum_sub_distrib,
    axisField,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [axis_eq (h.first j),axis_eq (h.second j),← sub_mul,← neg_sub,h.gap]
  ring

variable {z : ℂ}

def Miss (T : Fin (k+1) → ℂ) (A : Fin (k+1) → ℂ → ℂ) (z : ℂ) :=
  ∀ j, ∀ w ∈ closure (W (T j)), A j w ≠ z

def UniqueAt (T : Fin (k+1) → ℂ) (A : Fin (k+1) → ℂ → ℂ) (j : Fin (k+1)) (a : ℂ) :=
  ∀ i, i ≠ j → ∀ w ∈ closure (W (T i)), A i w ≠ A j a

theorem outside (hh : ∀ i, Chart (T i) (A i)) (ht : ∀ i, (T i).im ≠ 0) (hm : Miss T A z) :
    Tendsto (circulation T A z) atTop (𝓝 0) := by
  simpa [circulation] using! tendsto_finsetSum (f := fun j => flux (T j) (A j) z)
    (a := fun _ => 0) Finset.univ fun j _ => flux_away (hh j) (ht j) (hm j)

theorem enclosed (hh : ∀ i, Chart (T i) (A i)) (ht : ∀ i, (T i).im ≠ 0)
    {a : ℂ} {j : Fin (k+1)} (ha : a ∈ W (T j)) (hm : UniqueAt T A j a) :
    Tendsto (circulation T A (A j a)) atTop
      (𝓝 ((-(deriv (A j) a)⁻¹)*(orientation (T j)*(2*π*Complex.I)))) := by
  let v := (-(deriv (A j) a)⁻¹)*(orientation (T j)*(2*π*Complex.I))
  have hg : ∀ i, Tendsto (flux (T i) (A i) (A j a)) atTop (𝓝 (if i=j then v else 0)) := by
    intro i
    by_cases e : i=j
    · subst i;rw [ite_eq_left rfl];exact flux_pole (hh j) (ht j) ha
    rw [ite_eq_right e];exact flux_away (hh i) (ht i) (hm i e)
  simpa [circulation,v] using! tendsto_finsetSum (f := fun i => flux (T i) (A i) (A j a))
    (a := fun i => if i=j then v else 0) Finset.univ fun i _ => hg i

end HeunSpectralTrees.LowContact.Hull
