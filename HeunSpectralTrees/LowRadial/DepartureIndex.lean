module

public import HeunSpectralTrees.LowRadial.SeamPath
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-! # Recovering the departure labels by counting the roots between seams -/

namespace HeunSpectralTrees.LowRadial
open Set Filter Topology Geometry Selection HeunSpectralTrees.Finite Real
open scoped Classical
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

theorem departure_labels (hk : 2 ≤ k) (hx : X ∈ normalizedTies k)
    (hr : ∀ i, RayAt (X,(0:ℂ)) (Γ i)) (hi : Function.Injective Γ) :
    ∃ (f : Fin (k+1) → Fin (k+1)) (a : ℝ) (b : Fin (k+1) → ℝ),
      Function.Injective f ∧ f 0 = 0 ∧
      ∀ i, RadialAngles (Γ i) 0 (a+(f i).val * step k) (b i) := by
  have hkp : 0 < k := by omega
  have hm := WidthClosure.regular hk hx
  have ht := divisor_nonroot hx.1
  have hd := natDegree_rootPolynomial X
  have hQ := monic_rootPolynomial X
  obtain ⟨D,hD,hG⟩ := gap_labels hr hi hkp hm ht
  let f : Fin (k+1) → Fin (k+1) := fun i => ⟨_,(hG i 0).1⟩
  have hf : Function.Injective f := by
    intro i j e
    have he : (crossedRoots X (Γ i) (Γ 0)).card = (crossedRoots X (Γ j) (Γ 0)).card :=
      congrArg Fin.val e
    apply hD
    rw [← (hG i 0).2,← (hG j 0).2,he]
  have hz : f 0 = 0 := Fin.ext (crossedRoots_self X (Γ 0))
  have hl : Fin.last k ≠ 0 := by
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_last,Fin.val_zero] at this
    omega
  obtain ⟨_,_,a,b,_,ha,_⟩ := sector_pair (hr (Fin.last k)) (hr 0) (hi.ne hl) hkp hd hQ hm ht
  have hg (i) : ∃ d, RadialAngles (Γ i) 0 (a+(f i).val * step k) d := by
    by_cases he : i = 0
    · subst i
      exact ⟨b,by simpa [hz] using ha⟩
    obtain ⟨x,y,c,d,hA,hC,h⟩ := sector_pair (hr i) (hr 0) (hi.ne he) hkp hd hQ hm ht
    have heq : ((f i).val : ℝ) = (k+1:ℝ)*(x-c)/(2*π) :=
      sector_pair_count (i := i) (j := 0) hr hi hkp hm ht hA hC h
    have hα : phase c = phase a := tendsto_nhds_unique hC.initial ha.initial
    have hs : (f i).val * step k = x-c := by
      rw [step,heq]
      have := Real.pi_pos
      field_simp
    have hp : phase x = phase (a+(f i).val * step k) := by
      rw [hs,phase_add,phase_sub,← hα,mul_div_cancel₀ _ (phase_ne _)]
    exact ⟨_,hA.shift hp⟩
  choose b' hb using hg
  exact ⟨f,a,b',hf,hz,hb⟩

end
end HeunSpectralTrees.LowRadial
