module

public import HeunSpectralTrees.Finite.PhysicalChain
public import HeunSpectralTrees.Selection.SectorBoundary

@[expose] public section

/-! # Open-sector membership and disjointness of the positive axes -/

namespace HeunSpectralTrees.Finite

open Geometry High.Strip LowContact.Hull Selection Set LowRadial
open scoped ComplexConjugate

noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}
    {T : ℂ} {V Ω : Set ℂ} {A : ℂ → ℂ}

theorem OpenHalf.edge_off (ha : OpenHalf k T V A Ω)
    (ht : T.im ≠ 0) (he : W T = V) {s t : ℝ} (hs : 0 ≤ s) (hu : t ∈ Ioc (0:ℝ) 1) :
    A s ≠ A ((t:ℂ)*T) := by
  intro h
  have hw := ha.inj (by rw [← he]; exact W_real ht hs) (edge_closed ht he (Ioc_subset_Icc_self hu)) h
  have hm := congrArg Complex.im hw
  simp only [Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,add_zero] at hm
  exact mul_ne_zero hu.1.ne' ht hm.symm

namespace Cycle

variable (d : Cycle Γ)

theorem inside (h : Fan X Γ) (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    d.axis i t ∈ pairSector (pairAt Γ i) := by
  have hx := h.adjacent i
  obtain ⟨l,hl,_⟩ := hx.tip
  have he := sector_shape h.order (h.widths_pos i)
  have hs := (sector_angle h.order (h.widths_pos i)).ne'
  have ho := open_rayComplement hx.ray h.pos (natDegree_rootPolynomial X)
    (monic_rootPolynomial X) h.mult
  rw [← hx.component hl]
  refine component_closed_in_open ho ?_ ?_
  · rintro b ⟨s,hb⟩
    have hb' : pairAt Γ i b (max s 0) = d.axis i t := by
      rcases le_total 0 s with hs'|hs'
      · rwa [max_eq_left hs']
      rwa [max_eq_right hs',(hx.ray b).1 _ le_rfl,← (hx.ray b).1 _ hs']
    have hm := le_max_right s (0:ℝ)
    cases b
    · exact (d i).first.edge_off hs he hm ht (((d i).lower _ hm).trans hb')
    have ht' : (conj (sectorTip k (widths Γ i))).im ≠ 0 := by
      rw [Complex.conj_im]
      exact neg_ne_zero.mpr hs
    exact (d i).second.edge_off ht' ((W_lower _).trans (by rw [he])) hm ht
      ((((d i).upper _ hm).trans hb').trans ((d i).axis t (Ioc_subset_Icc_self ht)))
  rw [hx.component hl]
  exact (d i).first.maps.closure_of_continuousOn (d i).first.closed
    (edge_closed hs he (Ioc_subset_Icc_self ht))

theorem positive_ne (h : Fan X Γ) (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    d.axis i t ≠ 0 := by
  intro he
  exact (d.inside h i ht).1 false ⟨0,(((h.adjacent i).ray false).1 0 le_rfl).trans he.symm⟩

theorem disjoint_axes (h : Fan X Γ) {i j : Fin (k+1)} (hn : i ≠ j)
    {s t : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) :
    d.axis i s ≠ d.axis j t := by
  intro he
  exact Set.disjoint_left.mp (h.sectors_disjoint hn) (d.inside h i hs) (he.symm ▸ d.inside h j ht)

end Cycle
end
end HeunSpectralTrees.Finite
