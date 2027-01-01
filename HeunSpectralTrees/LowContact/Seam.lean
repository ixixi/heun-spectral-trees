module

public import HeunSpectralTrees.LowContact.RayJump
public import HeunSpectralTrees.LowContact.ApexContour
public import HeunSpectralTrees.Finite.PhysicalPaths

@[expose] public section

/-! # Seam differences for the inverse of a physical sector chart -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology

open HeunSpectralTrees.Finite HeunSpectralTrees.Selection
open scoped ComplexConjugate

variable {k : ℕ} {T : ℂ} {A : ℂ → ℂ} {V Ω : Set ℂ}
  {Γ : Bool → ℝ → ℂ} {X : Fin (k+1) → ℂ}

theorem reciprocal_along (hk : 0 < k) (h : T.im ≠ 0) (hv : W T = V)
    (ha : OpenHalf k T V A Ω) (ha₀ : A 0 = 0) : Along T (fun z => 1/A z) := by
  subst V
  have h₀ : (0:ℂ) ∈ closure (W T) := by
    simpa [grid] using grid_closed h (le_refl 0) (left_mem_Icc.mpr zero_le_one)
  have he : ∀ w ∈ faces T, A w ≠ 0 := by
    intro w hw e
    exact hw.2 (ha.inj hw.1 h₀ (e.trans ha₀.symm))
  have hw : W T ⊆ faces T := (faces_interior h).symm.subset.trans interior_subset
  have hi := ha.paths hk ha₀ rfl h
  exact ⟨continuousOn_const.div (ha.closed.mono sdiff_subset) he,
    by simpa only [one_div] using! ha.reg.inv (fun w h' => he w (hw h')),
    apex_contour hk h ha.ends,cylinder_contour ha.ends,hi.1,hi.2⟩

theorem seam (d : OneSector k (seamWidth Γ) Γ) (h : AdjacentPair X 0 Γ) :
    (∫ s in Ioi (0:ℝ), 1/Γ true s) - (∫ s in Ioi (0:ℝ), 1/Γ false s) =
      -2*Complex.I*(↑(sin (π/k)):ℂ)*
        (↑(axisLength k (seamWidth Γ))*
          ∫ t in Ioo (0:ℝ) 1, 1/d.A ((t:ℂ)*sectorTip k (seamWidth Γ))) := by
  let T := sectorTip k (seamWidth Γ)
  have hw := sector_shape h.order h.width.1.1
  have ht : T.im ≠ 0 := (sector_angle h.order h.width.1.1).ne'
  have hs : (conj T).im ≠ 0 := by rw [Complex.conj_im];exact neg_ne_zero.mpr ht
  have hf := reciprocal_along h.pos ht hw d.first (d.zero h).1
  have hg := reciprocal_along h.pos hs ((W_lower _).trans (by rw [hw])) d.second (d.zero h).2
  have he := jump_integral hf hg ht hs (fun t ht => by rw [d.axis t ht])
    (fun u hu => by rw [d.roof u hu])
  have hu : (∫ s in Ioi (0:ℝ), 1/Γ true s) = ∫ s in Ioi (0:ℝ), 1/d.B s :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [d.upper s hs.le]
  have hl : (∫ s in Ioi (0:ℝ), 1/Γ false s) = ∫ s in Ioi (0:ℝ), 1/d.A s :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [d.lower s hs.le]
  have ht' : T - conj T = _ := apexTip_gap k (axisLength k (seamWidth Γ))
  rw [hu,hl,he,← neg_sub T,ht']
  ring

theorem axis_length_integral (A : ℂ → ℂ) (U : ℂ) {l : ℝ} (hl : 0 < l) :
    (l:ℂ)*(∫ t in Ioo (0:ℝ) 1, 1/A ((t:ℂ)*(l*U))) =
      ∫ s in Ioo (0:ℝ) l, 1/A ((s:ℂ)*U) := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun t : ℝ => 1/A ((t:ℂ)*U)) l
  rw [mul_zero,mul_one,Complex.real_smul,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hl.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at he
  rw [← he]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.ofReal_mul,mul_comm (l:ℂ) (t:ℂ),mul_assoc]

theorem seam_length (d : OneSector k (seamWidth Γ) Γ) (h : AdjacentPair X 0 Γ) :
    (∫ s in Ioi (0:ℝ), 1/Γ true s) - (∫ s in Ioi (0:ℝ), 1/Γ false s) =
      -2*Complex.I*(↑(sin (π/k)):ℂ)*
        (∫ s in Ioo (0:ℝ) (axisLength k (seamWidth Γ)),
          1/d.A ((s:ℂ)*Complex.exp ((↑(π/k:ℝ):ℂ)*Complex.I))) := by
  rw [seam d h,sectorTip,axis_length_integral _ _ (axisLength_pos h.order h.width.1.1)]

end HeunSpectralTrees.LowContact.Hull
