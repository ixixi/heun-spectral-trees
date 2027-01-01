module

public import HeunSpectralTrees.Finite.ModelWedge
public import HeunSpectralTrees.Selection.GlueModel

@[expose] public section

/-! # Geometry of the two closed strips with the real edges removed -/

namespace HeunSpectralTrees.Finite.Model

open Set Complex LowContact.Hull Selection Filter Topology
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {L : ℝ} (hk : 2 ≤ k) (hl : 0 < L)

include hk hl

theorem half_eq (i : Bool) : modelHalf k L i = W (bothTips k L i) := by
  cases i
  · exact (sector_shape hk hl).symm
  change conj '' High.Strip.H k (sectorRadius k L) = W (conj (sectorTip k L))
  rw [← sector_shape hk hl,W_lower]

theorem tip_pos : 0 < (wedgeTip k L).im := sector_angle hk hl

theorem tip_im (i : Bool) : (bothTips k L i).im ≠ 0 := by
  cases i
  · exact (tip_pos hk hl).ne'
  exact neg_ne_zero.mpr (tip_pos hk hl).ne'

theorem half_open (i : Bool) : IsOpen (modelHalf k L i) := by
  rw [half_eq hk hl]
  exact open_W _

theorem half_convex (i : Bool) : Convex ℝ (modelHalf k L i) := by
  rw [half_eq hk hl]
  exact convex_W _

theorem model_convex (i : Bool) : Convex ℝ (modelSide k L i) := by
  rw [modelSide,half_eq hk hl]
  exact side_convex (tip_im hk hl i)

theorem model_base (i : Bool) (s : ℝ) : (s:ℂ) ∈ closure (modelHalf k L i) ↔ 0 ≤ s := by
  rw [half_eq hk hl]
  exact base_iff (tip_im hk hl i) s

theorem model_grid (i : Bool) {s t : ℝ} (hs : 0 ≤ s) (ht' : t ∈ Ioc (0:ℝ) 1) :
    grid (bothTips k L i) s t ∈ modelSide k L i := by
  have hv := tip_im hk hl i
  rw [modelSide,half_eq hk hl,drop_real hv]
  exact ⟨grid_closed hv hs (Ioc_subset_Icc_self ht'),
    ht'.1.trans_eq (grid_coord hv s t).1.symm⟩

theorem model_edge (i : Bool) (t : ℝ) (ht' : t ∈ Ioc (0:ℝ) 1) :
    (t:ℂ)*bothTips k L i ∈ modelSide k L i := by
  simpa [grid] using model_grid hk hl i le_rfl ht'

theorem model_roof (i : Bool) (s : ℝ) (hs : 0 ≤ s) :
    bothTips k L i+s ∈ modelSide k L i := by
  simpa [grid,add_comm] using model_grid hk hl i hs (right_mem_Ioc.mpr zero_lt_one)

theorem model_tip (i : Bool) : bothTips k L i ∈ modelSide k L i := by
  simpa using model_roof hk hl i 0 le_rfl

theorem half_sub (i : Bool) : modelHalf k L i ⊆ modelSide k L i := by
  rw [modelSide,half_eq hk hl,drop_real (tip_im hk hl i)]
  exact fun _ h => ⟨subset_closure h,h.1⟩

theorem half_upper {w : ℂ} : w ∈ modelHalf k L false ↔
    0 < w.im ∧ w.im < L/2 ∧ 0 < (1-w/wedgeTip k L).im := by
  have h : (wedgeTip k L).im = L/2 :=
    (apexTip_im _ _).trans (sector_height_half hk _)
  rw [half_eq hk hl,show bothTips k L false = wedgeTip k L from rfl,upper_iff (tip_pos hk hl),h]

theorem near_zero : ∀ᶠ w in 𝓝 (0:ℂ), w ∈ modelHalf k L false ↔
    0 < w.im ∧ 0 < (1-w/wedgeTip k L).im := by
  filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds
    (show (0:ℂ).im < L/2 by simpa using half_pos hl))] with w hw
  rw [half_upper hk hl,and_iff_right hw]

theorem near_end : ∀ᶠ w in Filter.comap Complex.re atTop, w ∈ modelHalf k L false ↔
    0 < w.im ∧ w.im < L/2 := by
  let B := ‖(wedgeTip k L).re‖
  have hn : 0 ≤ B := norm_nonneg _
  have he : (wedgeTip k L).im = L/2 :=
    (apexTip_im _ _).trans (sector_height_half hk _)
  filter_upwards [Filter.tendsto_comap.eventually (eventually_gt_atTop B)] with w hw
  rw [half_upper hk hl]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  have hh : ht (wedgeTip k L) w ∈ Ioo (0:ℝ) 1 := by
    rw [ht,he]
    exact ⟨div_pos h.1 (half_pos hl),(div_lt_one (half_pos hl)).mpr h.2⟩
  have ht' := tip_pos hk hl
  have hu : ht (wedgeTip k L) w*(wedgeTip k L).re ≤ B :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hh.1.le).trans (mul_le_of_le_one_left hn hh.2.le)
  rw [pos_im ht']
  exact mul_pos (sub_pos.mpr (hu.trans_lt hw))
    (div_pos ht' (normSq_pos.mpr (show wedgeTip k L ≠ 0 from
      fun e => ht'.ne' (by rw [e,zero_im]))))

end
end HeunSpectralTrees.Finite.Model
