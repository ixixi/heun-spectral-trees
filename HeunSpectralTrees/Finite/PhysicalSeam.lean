module

public import HeunSpectralTrees.Finite.HighSplice
public import HeunSpectralTrees.Finite.PhysicalSides

@[expose] public section

/-! # Analytic gluing on each open real seam -/

namespace HeunSpectralTrees.Finite

open Complex High.Strip Set Filter Topology LowContact.Hull
open scoped ComplexConjugate

noncomputable section

variable {U T : ℂ} {A B : ℂ → ℂ}

def neighborhood (T : ℂ) := {z : ℂ | ht T z < 1 ∧ 0 < pos T z}

theorem neighborhood_open (T : ℂ) : IsOpen (neighborhood T) :=
  (isOpen_lt (show Continuous (ht T) by unfold ht; fun_prop) continuous_const).inter
    (isOpen_lt continuous_const (show Continuous (pos T) by unfold pos ht; fun_prop))

theorem neighborhood_real (T : ℂ) {s : ℝ} (hs : 0 < s) : (s:ℂ) ∈ neighborhood T := by
  simp [neighborhood,ht,pos,hs]

theorem W_real (h : T.im ≠ 0) {s : ℝ} (hs : 0 ≤ s) : (s:ℂ) ∈ closure (W T) := by
  simpa [grid] using grid_closed h hs (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))

theorem analytic_base (hu : U.im < 0) (ht' : 0 < T.im)
    (hc : ContinuousOn B (closure (W U))) (hc' : ContinuousOn A (closure (W T)))
    (hd : DifferentiableOn ℂ B (W U)) (hd' : DifferentiableOn ℂ A (W T))
    (he : ∀ s : ℝ, 0 < s → B s = A s) (s : ℝ) (hs : 0 < s) :
    AnalyticAt ℂ (splice 0 B A) s := by
  let V := neighborhood U ∩ neighborhood T
  have hl (z : ℂ) (hz : z ∈ V) (hy : z.im < 0) : z ∈ W U :=
    ⟨div_pos_of_neg_of_neg hy hu,hz.1⟩
  have hr (z : ℂ) (hz : z ∈ V) (hy : 0 < z.im) : z ∈ W T := ⟨div_pos hy ht',hz.2⟩
  have h₀ (z : ℂ) (hz : z ∈ V) (hy : z.im = 0) : ∃ t : ℝ, 0 < t ∧ (t:ℂ) = z := by
    refine ⟨z.re,?_,?_⟩
    · simpa [pos,ht,hy] using hz.1.2
    simpa [hy] using re_add_im z
  have hV : IsOpen V := (neighborhood_open _).inter (neighborhood_open _)
  refine splice_analytic hV ?_ (hc.mono ?_) (hc'.mono ?_) ?_ ?_ _
    ⟨neighborhood_real _ hs,neighborhood_real _ hs⟩
  · intro z hz hy
    obtain ⟨t,hp,rfl⟩ := h₀ z hz hy
    exact he _ hp
  · rintro z ⟨hz,hy⟩
    rcases (show z.im ≤ 0 from hy).eq_or_lt with h|h
    · obtain ⟨t,hp,rfl⟩ := h₀ z hz h
      exact W_real hu.ne hp.le
    exact subset_closure (hl z hz h)
  · rintro z ⟨hz,hy⟩
    rcases (show 0 ≤ z.im from hy).eq_or_lt with h|h
    · obtain ⟨t,hp,rfl⟩ := h₀ z hz h.symm
      exact W_real ht'.ne' hp.le
    exact subset_closure (hr z hz h)
  · exact fun _ hz hy => hd.differentiableAt ((open_W _).mem_nhds (hl _ hz hy))
  exact fun _ hz hy => hd'.differentiableAt ((open_W _).mem_nhds (hr _ hz hy))

end
end HeunSpectralTrees.Finite
