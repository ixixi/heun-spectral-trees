module

public import HeunSpectralTrees.LowContact.ArmLift

@[expose] public section

/-! # Joint convergence along the original family of lifted arcs -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial


variable {ι : Type*} {L : Filter ι} {T : ι → ℝ} {k : ℕ} {X : ℝ → Fin (k+1) → ℂ}
  {arms : ℝ → Fin (k+1) → Arm} {V Y : ℝ → Fin (k+1) → ℝ → ℂ} {t : ℝ}

theorem original_follows (h : LiftedStar X arms V Y) (ht : t ∈ unit) (j : Fin (k+1))
    (hT : Tendsto T L (𝓝[unit] t)) :
    Follows k L (fun i => ratio (X (T i))) (fun i => X (T i) j)
      (fun i => lifted (arms (T i) j) (V (T i) j) (Y (T i) j)) (lifted (arms t j) (V t j) (Y t j)) := by
  refine ⟨(hT.eventually eventually_mem_nhdsWithin).mono fun _ hi => lifted_flow h hi j,?_,?_⟩
  · intro s hs
    have hf := (h.cont j (t,s) ⟨ht,hs⟩).tendsto
    rw [nhdsWithin_prod_eq] at hf
    exact hf.comp ((hT.comp tendsto_fst).prodMk tendsto_snd)
  · intro s hs
    have hf := (h.lift j (t,s) ⟨ht,hs⟩).tendsto
    rw [nhdsWithin_prod_eq,nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hs)] at hf
    have hs' : Tendsto (fun i : ι × ℝ => i.2) (L ×ˢ 𝓝[unit] s) (𝓝 s) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    simp only [lifted,ite_eq_left hs]
    refine (hf.comp ((hT.comp tendsto_fst).prodMk hs')).congr' ?_
    filter_upwards [hs'.eventually (isOpen_Ioo.mem_nhds hs)] with i hi
    exact (ite_eq_left hi).symm

end HeunSpectralTrees.LowContact.Motion
