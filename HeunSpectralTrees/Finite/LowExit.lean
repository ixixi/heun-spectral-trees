module

public import HeunSpectralTrees.Finite.LowClosure
public import HeunSpectralTrees.LowContact.StockEvaluate
public import HeunSpectralTrees.Finite.LowFan

@[expose] public section

/-! # No new contact before returning to the original order -/

namespace HeunSpectralTrees.Finite

open LowRadial LowContact LowContact.Motion LowContact.Motion.Broken Transfer
open scoped Real

noncomputable section

namespace Low.Five

theorem interior : Interior := by
  intro q i b hg hu hd hp hs he
  have h : Closed b i q := ⟨hg,hu,hd,hs,he⟩
  have hy := h.no_triple hp
  obtain ⟨C,a,r,m,n,z,hc,ha,hr,hm,hn,hz,hA,hB,hX,hY,hZ⟩ := prescribed_values hg hp
  have hV : h.sector.valueB = C*(r+(1+Complex.I)*a) := by
    unfold Sector.valueB
    split
    · rename_i hx
      exact (exceptional_XB h hy hx.1 hx.2).2.symm.trans hB
    rename_i hx
    exact (h.value_B hy hx).symm.trans hB
  have hw := h.sector.persist h.ahead h.distinct hy hc ha hr hm hn hz
    (h.value_A.symm.trans hA) hV (h.value_Z.symm.trans hZ)
    (fun h₁ h₂ => (exceptional_XB h hy h₁ h₂).1.symm.trans hX)
    (fun h₁ => (h.value_Y (h₁.trans_lt hy)).symm.trans hY)
    (fun h₁ => exceptional_YX h hy h₁ hY hX)
  obtain ⟨hx,hy',hs',hγ⟩ := hw
  exact ⟨h.strict_sum hs',h.strict_chord hγ,h.all_separate hx hy'⟩

end Low.Five

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

theorem Cycle.low_physical (d : Cycle Γ) (h : Fan X Γ) (hd : PhysicalEquation X d)
    (hk : k = 3 ∨ k = 4) :
    Clockwise d.axisIntegral ∧ (∑ i, turns d.axisIntegral i = 2*π) ∧
      StrictPolygon (fun i => Selection.rayMoment (Γ i) 0) :=
  d.low_fan h hd hk (fun _ => Low.Five.interior)

theorem low_orientation (hk : k = 3 ∨ k = 4) : FullOrientation k :=
  low_orientation_of_interior hk (fun _ => Low.Five.interior)

theorem fourth_orientation : FullOrientation 4 :=
  low_orientation (Or.inr rfl)

end
end HeunSpectralTrees.Finite
