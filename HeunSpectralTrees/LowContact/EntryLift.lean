module

public import HeunSpectralTrees.LowContact.EntryValues
public import HeunSpectralTrees.Finite.LowEquations

@[expose] public section

/-! # Lift identities for the actual exchanged periods -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low Finite.Low.Five
variable {b : Bool} {i j : Pole} {q : Pole → ℂ}

def fourLifts (s : Sector) (V : Pole → ℂ) : Prop :=
  let e := liftError 4 0 (V 3)
  liftError 4 (-s.x) (V 1) = e-2+5*s.x ∧
  liftError 4 (-s.y) (V 0) = e-4+5*s.y ∧
  liftError 4 s.u (V 4) = e+4-5*s.u ∧
  liftError 4 (-s.d) (V 2) = e+principal (V 2/V 3)+5*s.d

theorem ZeroGap.identities (h : ZeroGap b i q) (hp : Prescribed (some (b,i)) q) :
    fourLifts h.frame (value b i q) := by
  obtain ⟨C,a,r,m,n,z,hc,ha,hr,hm,hn,hz,hA,hB,hX,hY,hZ⟩ := prescribed_values h.good hp
  have he := h.AB.1.symm.trans hA
  have hf := h.AB.2.symm.trans hB
  have hg : h.frame.entrance+h.frame.past=Complex.I*C*r := by
    unfold Sector.entrance Sector.past
    rw [bypass_four]
    change h.frame.entrance+Complex.I*((h.frame.entrance+h.frame.present)-h.frame.entrance)=_
    rw [hf,he]
    linear_combination C*(a:ℂ)*Complex.I_sq
  unfold fourLifts
  rw [h.AB.1,h.AB.2,h.Z_value]
  exact h.frame.entry_relations h.zero h.x_pos hc ha hr hm hn hz he hg hX hY
    (h.Z_value.symm.trans hZ)

end Broken
end HeunSpectralTrees.LowContact.Motion
