module

public import HeunSpectralTrees.Main.ArmPath
import Mathlib.Tactic.Linarith

/-! # Contributions at the two ends of an arbitrary subdivision edge -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V s : Set ℂ} {x : ℝ}

def Piece.left (e : Piece k Q μ V s) : ℝ :=
  e.g.turn e.i - cumulative μ (e.g.z e.i) e.a

def Piece.right (e : Piece k Q μ V s) : ℝ :=
  1 - (e.g.turn e.i - cumulative μ (e.g.z e.i) e.b)

theorem Piece.inner (e : Piece k Q μ V s) (hx : x ∈ Ioo 0 1) :
    stretch e.a e.b x ∈ Ioo e.a e.b :=
  ⟨by simpa using stretch_strict e.hab hx.1,by simpa using stretch_strict e.hab hx.2⟩

theorem Piece.gap (e : Piece k Q μ V s) (hx : x ∈ Ioo 0 1) :
    isGap k Q (e.path.z x)
      (e.g.turn e.i - cumulative μ (e.g.z e.i) (stretch e.a e.b x)) :=
  e.g.gap _ _ ⟨e.ha.1.1.trans_lt (e.inner hx).1,
    ((e.inner hx).2.trans_le e.hb.1.2).trans e.g.cut.2⟩

variable [IsFiniteMeasure μ] [NullSingletonClass μ]

theorem Piece.left_law (e : Piece k Q μ V s) (hx : x ∈ Ioo 0 1) :
    isGap k Q (e.path.z x) (e.left - cumulative μ e.path.z x) := by
  have hh := e.inner hx

  have he : cumulative μ e.path.z x =
      μ.real (e.g.z e.i '' Icc e.a (stretch e.a e.b x)) := by
    change μ.real ((e.g.z e.i ∘ stretch e.a e.b) '' Icc 0 x) = _
    rw [Set.image_comp,stretch_image e.hab hx.1.le]
  rw [he,Piece.left,sub_sub,← cumulative_add (e.g.star.continuous e.i) (e.g.star.injective e.i)
    e.ha.1.1 hh.1.le ((hh.2.trans_le e.hb.1.2).trans e.g.cut.2)]
  exact e.gap hx

theorem Piece.right_law (e : Piece k Q μ V s) (hx : x ∈ Ioo 0 1)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    isGap k Q (e.path.reverse.z x) (e.right - cumulative μ e.path.reverse.z x) := by
  have hy : 1-x ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
  have hh := e.inner hy
  let f (u : ℝ) := stretch e.a e.b (1-u)
  have hf : StrictAnti f := fun _ _ h ↦ stretch_strict e.hab (sub_lt_sub_left h _)
  have hc : Continuous f := by unfold f stretch; fun_prop
  have he : cumulative μ e.path.reverse.z x =
      μ.real (e.g.z e.i '' Icc (stretch e.a e.b (1-x)) e.b) := by
    change μ.real ((e.g.z e.i ∘ f) '' Icc 0 x) = _
    rw [Set.image_comp,hc.continuousOn.image_Icc_of_antitoneOn hx.1.le
      (hf.antitone.antitoneOn _),show f 0 = e.b by simp [f]]
  rw [he,Piece.right,cumulative_add (e.g.star.continuous e.i) (e.g.star.injective e.i)
    (e.ha.1.1.trans hh.1.le) hh.2.le (e.hb.1.2.trans_lt e.g.cut.2)]
  convert (e.gap hy).rev hk hd hQ hm using 1
  · rfl
  ring

theorem Piece.mass_balance (e : Piece k Q μ V s) :
    e.left + e.right = 1 + μ.real s := by
  have h₁ : μ.real (e.g.z e.i '' Icc e.a e.b) = μ.real s := by
    apply measureReal_congr
    filter_upwards [((finite_singleton e.start).insert e.stop).countable.ae_notMem μ] with w hw
    apply propext
    refine ⟨?_,fun hx ↦ image_mono Ioo_subset_Icc_self (e.arc.le hx)⟩
    rintro ⟨u,hu,rfl⟩
    exact e.arc.ge ⟨u,⟨hu.1.lt_of_ne (fun h ↦ hw (Or.inr (congrArg _ h.symm))),
      hu.2.lt_of_ne (fun h ↦ hw (Or.inl (congrArg _ h)))⟩,rfl⟩
  rw [Piece.left,Piece.right,cumulative_add (e.g.star.continuous e.i) (e.g.star.injective e.i)
    e.ha.1.1 e.hab.le (e.hb.1.2.trans_lt e.g.cut.2),h₁]
  ring

end HeunSpectralTrees.Planar
