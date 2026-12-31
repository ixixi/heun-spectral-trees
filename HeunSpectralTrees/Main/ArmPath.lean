module

public import HeunSpectralTrees.Main.ArmSubdivision
import Mathlib.Tactic.Linarith

/-! # Orienting each open edge from either end -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V s : Set ℂ} {p q : ℂ} {a b : ℝ}

structure Arc (s : Set ℂ) (p q : ℂ) where
  z : ℝ → ℂ
  cont : ContinuousOn z (Icc 0 1)
  inj : InjOn z (Icc 0 1)
  arc : z '' Ioo 0 1 = s
  first : z 0 = p
  last : z 1 = q

def Arc.reverse (f : Arc s p q) : Arc s q p where
  z := fun x ↦ f.z (1-x)
  cont := f.cont.comp (by fun_prop : ContinuousOn (fun x : ℝ ↦ 1-x) (Icc 0 1))
    (fun _ h ↦ ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩)
  inj := by
    intro x hx y hy he
    exact sub_right_inj.mp (f.inj
      ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
      ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩ he)
  arc := by
    conv => rhs; rw [← f.arc]
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨1-x,⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨1-x,⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩,by simp⟩
  first := by simpa using f.last
  last := by simpa using f.first

def stretch (a b x : ℝ) : ℝ := a + (b-a)*x

@[simp] theorem stretch_zero (a b : ℝ) : stretch a b 0 = a := by simp [stretch]
@[simp] theorem stretch_one (a b : ℝ) : stretch a b 1 = b := by simp [stretch]

theorem stretch_strict (h : a < b) : StrictMono (stretch a b) :=
  fun _ _ hx ↦ add_lt_add_right (mul_lt_mul_of_pos_left hx (sub_pos.mpr h)) _

theorem stretch_maps (h : a < b) :
    MapsTo (stretch a b) (Icc 0 1) (Icc a b) := by
  intro x hx
  exact ⟨by simpa using (stretch_strict h).monotone hx.1,
    by simpa using (stretch_strict h).monotone hx.2⟩

theorem stretch_image (h : a < b) {x : ℝ} (hx : 0 ≤ x) :
    stretch a b '' Icc 0 x = Icc a (stretch a b x) := by
  have hc : Continuous (stretch a b) := by unfold stretch; fun_prop
  rw [hc.continuousOn.image_Icc_of_monotoneOn hx ((stretch_strict h).monotone.monotoneOn _),
    stretch_zero]

theorem Piece.injective (e : Piece k Q μ V s) :
    InjOn (e.g.z e.i) (Icc e.a e.b) :=
  by
    apply (e.g.star.injective e.i).mono
    intro x hx
    exact ⟨e.ha.1.1.trans hx.1,(hx.2.trans e.hb.1.2).trans_lt e.g.cut.2⟩

def Piece.path (e : Piece k Q μ V s) : Arc s e.start e.stop where
  z := e.g.z e.i ∘ stretch e.a e.b
  cont := e.continuous.comp (by unfold stretch; fun_prop) (stretch_maps e.hab)
  inj := e.injective.comp (stretch_strict e.hab).injective.injOn (stretch_maps e.hab)
  arc := by
    have hc : Continuous (stretch e.a e.b) := by unfold stretch; fun_prop
    rw [Set.image_comp,hc.continuousOn.image_Ioo_of_strictMonoOn zero_le_one
      ((stretch_strict e.hab).strictMonoOn _),stretch_zero,stretch_one]
    exact e.arc.symm
  first := by simp [Piece.start]
  last := by simp [Piece.stop]

end HeunSpectralTrees.Planar
