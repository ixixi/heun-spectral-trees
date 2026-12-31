module
public import HeunSpectralTrees.LowContact.MarkedChoice
import Mathlib.Tactic.LinearCombination

/-! # Matching primitives at marked crossings -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology Interval
namespace Broken

variable {ι : Type*} {L : Filter ι} {k : ℕ} {Q G : ι → ℂ → ℂ} {D E : ι → ℂ}
  {A B : ι → Arc} {a : Arc} {x : ℝ} {p v : ℂ} {V : Set (ℂ × ℂ)} {d : ι → Patch} {S : Set ℝ}


def anti (d : Patch) (n : ℕ) := (d.has_primitive n).choose

def gap (d : Patch) (a b : Arc) (x : ℝ) (n : ℕ) :=
  a.prefix n x-b.prefix n x - (d.eval (anti d n) a x - d.eval (anti d n) b x)

def corrected (k : ℕ) (q : ℂ → ℂ) (a b : Arc) (x : ℝ) (n : ℕ) :=
  a.prefix n x-b.prefix n x-bridge k q a b x n

theorem gap_grid {d : Patch} {x y : ℝ} {a b : Arc} {q : ℂ → ℂ} {z : ℂ}
    (hS : S.Finite) (ha : Track k q z S a) (hb : Track k q z S b)
    (hx : x ∈ unit) (hy : y ∈ unit) (ha' : d.covers a (uIcc x y))
    (hb' : d.covers b (uIcc x y)) (n : ℕ) : gap d a b x n=gap d a b y n := by
  have hf : ∀ z ∈ d.U, HasDerivAt (anti d n) (d.coeff n z) z := (d.has_primitive n).choose_spec
  have he := ha.increment hS hf hx hy ha'
  have he' := hb.increment hS hf hx hy hb'
  unfold gap
  linear_combination -he + he'

theorem gap_eq {d : Patch} {a b : Arc} {q : ℂ → ℂ}
    (h : d.matches a b x (bridge k q a b x)) (n : ℕ) :
    gap d a b x n=corrected k q a b x n := by
  rw [corrected,h n _ (d.has_primitive n).choose_spec];rfl

theorem gap_zero {d : Patch} {a b : Arc} {q : ℂ → ℂ} {z : ℂ}
    (ha : Track k q z S a) (hb : Track k q z S b) (n : ℕ) :
    gap d a b 0 n=0 := by
  simp [gap,Arc.prefix,Patch.eval,ha.start,hb.start,ha.left,hb.left]

theorem gap_one {d : Patch} {a b : Arc} {q : ℂ → ℂ} {z : ℂ}
    (ha : Track k q z S a) (hb : Track k q z S b) (n : ℕ) :
    gap d a b 1 n=a.value n-b.value n := by
  simp [gap,Arc.full,Patch.eval,ha.finish,hb.finish,ha.right,hb.right]

theorem off_marks (hS : S.Finite) (x : ℝ) : ∀ᶠ y in 𝓝[unit] x, x=y ∨ y ∉ S := by
  have h := (hS.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (x := x) (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h] with y hy
  exact or_iff_not_imp_left.mpr fun e he => hy ⟨he,fun g => e (Eq.symm g)⟩


end Broken
end HeunSpectralTrees.LowContact.Motion
