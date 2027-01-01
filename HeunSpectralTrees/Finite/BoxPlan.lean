module

public import HeunSpectralTrees.Finite.BoxSound

@[expose] public section

/-! # Checking an externally suggested subdivision

Read the least significant bits first. A 1 is a leaf, and a 0 followed
by two coordinate bits is a split, with the upper child first. The checker
accepts a leaf only by the ordinary interval test. A branch requires both
closed children. Neither the generator nor the choice of axes is trusted.
-/

namespace HeunSpectralTrees.Finite.High

namespace Plan

def axis (bits : ℕ) : Fin 4 := ⟨bits/2%4,Nat.mod_lt _ (by decide)⟩

def read (accept : Box → Bool) : ℕ → ℕ → Box → Option ℕ
  | 0, _, _ => none
  | n+1, bits, X =>
    if bits%2 = 1 then
      if accept X then some (bits/2) else none
    else
      match read accept n (bits/8) (X.modify (axis bits) Interval.upper) with
      | none => none
      | some rest => read accept n rest (X.modify (axis bits) Interval.lower)

theorem read_sound {accept : Box → Bool} {p z D v : ℝ} {C : Prop}
    (leaf : ∀ b : Box, b.Covers p z D v → accept b = true → C)
    {fuel bits tail : ℕ} {X : Box} (h : X.Covers p z D v)
    (ha : read accept fuel bits X = some tail) : C := by
  induction fuel generalizing X bits tail with
  | zero => contradiction
  | succ n ih =>
    rw [read] at ha
    split at ha
    · split at ha
      next e => exact leaf X h e
      next => contradiction
    · split at ha
      next => contradiction
      next rest hrest =>
        rcases Box.split_covers h (axis bits) with hu|hl
        · exact ih hu hrest
        · exact ih hl ha

end Plan

def Verified (r : Fin 6) (X : Box) : Prop :=
  ∀ x : Datum, x.row = r → x.InBox X → x.Estimate

namespace Verified

variable {r : Fin 6} {X : Box}

theorem packed {fuel bits : ℕ} (h : Plan.read (constants r).accept fuel bits X = some 0) :
    Verified r X := by
  intro x hr hx
  subst r
  exact Plan.read_sound (p := x.p) (z := x.z) (D := x.D) (v := x.v)
    (fun _ hb => Datum.accept_sound ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2⟩)
    ⟨hx.hp,hx.hz,hx.hD,hx.hv⟩ h

theorem join (i : Fin 4)
    (hu : Verified r (X.modify i Interval.upper)) (hl : Verified r (X.modify i Interval.lower)) :
    Verified r X := by
  intro x hr hx
  have h : X.Covers x.p x.z x.D x.v := ⟨hx.hp,hx.hz,hx.hD,hx.hv⟩
  rcases Box.split_covers h i with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · exact hu x hr ⟨a,b,c,d⟩
  · exact hl x hr ⟨a,b,c,d⟩

theorem initial {x : Datum} (h : Verified x.row (constants x.row).initial) : x.Estimate :=
  h x rfl x.in_initial

end Verified

end HeunSpectralTrees.Finite.High
