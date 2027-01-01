module

public import HeunSpectralTrees.Finite.BoxCost
public import HeunSpectralTrees.Finite.BoxPolynomial

@[expose] public section

/-! # Soundness of the four-variable interval checker

The soundness theorem is independent of any particular successful
run. To use it for the unrestricted pointwise estimate one must still
supply the six finite subdivision proofs.
-/

namespace HeunSpectralTrees.Finite.High

namespace Datum

theorem accept_sound {x : Datum} {X : Box} (h : x.InBox X) (ha : x.c.accept X = true) :
    x.Estimate := by
  refine ⟨x.r2_lt,(mul_le_mul_iff_right₀ scale_pos_real).mp ?_⟩
  have hm : (0:ℝ) ≤ X.margin x.c := by exact_mod_cast (h.guard ha).2.2
  simp only [Box.margin,Int.cast_add,Int.cast_sub] at hm
  linarith only [hm,h.cost_bound ha,h.polynomial_bound]

theorem check_sound {x : Datum} {X : Box} {fuel : ℕ} (h : x.InBox X)
    (ha : X.check x.c.accept fuel = true) : x.Estimate :=
  Box.check_sound (p := x.p) (z := x.z) (D := x.D) (v := x.v)
    (fun _ hb => accept_sound ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2⟩)
    ⟨h.hp,h.hz,h.hD,h.hv⟩ ha

end Datum

def rootCheck (r : Fin 6) (fuel : ℕ) : Bool :=
  Box.check (constants r).accept fuel (constants r).initial

theorem root_sound {x : Datum} {fuel : ℕ} (h : rootCheck x.row fuel = true) :
    x.Estimate := Datum.check_sound x.in_initial h

theorem pointwise_of_roots (h : ∀ r : Fin 6, ∃ n, rootCheck r n = true)
    {k : ℕ} {p z D v : ℝ} (e : Domain k p z D v) :
    ∀ (r : Fin 6) (hr : (constants r).HasOrder k),
      (Datum.mk k p z D v r e hr).Estimate := by
  intro r hr
  obtain ⟨n,hn⟩ := h r
  exact root_sound (fuel := n) hn

end HeunSpectralTrees.Finite.High
