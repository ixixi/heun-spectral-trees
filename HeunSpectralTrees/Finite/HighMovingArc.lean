module

public import HeunSpectralTrees.Finite.HighSectorParts
public import HeunSpectralTrees.Finite.HighLeibniz

@[expose] public section

/-! # Angular mean on the two sides of a seam -/

namespace HeunSpectralTrees.Finite.High.Transported

open Real MeasureTheory Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l} (u : Transported v)

def arc (a : ℝ) (w : ℝ → ℝ) (s : ℝ) := ∫ y in a..a+w s, u.turnValue s y
def jump (a : ℝ) (w : ℝ → ℝ) (s : ℝ) := u.turnValue s (a+w s)-u.turnValue s a
def averageAt (w : ℝ → ℝ) (s : ℝ) := Phase.angularMean (w s) (u.G s)

theorem darc (t a h : ℝ) {w : ℝ → ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : a+w t ∈ Icc (0:ℝ) 1)
    (hc : Continuous w) (hd : HasDerivAt w (-h*w t) t)
    (hv : ∀ y ∈ uIcc a (a+w t), v.v t (2*π*y) = h*(2*π*(y-a))) :
    HasDerivAt (u.arc a w)
      ((1-(h:ℂ))*u.arc a w t-Complex.I/(2*π)*u.jump a w t) t := by
  have h₀ := u.leibniz t (B := fun y => a+w y) ha hb (continuous_const.add hc)
    (hd.const_add a)
  have he := u.sector_parts t a (a+w t) h ha hb hv
  convert h₀ using 1
  · rfl
  unfold edgePrimitive at he
  unfold arc jump
  rw [Complex.real_smul]
  push_cast at he ⊢
  linear_combination -he

theorem arc_eq (a : ℝ) (w : ℝ → ℝ) (ha : a = 0 ∨ a = 1) (t : ℝ) :
    u.arc a w t = (w t:ℂ)*u.averageAt w t := by
  have he : u.averageAt w t = ∫ y in (0:ℝ)..1, u.turnValue t (a+w t*y) := by
    unfold averageAt Phase.angularMean
    apply intervalIntegral.integral_congr
    intro y _
    unfold turnValue
    dsimp only
    rcases ha with rfl|rfl
    · rw [zero_add,mul_assoc]
    · rw [mul_add,mul_one,add_comm,u.periodic,mul_assoc]
  rw [he,← Complex.real_smul,intervalIntegral.smul_integral_comp_add_mul,
    mul_zero,add_zero,mul_one,arc]

theorem daverage (t a h : ℝ) {w : ℝ → ℝ}
    (ha : a = 0 ∨ a = 1) (hb : a+w t ∈ Icc (0:ℝ) 1)
    (hc : Continuous w) (hd : HasDerivAt w (-h*w t) t)
    (hw : ∀ s, w s ≠ 0)
    (hv : ∀ y ∈ uIcc a (a+w t), v.v t (2*π*y) = h*(2*π*(y-a))) :
    HasDerivAt (u.averageAt w)
      (u.averageAt w t-Complex.I/(2*π*(w t:ℂ))*u.jump a w t) t := by
  have ha' : a ∈ Icc (0:ℝ) 1 := by rcases ha with rfl|rfl <;> simp
  have hn (s : ℝ) : (w s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw s)
  convert (u.darc t a h ha' hb hc hd hv).fun_div hd.ofReal_comp (hn t) using 1
  · funext s
    rw [u.arc_eq a w ha,mul_div_cancel_left₀ _ (hn s)]
  · rw [u.arc_eq a w ha]
    push_cast
    have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    have := hn t
    field_simp
    ring

end
end HeunSpectralTrees.Finite.High.Transported
