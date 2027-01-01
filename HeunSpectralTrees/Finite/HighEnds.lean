module

public import HeunSpectralTrees.Finite.HighPrimitive

@[expose] public section

/-! # Limits of the probability tail and the corrected primitive -/

namespace HeunSpectralTrees.Finite.High

open Filter Topology

noncomputable section

variable {k : ℕ}

structure Ends (s : ℝ → Profile k) : Prop where
  pBot : Tendsto (fun t => (s t).p) atBot (𝓝 (P k))
  HBot : Tendsto (fun t => (s t).H) atBot (𝓝 0)
  RBot : Tendsto (fun t => (s t).R) atBot (𝓝 ((k:ℝ)+1))
  pTop : Tendsto (fun t => (s t).p) atTop (𝓝 0)
  HTop : Tendsto (fun t => (s t).H) atTop (𝓝 0)
  RTop : Tendsto (fun t => (s t).R) atTop (𝓝 0)

def endValue (c : Coefficients) (k : ℕ) (a : ℝ) :=
  c.f₁ (P k)+c.f₂ (P k)+4/27*a*P k

theorem correction_limit {s : ℝ → Profile k} (c : Coefficients) {l : Filter ℝ} {p G H : ℝ}
    (hp : Tendsto (fun t => (s t).p) l (𝓝 p))
    (hG : Tendsto (fun t => (s t).G) l (𝓝 G))
    (hH : Tendsto (fun t => (s t).H) l (𝓝 H)) :
    Tendsto (correction s c) l (𝓝 (G*c.f₁ p+G^2*c.f₂ p+
      H*(1-p)*(P k-p)*((c.i:ℝ)/1000+(c.j:ℝ)/1000*G))) := by
  have h₁ : Continuous c.f₁ := by unfold Coefficients.f₁ quadratic; fun_prop
  have h₂ : Continuous c.f₂ := by unfold Coefficients.f₂ quadratic; fun_prop
  exact ((hG.mul ((h₁.tendsto p).comp hp)).add ((hG.pow 2).mul ((h₂.tendsto p).comp hp))).add
    (((hH.mul (tendsto_const_nhds.sub hp)).mul (tendsto_const_nhds.sub hp)).mul
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hG)))

namespace Ends

variable {s : ℝ → Profile k} (h : Ends s)

include h

theorem G_top : Tendsto (fun t => (s t).G) atTop (𝓝 0) := by
  have hD : Tendsto (fun t => (s t).D) atTop (𝓝 0) := by
    simpa [Profile.D] using h.HTop.add (h.RTop.mul_const (invN k))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD
    (fun t => (s t).hG.le) (fun t => (s t).G_le_D)

theorem G_bot : Tendsto (fun t => (s t).G) atBot (𝓝 1) := by
  have hk : (0:ℝ) < k := by exact_mod_cast ((by decide : (0:ℕ) < 5).trans_le (s 0).hk)
  have hP : 0 < P k := by unfold P; positivity
  have h1 : (0:ℝ)-((k:ℝ)+1)*(1-P k)/P k = 1 := by
    unfold P
    field_simp
    ring
  rw [← h1]
  exact h.HBot.sub ((h.RBot.mul (tendsto_const_nhds.sub h.pBot)).div h.pBot hP.ne')

theorem primitive_bot (c : Coefficients) (a : ℝ) :
    Tendsto (primitive s c a) atBot (𝓝 (-endValue c k a)) := by
  have hp := (correction_limit c h.pBot h.G_bot h.HBot).neg.sub
    (h.pBot.const_mul (4/27*a))
  unfold primitive
  simpa [endValue,neg_add_rev,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
    using hp

theorem primitive_top (c : Coefficients) (a : ℝ) :
    Tendsto (primitive s c a) atTop (𝓝 0) := by
  have hp := (correction_limit c h.pTop h.G_top h.HTop).neg.sub
    (h.pTop.const_mul (4/27*a))
  unfold primitive
  simpa using hp

end Ends
end
end HeunSpectralTrees.Finite.High
