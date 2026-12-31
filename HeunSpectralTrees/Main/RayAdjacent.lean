module

public import HeunSpectralTrees.Main.RayPassage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Open circular arcs between neighboring rays contain no ray of the family -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Set Filter Topology Complex
open scoped Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {l : Filter ℝ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {i j : ι} {a b : ι → ℝ}
variable {θ : ι → ℝ → ℝ}

structure Adjacent (a : ι → ℝ) (i j : ι) : Prop where
  rise : a j - a i ∈ Ioo 0 (2*π)
  rest : ∀ m, m ≠ i → m ≠ j →
    a m - a j ∈ Ioo 0 (2*π) ∧ a m - a i ∈ Ioo 0 (2*π)

omit [Fintype ι] in
theorem Adjacent.transfer (ha : Adjacent a i j)
    (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (h : ∀ i, RadialAngles (Γ i) t (a i) (b i)) : Adjacent b i j := by
  refine ⟨(h j).order (h i) (hγ j) (hγ i) hk hd hQ hm ha.rise,?_⟩
  intro m hm' hm''
  have he := ha.rest m hm' hm''
  exact ⟨(h m).order (h j) (hγ m) (hγ j) hk hd hQ hm he.1,
    (h m).order (h i) (hγ m) (hγ i) hk hd hQ hm he.2⟩

theorem Adjacent.stable (ha : Adjacent a i j)
    (h : ∀ m, Tendsto (θ m) l (𝓝 (a m))) :
    ∀ᶠ r in l, Adjacent (fun m => θ m r) i j := by
  have hh (u v : ι) (huv : a v-a u ∈ Ioo 0 (2*π)) :
      ∀ᶠ r in l, θ v r-θ u r ∈ Ioo 0 (2*π) :=
    ((h v).sub (h u)).eventually (isOpen_Ioo.mem_nhds huv)
  have hr : ∀ᶠ r in l, ∀ m, m ≠ i → m ≠ j →
      θ m r - θ j r ∈ Ioo 0 (2*π) ∧ θ m r - θ i r ∈ Ioo 0 (2*π) := by
    apply eventually_all.mpr
    intro m
    by_cases hi : m = i
    · simp [hi]
    by_cases hj : m = j
    · simp [hj]
    have e := ha.rest m hi hj
    exact ((hh _ _ e.1).and (hh _ _ e.2)).mono fun _ h' _ _ => h'
  exact ((hh _ _ ha.rise).and hr).mono fun _ h' => ⟨h'.1,h'.2⟩

omit [Fintype ι] in
theorem Adjacent.empty (ha : Adjacent a i j)
    {x : ℝ} (hx : x ∈ Ioo (a i) (a j)) (m : ι) : phase x ≠ phase (a m) := by
  by_cases hi : m = i
  · subst m
    exact phase_gap_ne ⟨sub_pos.mpr hx.1,by linarith [hx.2,ha.rise.2]⟩
  by_cases hj : m = j
  · subst m
    exact (phase_gap_ne (a := a j) (b := x) ⟨sub_pos.mpr hx.2,by linarith [hx.1,ha.rise.2]⟩).symm
  have he := ha.rest m hi hj
  exact (phase_gap_ne (a := a m) (b := x)
    ⟨by linarith [he.1.1,hx.2],by linarith [he.2.2,hx.1]⟩).symm

omit [Fintype ι] in
theorem Adjacent.arc (ha : Adjacent a i j)
    (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    {r : ℝ} (h : ∀ m, SimpleCrossing (Γ m) t r ∧
      turnPoint t r (a m) = Γ m (crossingTime (Γ m) t r)) :
    ∀ θ ∈ Ioo (a i) (a j), ∀ m, turnPoint t r θ ∉ range (Γ m) := by
  intro θ hθ m
  rintro ⟨s,hs⟩
  have hr := (h m).1.1
  have he : ‖Γ m s - t‖ = r := hs.symm ▸ turn_radius t θ hr
  have hs' : 0 < s := by
    by_contra! h'
    rw [(hγ m).1 s h',sub_self,norm_zero] at he
    exact hr.ne he
  rw [(h m).1.2.2.2.2 s hs' he, ←(h m).2] at hs
  unfold turnPoint at hs
  exact ha.empty hθ m (mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') (add_left_cancel hs.symm))

end HeunSpectralTrees.Energy
