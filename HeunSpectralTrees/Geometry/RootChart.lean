module

public import HeunSpectralTrees.Geometry.RootUnion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial star at an arbitrary root, with the exact number of arms -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

open Selection
variable {f g : ℂ → ℂ} {b : ℂ}

variable {θ ε R x : ℝ} {F G₀ : ℂ}

variable {rs : Fin d → ℝ} {z : Fin d → ℝ → ℂ}

theorem RootInput.chart (H : RootInput k m Q P ξ) (hk : 1 < k)
    (ho : TipOrder k Q ξ d Γ α β) :
    ∃ r z, ArmChart k Q ξ d r z β ∧
      (∀ i x, x ∈ Ioo (0:ℝ) r → ‖z i x-ξ‖ = x) ∧
      ∀ i, Tendsto (fun x => unitDirection (z i x-ξ)) (𝓝[>] 0)
        (𝓝 (phase (tipMiddle α i))) := by
  choose R w hw using H.arm hk ho
  obtain ⟨r,hr,h⟩ := root_radius ho hw
  have hI (i) : Ioo (0:ℝ) r ⊆ Ioo 0 (R i) := fun _ hx => ⟨hx.1,(h _ hx).1 i⟩
  have hJ (i) : Ico (0:ℝ) r ⊆ Ico 0 (R i) := by
    intro x hx
    rcases hx.1.eq_or_lt with h₀|h₀
    · rw [← h₀]; exact ⟨le_rfl,(hw i).radius⟩
    exact ⟨h₀.le,(h _ ⟨h₀,hx.2⟩).1 i⟩
  refine ⟨r,fun i x => ξ+w i x,⟨ho.positive,hr,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i
    rw [(hw i).start,add_zero]
  · exact fun i => continuousOn_const.add ((hw i).continuous.mono (hJ i))
  · exact fun i x hx => analyticAt_const.add ((hw i).analytic x (hI i hx))
  · intro i x hx y hy he
    exact (hw i).injective (hJ i hx) (hJ i hy) (add_left_cancel he)
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro t ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have he' : w j y = w i x := add_left_cancel he
    have hxy : y = x := by
      rw [← (hw j).norm y (hI j hy),← (hw i).norm x (hI i hx),he']
    subst y
    exact hij ((h _ hx).2 he'.symm)
  · exact fun _ hs => H.cover ho hw hs.1
  · intro i
    obtain ⟨γ,δ,hp,hl⟩ := (hw i).pairs
    refine ⟨γ,δ,?_,fun g hg => Or.inl (hl g (eventually_iff_exists_mem.mpr
      ⟨Ioo 0 r,Ioo_mem_nhdsGT hr,hg⟩))⟩
    intro x hx
    have hd : deriv (fun y => ξ+w i y) x = deriv (w i) x :=
      (((hw i).analytic x (hI i hx)).differentiableAt.hasDerivAt.const_add ξ).deriv
    rw [hd]
    exact hp x (hI i hx)
  · intro i x hx
    simp only [add_sub_cancel_left,(hw i).norm x (hI i hx)]
  · intro i
    simp only [add_sub_cancel_left]
    exact (towardAngle_iff.mp (hw i).direction).2

theorem root_chart (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) (ξ : ℂ) (hq : Q.eval ξ = 0) :
    ∃ d r z θ, ArmChart k Q ξ d r z θ ∧ d = Nat.card {γ // IsShortestRay k Q ξ γ} := by
  have hk' : 0 < k := by omega
  obtain ⟨P,h,hp⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ.ne_zero ξ
  have H : RootInput k (Q.rootMultiplicity ξ) Q P ξ :=
    ⟨hk',hM ξ,hd,hQ,hM,h,fun e => hp (dvd_iff_isRoot.mpr e),
      (rootMultiplicity_pos hQ.ne_zero).mpr hq⟩
  obtain ⟨d,Γ,α,β,ho⟩ := tip_order hk' hd hQ hM ξ
  obtain ⟨r,z,hz,_⟩ := H.chart hk ho
  exact ⟨d,r,z,β,hz,by rw [← Nat.card_congr Γ,Nat.card_fin]⟩

end HeunSpectralTrees.Geometry
