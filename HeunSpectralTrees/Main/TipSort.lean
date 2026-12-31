module

public import HeunSpectralTrees.Main.TipOrder
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Sorting the rays at an arbitrary marked point -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Complex Filter Set Polynomial
open scoped Topology Real
variable {k d : ℕ} {Q : ℂ[X]} {ξ : ℂ}

theorem initial_labels (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) (ξ : ℂ) :
    Function.Injective (fun i : LocalRay k Q ξ ↦ initialDirection ξ i.val) ∧
      ∀ i : LocalRay k Q ξ, ‖initialDirection ξ i.val‖ = 1 := by
  obtain ⟨P,h,hp'⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ.ne_zero ξ
  have hp : P.eval ξ ≠ 0 := fun he ↦ hp' (dvd_iff_isRoot.mpr he)
  have hM := hm ξ
  have hh : Q.rootMultiplicity ξ + (k-Q.rootMultiplicity ξ+1) = k+1 := by omega
  obtain ⟨D,hD,hf⟩ := cancelled_labels hk hd hQ hm h hp hh
  have he (i : LocalRay k Q ξ) : initialDirection ξ i.val = D i :=
    (hf i).2.1.limUnder_eq
  refine ⟨fun i j hij ↦ hD ((he i).symm.trans (hij.trans (he j))),fun i ↦ ?_⟩
  rw [he i]
  exact norm_departureDirection hp (hf i).1

theorem turn_table_order {a : Fin d → ℝ}
    (h : ∀ i j, j < i → a i - a j ∈ Ioo 0 (2*π)) :
    TurnOrder d (turnTable a) := by
  have hpos : (0:ℝ) < 2*π := by positivity
  intro i hi j hj hij
  have h₁ := hij.trans_le hj.2
  have h₀ := Nat.zero_lt_of_lt h₁
  rcases hj.2.eq_or_lt with he|he
  · change j = d at he
    subst j
    rw [turn_wrap h₀]
    simp only [turnLift,turnTable,h₁,h₀,ite_true,dite_true]
    rw [← sub_lt_iff_lt_add',← sub_div,div_lt_one hpos]
    by_cases h' : i = 0
    · subst i; simpa using hpos
    exact (h ⟨i,h₁⟩ ⟨0,h₀⟩ (Nat.pos_of_ne_zero h')).2
  · simp only [turnLift,turnTable,h₁,he,ite_true,dite_true]
    exact (div_lt_div_iff_of_pos_right hpos).mpr
      (sub_pos.mp (h ⟨j,he⟩ ⟨i,h₁⟩ hij).1)

theorem turn_table_angle (a : Fin d → ℝ) (i : Fin d) :
    2*π*turnLift d (turnTable a) i.val = a i := by
  simp only [turnLift,turnTable,i.isLt,ite_true,dite_true,Fin.eta]
  exact mul_div_cancel₀ _ (by positivity)

theorem tip_order (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) (ξ : ℂ) :
    ∃ d, ∃ Γ : Fin d ≃ LocalRay k Q ξ, ∃ α β, TipOrder k Q ξ d Γ α β := by
  let Y := LocalRay k Q ξ
  obtain ⟨hn,hf,_⟩ := all_shortestRay_count hk hd hQ hm ξ
  have : Finite Y := hf
  let := Fintype.ofFinite Y
  let d := Fintype.card Y
  let ρ : Fin d ≃ Y := (Fintype.equivFin Y).symm
  let u := fun i : Y ↦ arg (initialDirection ξ i.val)
  let Γ := (Tuple.sort (u ∘ ρ)).trans ρ
  let a := u ∘ Γ
  obtain ⟨hi,h₁⟩ := initial_labels hk hd hQ hm ξ
  have ha (i : Fin d) : phase (a i) = initialDirection ξ (Γ i).val := unit_phase (h₁ _)
  have hs : StrictMono a := by
    have hh : Monotone a := Tuple.monotone_sort (u ∘ ρ)
    apply hh.strictMono_of_injective
    intro i j h
    exact Γ.injective (hi ((ha i).symm.trans ((congrArg phase h).trans (ha j))))
  have hh (i j : Fin d) (h : j < i) : a i - a j ∈ Ioo 0 (2*π) :=
    ⟨sub_pos.mpr (hs h),by
      have h₁ : a i ≤ π := arg_le_pi _
      have h₂ : -π < a j := neg_pi_lt_arg _
      linarith⟩
  choose b hb using fun i ↦ (Γ i).property.radial_angles hk hd hQ hm
    (a := a i) (by rw [ha]; exact (Γ i).property.initial_direction hk hd hQ hm)
  have hb' (i j : Fin d) (h : j < i) : b i - b j ∈ Ioo 0 (2*π) :=
    (hb i).order (hb j) (Γ i).property (Γ j).property hk hd hQ hm (hh i j h)
  refine ⟨d,Γ,turnTable a,turnTable b,Fintype.card_pos_iff.mpr hn,
    turn_table_order hh,turn_table_order hb',?_,?_⟩
  · intro i; rw [turn_table_angle,ha]
  · intro i; rw [turn_table_angle,(hb i).terminal (Γ i).property hk hd hQ hm]

end HeunSpectralTrees.Planar
