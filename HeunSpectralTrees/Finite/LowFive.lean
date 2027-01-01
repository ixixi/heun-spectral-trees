module

public import HeunSpectralTrees.Finite.LowOrdered

@[expose] public section

/-! # The order Y, X, B, A, Z after a crossing in degree four -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact.Motion.Broken Complex Set
open scoped Real ComplexConjugate

noncomputable section

abbrev Label := Fin (4+1)
abbrev ListOfLogs := Label → ℂ

def index (b : Bool) (i j : Label) : Label := if b then i+j-2 else i+3-j
def edge (b : Bool) (i j : Label) : Label := if b then index b i j else index b i (j+1)

def width (b : Bool) (i : Label) (q : ListOfLogs) (j : Label) :=
  LowRadial.gap q (edge b i j) / π

def limitSum (b : Bool) (i : Label) (q : ListOfLogs) :=
  3*width b i q 2 + 2*width b i q 1 + width b i q 0

def project (b : Bool) (i : Label) (q : ListOfLogs) :=
  (tips q (index b i 2) / tips q (index b i 3)).re

theorem edge_two (b : Bool) (i : Label) : edge b i 2 = i := by
  cases b <;> simp [edge,index]

theorem width_two (b : Bool) (i : Label) (q : ListOfLogs) :
    width b i q 2 = LowRadial.gap q i / π := by rw [width,edge_two]

theorem index_eq (b : Bool) (i : Label) :
    index b i 2 = (if b then i else i+1) ∧ index b i 3 = (if b then i+1 else i) := by
  revert b i
  decide +kernel

theorem width_cont (b : Bool) (i j : Label) {Q : ℝ → ListOfLogs} (hc : Continuous Q) :
    Continuous (fun t => width b i (Q t) j) :=
  (gap_continuous hc _).div_const _

theorem limitSum_cont (b : Bool) (i : Label) {Q : ℝ → ListOfLogs} (hc : Continuous Q) :
    Continuous (fun t => limitSum b i (Q t)) :=
  ((continuous_const.mul (width_cont b i 2 hc)).add
    (continuous_const.mul (width_cont b i 1 hc))).add (width_cont b i 0 hc)

theorem project_cont (b : Bool) (i : Label) {Q : ℝ → ListOfLogs} (hc : Continuous Q) :
    Continuous (fun t => project b i (Q t)) :=
  Complex.continuous_re.comp
    (((continuous_apply (index b i 2)).comp hc).cexp.div
    ((continuous_apply (index b i 3)).comp hc).cexp (fun _ => Complex.exp_ne_zero _))

variable {q : ListOfLogs} {i : Label}

theorem project_tie (b : Bool) (hz : LowRadial.gap q i = 0) :
    project b i (swapLog q i) =
      (if b then Real.exp ((q (i+1)).re - (q i).re)
       else Real.exp ((q i).re - (q (i+1)).re)) := by
  have hf := contact_of_gap hz
  have ht := (direction_iff (exp_ne_zero _)).mp hf
  obtain ⟨r,hr,he⟩ := ht
  have hn := congrArg norm he
  rw [norm_exp,norm_mul,norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hn
  rw [project,(index_eq b i).1,(index_eq b i).2]
  cases b
  · simp only [tips,swapLog_exp,Equiv.swap_apply_left,Equiv.swap_apply_right,
      Bool.false_eq_true,ite_false]
    rw [← inv_div,he,mul_div_cancel_right₀ _ (exp_ne_zero _),← ofReal_inv,ofReal_re,
      Real.exp_sub,hn,← inv_div,mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  simp only [tips,swapLog_exp,Equiv.swap_apply_left,Equiv.swap_apply_right,ite_true]
  rw [he,mul_div_cancel_right₀ _ (exp_ne_zero _),ofReal_re,
    Real.exp_sub,hn,mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

theorem nearer_iff (b : Bool) (hz : LowRadial.gap q i = 0) :
    Nearer b q i ↔ 1 < project b i (swapLog q i) := by
  rw [project_tie b hz]
  cases b <;> simp [Nearer,Real.one_lt_exp_iff]

theorem old_good (hz : LowRadial.gap q i = 0) (hg : Good (swapLog q i)) : Good q :=
  ⟨fun j => by rw [← gap_at_contact hz]; exact hg.bounds j,by
    intro a d h
    let σ := Equiv.swap i (i+1)
    apply σ.symm.injective
    apply hg.distinct
    simpa only [swapLog_exp,show Equiv.swap i (i+1) = σ from rfl,Equiv.apply_symm_apply] using h⟩

theorem nearer_of_weak (b : Bool) (hz : LowRadial.gap q i = 0)
    (hg : Good (swapLog q i)) (hp : 1 ≤ project b i (swapLog q i)) :
    Nearer b q i := by
  have hq := old_good hz hg
  obtain ⟨c,hc⟩ := nearer_case (by decide) hq hz
  rw [project_tie b hz] at hp
  cases b <;> cases c <;> simp only [Nearer,Bool.false_eq_true,ite_false,ite_true,
    Real.one_le_exp_iff,sub_nonneg] at hc hp ⊢ <;> linarith

end
end HeunSpectralTrees.Finite.Low.Five
