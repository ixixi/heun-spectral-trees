module
public import HeunSpectralTrees.LowContact.Integrals
public import HeunSpectralTrees.LowContact.Pieces
public import HeunSpectralTrees.LowContact.Four
public import HeunSpectralTrees.LowContact.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Pulling the three off-axis factors back along a common ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real MeasureTheory Filter

variable {a θ A B c : ℝ} {P Q R : ℂ}

def slanted (θ : ℝ) (P : ℂ) := kernel 4 (P/turn θ)

def trio (θ : ℝ) (P Q R : ℂ) (t : ℝ) :=
  slanted θ P t * slanted θ Q t * slanted θ R t

theorem on_slanted (hp : Phase P a) (ha : θ < a) (ha' : a-θ < 2) :
    OnRay 4 B (slanted θ P) (fun z => δ P (z*turn θ)) := by
  have h := onRay_kernel (B := B) (k := 4) (hp.div (phase_turn θ))
    (sub_pos.mpr ha) ha'
  refine ⟨h.cont,fun t ht hu => ?_⟩
  have e : δ (P/turn θ) (t:ℂ) = δ P (t*turn θ) := by
    unfold δ
    rw [div_div_eq_mul_div]
  rw [← e]
  exact h.phase t ht hu

theorem Cut.oblique {r : ℝ} {f : ℂ → ℝ}
    (h : Cut 0 A B (fun p => f (p*turn θ)) r) : Cut θ A B f r := by
  obtain ⟨z,hz,hl,hu,hr⟩ := h
  exact ⟨z*turn θ,by simpa using phase_mul hz (phase_turn θ),
    by simpa [norm_mul,norm_turn] using hl,by simpa [norm_mul,norm_turn] using hu,hr⟩

theorem trio_width (hp : Separate (turn θ) P) (hq : Q ≠ 0) (hr : R ≠ 0) :
    ∃ l u, u-l < 3 ∧ ∀ z, Phase z θ →
      l ≤ δ P z+δ Q z+δ R z ∧ δ P z+δ Q z+δ R z ≤ u := by
  obtain ⟨p,he⟩ := radial_band (separate_ne hp) (turn_ne θ)
  obtain ⟨q,_⟩ := radial_band hq (turn_ne θ)
  obtain ⟨r,_⟩ := radial_band hr (turn_ne θ)
  refine ⟨p.l+q.l+r.l,p.u+q.u+r.u,by linarith [he hp,q.width,r.width],?_⟩
  intro z hz
  have h := norm_pos_iff.mpr hz.1
  rw [hz.2]
  constructor <;> linarith [(p.holds _ h).1,(p.holds _ h).2,(q.holds _ h).1,
    (q.holds _ h).2,(r.holds _ h).1,(r.holds _ h).2]

theorem oblique_jump {F : ℝ → ℂ} {f : ℂ → ℝ}
    (ha : 0 < A) (hab : A < B)
    (h : OnRay 4 B F (fun z => f (z*turn θ)))
    (hw : ∃ l u, u-l < 3 ∧ ∀ z, Phase z θ → l ≤ f z ∧ f z ≤ u)
    (hc : c=1 ∨ c= -1) :
    ∃ a e, ∃ h : Jump 4 a e (Cut θ 0 A f) (Cut θ A B (fun p => f p+c)),
      h.z = prefixW 4 A B F ∧ h.w = tailW 4 A B c F := by
  obtain ⟨l,u,hlu,hh⟩ := hw
  have hf := opening_phase ha hab h
  have hg := second_phase (c := c) ha hab h
  refine integral_jump (l := l+min 0 c) (u := u+max 0 c) (by norm_num)
    (opening_integrable (by norm_num) ha hab h) (second_integrable (by norm_num) ha hab h)
    (hf.mono fun t ht => ⟨ht.1,ht.2.oblique⟩)
    (hg.mono fun t ht => ⟨ht.1,Cut.oblique (f := fun p => f p+c) ht.2⟩) ?_ ?_ ?_
  · rintro _ ⟨p,hp,_,_,rfl⟩
    constructor <;> linarith [hh p hp,min_le_left 0 c,le_max_left 0 c]
  · rintro _ ⟨p,hp,_,_,rfl⟩
    constructor <;> linarith [hh p hp,min_le_right 0 c,le_max_right 0 c]
  · rcases hc with rfl|rfl <;> norm_num <;> linarith

end HeunSpectralTrees.LowContact
