module

public import HeunSpectralTrees.Phase.Cells

@[expose] public section

/-! The comparison for one ordered pair of width intervals. -/

namespace HeunSpectralTrees.Phase.Cells

noncomputable section

def Limit (h : Bool) (T : ℕ → ℕ) (U : ℕ) :=
  ∀ i j : Fin 16, j ≤ i →
    T i * sing i + T j * (1000*Grid.tab h (lo j/20) - sing i) ≤ U*10^9

def Certified (k K U : ℕ) (h : Bool) : Prop :=
  ∃ T : ℕ → ℕ, (∀ i < 16, Cap k K i (T i)) ∧ Limit h T U

def mass (T : ℕ → ℕ) (i : ℕ) := (T i:ℝ)/10^6
def bound (h : Bool) (j : ℕ) := (Grid.tab h (lo j/20):ℝ)/1000

theorem limit_real {h : Bool} {T : ℕ → ℕ} {U i j : ℕ} (ok : Limit h T U)
    (hi : i < 16) (hj : j < 16) (he : j ≤ i) :
    mass T i*S i + mass T j*max 0 (bound h j-S i) ≤ (U:ℝ)/1000 := by
  let u : ℕ := 1000*Grid.tab h (lo j/20)-sing i
  have aux : (T i:ℝ)*sing i + (T j:ℝ)*u ≤ (U:ℝ)*10^9 := by
    exact_mod_cast ok ⟨i,hi⟩ ⟨j,hj⟩ he
  have hh : max 0 (bound h j-S i) ≤ (u:ℝ)/10^6 := by
    refine max_le (by positivity) ?_
    have hv : 1000*Grid.tab h (lo j/20) ≤ u+sing i := by unfold u; omega
    have hv' : (1000:ℝ)*Grid.tab h (lo j/20) ≤ (u:ℝ)+sing i := by exact_mod_cast hv
    unfold bound S
    linarith only [hv']
  have ht : 0 ≤ mass T j := by unfold mass; positivity
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh ht)) ?_
  unfold mass S
  linarith only [aux]

theorem mass_cell {k K i t m : ℕ} {a r : ℝ} (hk : k ≤ m) (hK : 0 < K) (h₀ : 0 < m)
    (h : Cap k K i t) (ha : 0 < a) (hc : InCell i a)
    (hr : r ≤ capT m ((K:ℝ)/4*a)) :
    r ≤ (t:ℝ)/10^6 := by
  have hv : 0 < (K:ℝ)/4*a := by positivity
  refine hr.trans ((capT_le h₀ hv ?_).trans (h m hk))
  have e := mul_le_mul_of_nonneg_left hc.2.2 (show 0 ≤ (K:ℝ) by positivity)
  unfold right at e
  linarith only [e]

theorem dual_cell {a b x y z : ℝ} {j : ℕ} {h : Bool} (hb : 0 < b) (hba : b ≤ a)
    (hs : a+b ≤ if h then 1/2 else 1) (hc : InCell j b) (ht : Slabs a b x y z) :
    ‖contrast a b x y z‖ ≤ bound h j := by
  have hg : ∀ j : Fin 16, lo j.val / 20 ≤ 19 := by decide +kernel
  refine phase_table hb hba hs (hg ⟨j,hc.1⟩) ?_ ht
  have e : ((lo j/20:ℕ):ℝ)*20 ≤ lo j := by exact_mod_cast Nat.div_mul_le_self (lo j) 20
  refine le_trans ?_ hc.2.1.le
  unfold left
  linarith only [e]

end
end HeunSpectralTrees.Phase.Cells
