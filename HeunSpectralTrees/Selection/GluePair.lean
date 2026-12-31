module

public import HeunSpectralTrees.Selection.GlueSeam

/-!
# The sector between consecutive directions, considered as a two-ray cut
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Real Classical
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t x y : ℂ} {Γ : Bool → ℝ → ℂ}

def pairSector (Γ : Bool → ℝ → ℂ) : Set ℂ :=
  {z ∈ rayComplement Γ | turnValue (Γ true) z < turnValue (Γ false) z}

structure AdjacentPair (ξ : Fin (k+1) → ℂ) (t : ℂ) (Γ : Bool → ℝ → ℂ) : Prop where
  order : 2 ≤ k
  mult : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k
  mark : (rootPolynomial ξ).eval t ≠ 0
  ray : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i)
  gap : (crossedRoots ξ (Γ true) (Γ false)).card = 1

theorem AdjacentPair.pos (h : AdjacentPair ξ t Γ) : 0 < k :=
  lt_of_lt_of_le (by decide : 0 < 2) h.order

theorem AdjacentPair.injective (h : AdjacentPair ξ t Γ) : Function.Injective Γ := by
  have hn : Γ true ≠ Γ false := by
    intro he
    have hg := h.gap
    rw [he,crossedRoots_self] at hg
    contradiction
  intro i j
  cases i <;> cases j <;> simp [hn,Ne.symm hn]

theorem AdjacentPair.tip (h : AdjacentPair ξ t Γ) :
    ∃ l, ξ l ∈ pairSector Γ ∧ (∀ i, ξ i ∈ pairSector Γ → i = l) ∧
      ∃ y ∈ rayComplement Γ, y ∉ pairSector Γ := by
  obtain ⟨l,hl⟩ := Finset.card_eq_one.mp h.gap
  have hm (i) : ξ i ∈ pairSector Γ ↔ i = l := by
    have hx : ξ i ∈ rayComplement Γ := fun j ↦
      rank_root_off_ray (h.ray j) h.pos h.mult h.mark i
    rw [← Finset.mem_singleton,← hl]
    simp [pairSector,hx,crossedRoots]
  have hk := h.pos
  have hother : ∃ i : Fin (k+1), i ≠ l := by
    by_cases hh : l = 0
    · refine ⟨⟨1,by omega⟩,?_⟩
      rw [hh]
      exact fun he ↦ Nat.one_ne_zero (congrArg Fin.val he)
    · exact ⟨0,Ne.symm hh⟩
  obtain ⟨i,hi⟩ := hother
  exact ⟨l,(hm l).mpr rfl,fun i ↦ (hm i).mp,ξ i,
    fun j ↦ rank_root_off_ray (h.ray j) hk h.mult h.mark i,mt (hm i).mp hi⟩

theorem AdjacentPair.component (h : AdjacentPair ξ t Γ) (hx : x ∈ pairSector Γ) :
    connectedComponentIn (rayComplement Γ) x = pairSector Γ := by
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  obtain ⟨i,j,_,he⟩ := sector_identification h.ray h.injective h.pos hd hQ h.mult hx.1
  obtain ⟨a,b,c,d,hA,hC,hg⟩ := sector_pair (h.ray true) (h.ray false)
    (h.injective.ne (by decide)) h.pos hd hQ h.mult h.mark
  have hh := hA.order hC (h.ray true) (h.ray false) h.pos hd hQ h.mult hg
  have hu (z) (hz : z ∈ pairSector Γ) :
      turnValue (Γ true) z - turnValue (Γ false) z = b-d - 2*π :=
    (turnDifference_cases h.ray h.injective h.pos hd hQ h.mult hz.1 hA hC hg).resolve_left
      (by linarith [hh.1,hz.2])
  ext z
  constructor
  · intro hz
    have hu' := turnDifference_constant h.ray h.pos hd hQ h.mult hx.1 hz true false
    exact ⟨connectedComponentIn_subset _ _ hz,by linarith [hx.2]⟩
  · intro hz
    apply (he _ hz.1).mpr
    cases i <;> cases j <;> linarith [hu _ hz,hu _ hx]

theorem AdjacentPair.development (h : AdjacentPair ξ t Γ) :
    ∃ l B G, SectorDevelopment k (rootPolynomial ξ) t (ξ l) (pairSector Γ) B G := by
  obtain ⟨l,hl,hs,_⟩ := h.tip
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have hn := sector_no_holes h.ray h.injective h.pos hd hQ h.mult (ξ l)
  have ho := (open_rayComplement h.ray h.pos hd hQ h.mult).connectedComponentIn (x := ξ l)
  have hc := isPreconnected_connectedComponentIn (F := rayComplement Γ) (x := ξ l)
  rw [h.component hl] at hn ho hc
  exact ⟨l,develop_component h.order ho hc hn (fun h' ↦ h'.1 true ⟨0,(h.ray true).1 _ le_rfl⟩)
    hl hs⟩

theorem AdjacentPair.edge (h : AdjacentPair ξ t Γ) (i : Bool) (s : ℝ) (hs : 0 < s) :
    Γ i s ∈ closure (pairSector Γ) ∧ SidePatch (pairSector Γ) (Γ i s) := by
  obtain ⟨l,hl,_,y,hy,hy'⟩ := h.tip
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have hx := pair_incident h.ray h.injective h.pos hd hQ h.mult hl.1 i s hs
  have hxy := pair_incident h.ray h.injective h.pos hd hQ h.mult hy i s hs
  obtain ⟨F,h₀,hF,hn,he⟩ := straight_complement (i := i) h.ray h.injective h.pos hd hQ h.mult hs
  rw [← h.component hl]
  refine ⟨hx,straight_side (open_rayComplement h.ray h.pos hd hQ h.mult)
    h₀ hF hn he hx hxy ?_⟩
  intro heq
  apply hy'
  rw [← h.component hl,heq]
  exact mem_connectedComponentIn hy

theorem AdjacentPair.seam_constants (h : AdjacentPair ξ t Γ) {a : ℂ} {B G : ℂ → ℂ}
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G) :
    ∃ c : Bool → ℂ, ∀ i u, 0 < u →
      innerTrace (pairSector Γ) (tipField a B G) (Γ i u) / deriv (Γ i) u = (u:ℂ) + c i := by
  choose c hc using fun i ↦ hd.seam (h.ray i) h.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) h.mult (fun s hs ↦ (h.edge i s hs).1) (fun s hs ↦ (h.edge i s hs).2)
  exact ⟨c,hc⟩

end HeunSpectralTrees.Selection
