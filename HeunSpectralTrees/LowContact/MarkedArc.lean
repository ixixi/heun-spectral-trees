module
public import HeunSpectralTrees.LowContact.NearbyArcs
public import HeunSpectralTrees.LowContact.FinitePieces

/-! # Lifted paths with a finite set of marked parameters -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology

namespace Broken

open MeasureTheory
open scoped Interval

structure Track (k : ℕ) (q : ℂ → ℂ) (b : ℂ) (S : Set ℝ) (a : Arc) : Prop where
  cont : ContinuousOn a.z unit
  start : a.z 0 = 0
  finish : a.z 1 = b
  left : a.y 0 = 0
  right : a.y 1 = 0
  lift : ∀ s ∈ core, a.y s ≠ 0 → ContinuousAt a.y s
  deriv : ∀ s ∈ core, s ∉ S → HasDerivAt a.z (a.v s) s
  sheet : ∀ s ∈ unit, a.y s ^ k = q (a.z s)
  nz : ∀ s ∈ core, s ∉ S → a.y s ≠ 0
  int : IntegrableOn (fun s => a.v s*a.y s) core

variable {ι : Type*}

structure Follows (k : ℕ) (L : Filter ι) (Q : ι → ℂ → ℂ) (D : ι → ℂ)
    (A : ι → Arc) (a : Arc) (S : Set ℝ) : Prop where
  valid : ∀ᶠ i in L, ∃ U : Set ℝ, U.Finite ∧ Track k (Q i) (D i) U (A i)
  path : ∀ x ∈ unit, Tendsto (fun t : ι × ℝ => (A t.1).z t.2)
    (L ×ˢ 𝓝[unit] x) (𝓝 (a.z x))
  root : ∀ x ∈ core, x ∉ S → Tendsto (fun t : ι × ℝ => (A t.1).y t.2)
    (L ×ˢ 𝓝[unit] x) (𝓝 (a.y x))

variable {a : Arc} {k : ℕ} {S : Set ℝ} {q : ℂ → ℂ} {b : ℂ} {n : ℕ}

theorem Track.enlarge {U : Set ℝ} (ha : Track k q b S a) (he : S ⊆ U) :
    Track k q b U a :=
  ⟨ha.cont,ha.start,ha.finish,ha.left,ha.right,ha.lift,
    fun t ht hx => ha.deriv t ht (fun hs => hx (he hs)),ha.sheet,
    fun t ht hx => ha.nz t ht (fun hs => hx (he hs)),ha.int⟩

theorem Track.integrable (h : Track k q b S a) (n : ℕ) :
    IntervalIntegrable (a.density n) volume 0 1 := by
  have ht : IntervalIntegrable (fun s => a.v s * a.y s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h.int
  exact ht.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact h.cont.pow n)

theorem Track.increment {d : Patch} {F : ℂ → ℂ} (hS : S.Finite)
    (hF : ∀ z ∈ d.U, HasDerivAt F (d.coeff n z) z)
    (h : Track k q b S a) {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit)
    (hc : d.covers a (uIcc x y)) :
    a.prefix n y-a.prefix n x=d.eval F a y-d.eval F a x := by
  have hi : uIcc x y ⊆ unit := uIcc_subset_Icc hx hy
  have hh : ∀ t ∈ uIcc x y, a.y t ≠ 0 → ContinuousWithinAt a.y (uIcc x y) t := by
    intro t ht hn
    obtain ⟨ht₁,ht₂⟩ := hi ht
    have hm : t ∈ core :=
      ⟨lt_of_le_of_ne ht₁ fun e => hn (e ▸ h.left),lt_of_le_of_ne ht₂ fun e => hn (e.symm ▸ h.right)⟩
    exact (h.lift _ hm hn).continuousWithinAt
  have hG : ContinuousOn F d.U := fun z hz => (hF z hz).continuousAt.continuousWithinAt
  refine increment_split hS hx hy (W := d.eval F a) (hG.comp
    (d.continuous_coord (h.cont.mono hi) hh hc) fun t ht => d.maps _ _ (hc t ht)) (h.integrable n) ?_
  intro t ht hs
  have hm : t ∈ core := ⟨lt_of_le_of_lt (le_min hx.1 hy.1) ht.1,
    lt_of_lt_of_le ht.2 (max_le hx.2 hy.2)⟩
  exact d.pullback hF (h.deriv t hm hs) (h.lift t hm (h.nz t hm hs)) (h.nz t hm hs)
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun i h' => hc i (Ioo_subset_Icc_self h'))

end Broken

end HeunSpectralTrees.LowContact.Motion
