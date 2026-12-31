import Mathlib

/-! Double counting for the endpoint and the next band.
The geometric fiber sizes and the perspective change are explicit inputs.
All identities count individual sets, not equivalence classes. -/
open Finset
open scoped Classical

namespace PaleyIncidence

variable {X Y : Type*}

/-- A map with constant fibers is counted in the direction of the map. -/
theorem uniform (records : Finset X) (targets : Finset Y) (f : X → Y) (d : ℕ)
    (into : (records : Set X).MapsTo f targets)
    (fibers : ∀ y ∈ targets, (records.filter fun x => f x = y).card = d) :
    records.card = targets.card * d := by
  rw [card_eq_sum_card_fiberwise into]
  exact (sum_congr rfl fibers).trans (by simp)

/-- Counting two affine orbits by their stabilizers gives the two
separate contributions at the second size. -/
theorem endpoint {G : Type*} (group : Finset G) (line circle : Finset X)
    (D A : G → X) (q d e : ℕ)
    (size : 2*group.card=q^2*(q^2-1)) (hd : 2*d=q+1)
    (hdm : (group : Set G).MapsTo D line) (ham : (group : Set G).MapsTo A circle)
    (ld : ∀ x ∈ line, (group.filter fun f => D f=x).card = e)
    (ca : ∀ x ∈ circle, (group.filter fun f => A f=x).card = d) :
    2*line.card*e=q^2*(q^2-1) ∧ circle.card=q^2*(q-1) := by
  have hl := uniform _ _ _ _ hdm ld
  have hc := uniform _ _ _ _ ham ca
  constructor
  · rw [mul_assoc,← hl,size]
  · have he : (q-1)*(q+1) = q^2-1 := by
      rw [tsub_mul,Nat.one_mul,mul_add,mul_one,sq]; omega
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q+1 by omega)
    calc
      _ = 2*group.card := by rw [hc,← hd]; ring
      _ = _ := by rw [size,mul_assoc,he]

/-- For fixed n and b, first count ordered exterior witnesses, then
count changes of pole. R is the number of marks on the unique subline. -/
theorem multiplicity {W Z F : Type*}
    (params : Finset X) (lines all : Finset Y)
    (pairs : Finset W) (marks : Finset Z) (choices : Finset F)
    (parameter : W → X) (forget : W → Y) (base : Z → Y) (mark : F → Y)
    (G n b R : ℕ) (hR : 0 < R) (same : marks.card = choices.card)
    (hs : (pairs : Set W).MapsTo parameter params)
    (ht : (pairs : Set W).MapsTo forget lines)
    (hu : (marks : Set Z).MapsTo base all)
    (hv : (choices : Set F).MapsTo mark lines)
    (byParam : ∀ r ∈ params, (pairs.filter fun x => parameter x = r).card = G*(2*R))
    (byLine : ∀ S ∈ lines, 2*(pairs.filter fun x => forget x = S).card = b^2)
    (byBase : ∀ S ∈ all, (marks.filter fun x => base x = S).card = R)
    (byMark : ∀ S ∈ lines, (choices.filter fun x => mark x = S).card = n+1) :
    all.card*b^2 = 4*G*(n+1)*params.card := by
  have h₁ := uniform _ _ _ _ hs byParam
  have h₂ : 2*pairs.card = lines.card*b^2 := by
    rw [card_eq_sum_card_fiberwise ht,mul_sum]
    exact (sum_congr rfl byLine).trans (by simp)
  have h₃ := uniform _ _ _ _ hu byBase
  have h₄ := uniform _ _ _ _ hv byMark
  apply Nat.eq_of_mul_eq_mul_right hR
  calc
    _ = (all.card*R)*b^2 := by ring
    _ = (n+1)*(lines.card*b^2) := by rw [← h₃,same,h₄]; ring
    _ = _ := by rw [← h₂,h₁]; ring

end PaleyIncidence
