import Conjectures.ArxivProblems.HyperellipticHeight
import Conjectures.ArxivProblems.PaleyPrimeOrbits

/-!
Transport the endpoint theorem to extremal quadratic character sums.
The only external input to the combined statement is the bounded prime range.
The implications for geometric automorphism groups are explained in the paper.
-/
noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {F : K[X]}
    {q d p n k δ : ℕ}

namespace SquareField

variable (L : SquareField K q d)

include L in
lemma second_of_models [Fact p.Prime] [CharP K p] (_hl : 3 ≤ p)
    (hn : 1 ≤ n) (he : q=p^n) (hq : 25 ≤ q)
    (models : PaleyEdge.TwoModels K (p^n) d)
    (H : Shape F k δ) (hm : |total F δ|=bound q k)
    (ht : k=(q+1)/4+1) : ChartEq (zerosOf F) δ (poles K d) := by
  have hd := L.half
  have hr : OrbitCompletion.Data K p n 2 d :=
    ⟨by rw [← he,sq,L.card],le_rfl,by omega,by omega⟩
  obtain ⟨_,S,T,hs,hT,hc,h⟩ := L.large_extreme (by omega) he (by omega)
    H (by omega) hm (by omega)
  rcases h with h|⟨hu,h⟩
  · rw [h,(L.base_data he).1] at hc
    omega
  rw [he] at h
  have ht1 : 2*T.card = p^n+p^n % 4 := by omega
  exact from_endpoints hr L.odd models hs hT ⟨hu.1,hu.2,ht1⟩

end SquareField
end PaleyWeil
end

namespace PaleyIV

open PaleyEdge

/-- Only this bounded range is supplied by the finite computations. -/
def Middle : Prop :=
  ∀ (p : ℕ), p.Prime → 25 ≤ p → p < 1301 → ∀ (E : Type) [Field E] [Fintype E],
    Fintype.card E = p^2 → TwoModels E p ((p+1)/2)

theorem endpoint (mid : Middle) {p n : ℕ} (hp : p.Prime) (hl : 3 ≤ p)
    (hn : 1 ≤ n) (hq : 25 ≤ p^n) {E : Type} [Field E] [Fintype E]
    (ho : Fintype.card E = (p^n)^2) :
    TwoModels E (p^n) ((p^n+1)/2) := by
  have hd : 2*((p^n+1)/2) = p^n+1 := by
    obtain ⟨a,ha⟩ := (show Odd (p^n) from (hp.odd_of_ne_two (by omega)).pow)
    omega
  by_cases h : 2 ≤ n
  · exact nonprime_models hp hl h ho hq hd
  have : n = 1 := by omega
  subst n
  simp only [pow_one] at *
  by_cases large : 1301 ≤ p
  · exact PrimeTail.models hp large ho hd
  exact mid p hp hq (by omega) E ho

end PaleyIV

namespace BranchApplication

open scoped Classical
open Finset Polynomial Conjectures.ArxivProblems

variable {E : Type} [Field E] [Fintype E] {p n q d : ℕ}

def Same (A B : Finset E) : Prop := ∃ b c : E, c ≠ 0 ∧ A = B.image (fun x => b+c*x)

/-- The indicated set can be the finite branch set after putting one
branch at infinity. -/
def Chart (U : Finset E) (δ : ℕ) (V : Finset E) : Prop :=
  (δ = 1 ∧ Same U V) ∨ ∃ a ∈ U,
    Same ((if δ = 1 then U else U.erase a).image fun x => (x-a)⁻¹) V

/-- Rules out only dilation symmetries in rational branch charts.
Trivial geometric stabilizer of a split branch divisor implies this. -/
def Rigid (U : Finset E) (δ : ℕ) : Prop :=
  ∀ V, Chart U δ V → ∀ c : E, c ≠ 0 → V.image (fun x => c*x) = V → c=1

omit [Fintype E] in
lemma stabilized (V : Finset E) (c : E) (hc : c ≠ 0)
    (h : ∀ x ∈ V, c*x ∈ V) : V.image (fun x => c*x) = V :=
  eq_of_subset_of_card_le (image_subset_iff.mpr h)
    (by rw [card_image_of_injective _ (mul_right_injective₀ hc)])

lemma rotation (hq : 5 ≤ q) (ho : Fintype.card E = q^2) (hd : q+1 = 2*d) :
    ∃ c : E, c ≠ 0 ∧ c ≠ 1 ∧ c^d = 1 := by
  have hh : q^2 - 1 = (q+1)*(q-1) := by simpa using Nat.sq_sub_sq q 1
  have h : (q-1)*2 < Nat.card Eˣ := by
    rw [Nat.card_units,Nat.card_eq_fintype_card,ho,hh,mul_comm (q-1)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  obtain ⟨x,hx⟩ := exists_pow_ne_one_of_isCyclic (by omega) h
  refine ⟨↑(x^((q-1)*2)),Units.ne_zero _,fun he => hx (Units.ext he),?_⟩
  have hcard : (q-1)*2*d = Fintype.card Eˣ := by
    rw [Fintype.card_units,ho,mul_assoc,← hd,hh,mul_comm]
  rw [← Units.val_pow_eq_pow_val,← pow_mul,hcard,pow_card_eq_one,Units.val_one]

open PaleyWeil

/-- Bound in the trivial-stabilizer problem of Borges and Reis,
arXiv:2610.37777v1 §6, in the polynomial formulation. -/
theorem rigid_bound (mid : PaleyIV.Middle) (hp : p.Prime) (hl : 3 ≤ p) (hn : 1 ≤ n) (hb : 25 ≤ p^n)
    (ho : Fintype.card E = (p^n)^2) (F : E[X]) (δ g : ℕ) (hδ : δ ≤ 1)
    (hf : Squarefree F) (hdeg : F.natDegree+δ = 2*g+2)
    (he : |(∑ x : E, quadraticChar E (F.eval x)) +
      if δ = 0 then quadraticChar E F.leadingCoeff else 0| = 2*(g:ℤ)*(p^n:ℕ))
    (hr : Rigid (univ.filter fun x : E => F.eval x = 0) δ) :
    g < (p^n+1)/4 := by
  have H := ((HyperellipticHeight p n hp hl hn (by omega) E ho).1 F δ g hδ hf hdeg).2 he
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := charP_of_card_eq_prime_pow (f := n*2) (by rw [pow_mul];exact ho)
  have hoq : Odd (p^n) := (hp.odd_of_ne_two (by omega)).pow
  have hneq : (-1:E) ≠ 1 := by
    intro e
    have hz : (↑(2:ℕ):E) = 0 := by
      rw [Nat.cast_ofNat,← one_add_one_eq_two,← neg_eq_iff_add_eq_zero]
      exact e
    have hd := (CharP.cast_eq_zero_iff E p 2).mp hz
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hd
  have hg : g ≤ (p^n+1)/4 := by
    rcases H.1 with ht|ht
    · have h₀ := H.2.2.1 ht
      exfalso
      refine hneq (hr _ h₀ _ (neg_ne_zero.mpr one_ne_zero)
        (stabilized _ _ (neg_ne_zero.mpr one_ne_zero) ?_))
      intro x hx
      simp only [mem_filter,mem_univ,true_and,neg_one_mul] at hx ⊢
      rw [hoq.neg_pow,hx]
    exact ht
  refine lt_of_le_of_ne hg ?_
  intro ht
  have hd : p^n+1=2*((p^n+1)/2) := by obtain ⟨_,h⟩ := hoq;omega
  have ne : ringChar E ≠ 2 := by rw [ringChar.eq E p];omega
  let R : SquareField E (p^n) ((p^n+1)/2) := squareField (p:=p) (n:=n)
    (by rw [← sq];exact ho) ne (by omega) hd rfl
  have sh : Shape F (g+1) δ := ⟨hf,by omega,hδ,by omega⟩
  have abs : |total F δ|=bound (p^n) (g+1) := by rw [bound_at];exact he
  have hm := chart _ _ (R.second_of_models hl hn rfl hb (PaleyIV.endpoint mid hp hl hn hb ho)
    sh abs (by rw [ht]))
  obtain ⟨c,hc,hnc,hcd⟩ := rotation (by omega) ho hd
  refine hnc (hr _ hm _ hc (stabilized _ _ hc ?_))
  intro x hx
  have hs : x^((p^n+1)/2) = 1 → (c*x)^((p^n+1)/2) = 1 :=
    fun hx => by rw [mul_pow,hcd,hx,one_mul]
  by_cases heven : ((p^n+1)/2) % 2 = 0 <;>
    simp only [poles,circle,heven,ite_true,ite_false,mem_insert,mem_filter,mem_univ,true_and] at hx ⊢
  · exact hx.imp (by rintro rfl;rw [mul_zero]) hs
  exact hs hx

end BranchApplication
