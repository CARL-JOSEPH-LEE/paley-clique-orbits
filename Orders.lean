import ThirdPeak
import Conjectures.ArxivProblems.PaleyCliqueOrbits.Lift

/-!
Integer restrictions near the quarter level and consequences for the
Kiermaier--Kurz size conjectures. The only elliptic input is expressed
as a predicate on the orders of the Legendre curves over the base field.
-/
noncomputable section
open Finset PaleyLimit
open scoped Classical
namespace PaleySizes

variable {K : Type} [Field K] [Fintype K] {q w : ℕ} {T : Finset K}

def occurs (E : Type) [Field E] (n : ℕ) : Prop :=
  ∃ S : Finset E, (PaleyEdge.IsClique S ∧ ∀ U, PaleyEdge.IsClique U → S ⊆ U → U = S) ∧
    S.card = n

/-- The interval claimed in Conjecture 3(a) contains a hole, even though
there is a maximal clique strictly below it. No elliptic inputs are used. -/
theorem gap :
    ∃ Q : ℕ, ∀ q : ℕ, IsPrimePow q → Odd q → Q ≤ q →
      ∀ (E : Type) [Field E] [Fintype E], Fintype.card E = q^2 →
        let n := (q+4)/5
        (∃ s < n, occurs E s) ∧ ¬ occurs E n ∧ n ≤ 2*((q+1)/8)+5 := by
  obtain ⟨Q,h⟩ := Conjectures.ArxivProblems.PaleyDensitySpectrum 32 (by decide)
  refine ⟨Q+100,?_⟩
  intro q hp ho hq E _ _ he n
  obtain ⟨upper,lower⟩ := h q hp ho (by omega) E he
  obtain ⟨A,hA,hsize⟩ := lower 3
  change 32 * Nat.dist (8 * A.card) q ≤ 8*q at hsize
  rw [Nat.dist] at hsize
  dsimp [n]
  refine ⟨⟨A.card,by omega,A,hA,rfl⟩,?_,by omega⟩
  rintro ⟨S,hS,hcard⟩
  obtain ⟨t,ht⟩ := upper S hS
  change 32 * Nat.dist (2^t * S.card) q ≤ 2^t*q at ht
  rw [Nat.dist] at ht
  by_cases hsmall : t ≤ 2
  · interval_cases t <;> norm_num at ht <;> omega
  have hpow : 8 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ t by omega)
  have haux := Nat.mul_le_mul_right q hpow
  have hlow := Nat.mul_le_mul_left (2^t) (show q ≤ 5*S.card by omega)
  rw [← mul_assoc, mul_comm (2^t) 5, mul_assoc] at hlow
  omega


def good (q : ℕ) (a : K) : Prop := a^q = a ∧ a ≠ 0 ∧ a ≠ 1
def poly (a x : K) := x*(x-1)*(x-a)
def hits (T : Finset K) (w : ℕ) (F : K → K) :=
  (T.filter (fun x => F x ^ w = 1)).card
/-- Count the three roots, infinity, and two points over every nonzero square. -/
def order (T : Finset K) (w : ℕ) (a : K) := 4 + 2*hits T w (poly a)

def curveOrders (T : Finset K) (q w : ℕ) (N : ℕ) : Prop :=
  ∃ a, good q a ∧ order T w a = N

/-- The classical halving criterion, kept as an explicit hypothesis. -/
def halves (T : Finset K) (q w : ℕ) : Prop :=
  ∀ a, good q a → (8 ∣ order T w a ↔ a^w = 1 ∨ (1-a)^w = 1)

variable {a : K} (D : Plane T q w)

omit [Fintype K] in
lemma recip (ha : good q a) : good q a⁻¹ := by
  exact ⟨by rw [inv_pow,ha.1],inv_ne_zero ha.2.1,by simpa using ha.2.2⟩

include D

lemma transport (F G : K → K) {b c : K} (hb : b^q = b) (hn : b ≠ 0) (hc : c^q = c)
    (test : ∀ x, F (b*x-c) ^ w = G x ^ w) : hits T w F = hits T w G := by
  symm
  apply card_bij (fun x _ => b*x-c)
  · intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(D.fix _).mpr (by rw [D.sub,mul_pow,hb,(D.fix _).mp h,hc]),
      (test x).trans h'⟩
  · intro x _ y _ h
    exact mul_left_cancel₀ hn (sub_left_inj.mp h)
  · intro y hy
    obtain ⟨h,h'⟩ := mem_filter.mp hy
    have eq : b*((y+c)/b)-c = y := by rw [mul_div_cancel₀ _ hn,add_sub_cancel_right]
    have e : (y+c)^q = y+c := by
      have zero : (0:K)^q = 0 := zero_pow (by have := D.half; omega)
      rw [show y+c=y-(0-c) by ring,D.sub,D.sub,(D.fix _).mp h,zero,hc]
    refine ⟨_,mem_filter.mpr ⟨(D.fix _).mpr (by rw [div_pow,e,hb]),?_⟩,eq⟩
    rw [← test,eq,h']

theorem legendre (ha : good q a) :
    order T w a⁻¹ = 4 + 2 * PaleyThird.points T w a := by
  have h2 : (a^w)^2 = 1 :=
    sq_eq_one_iff.mpr (PaleyThird.real_pm D ha.1 ha.2.1)
  have h4 : (a^4)^w = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,show 4 = 2*2 by rfl,pow_mul,h2,one_pow]
  have hc : hits T w (PaleyThird.cubic a) = hits T w (poly a⁻¹) := by
    refine transport D _ _ ha.1 ha.2.1 (zero_pow (by have := D.half; omega)) ?_
    intro x
    have he : PaleyThird.cubic a (a*x-0) = a^4*poly a⁻¹ x := by
      have hn := ha.2.1
      unfold PaleyThird.cubic poly
      field_simp
      ring
    rw [he,mul_pow,h4,one_mul]
  unfold order
  rw [← hc]
  rfl

lemma change_order {c : K} (_ha : good q a) (_hc : good q c)
    (b : K) (hb : b^q = b) (hp : b^w = 1) (hn : b ≠ 0)
    (z : K) (hz : z^q = z) (eqn : ∀ x, poly a (b*x-z) = b^3*poly c x) :
    order T w c = order T w a := by
  have h := transport D (poly a) (poly c) hb hn hz (by
    intro x
    rw [eqn,mul_pow,← pow_mul b,mul_comm 3,pow_mul,hp,one_pow,one_mul])
  unfold order
  rw [h]

lemma exchange (hq : q % 4 = 3) (ha : good q a) (hs : (1-a)^w = 1) :
    ∃ b, good q b ∧ order T w b = order T w a ∧ b^w = -(a^w) := by
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr ha.2.2.symm
  have h0 : (0:K)^q = 0 := zero_pow (by have := D.half; omega)
  have hz : (-a)^q = -a := by
    simpa [h0,ha.1] using D.sub 0 a
  have he : (1-a)^q = 1-a := by rw [D.sub,one_pow,ha.1]
  have hr : good q (-a/(1-a)) := by
    refine ⟨by rw [div_pow,hz,he], div_ne_zero (neg_ne_zero.mpr ha.2.1) hn,?_⟩
    intro e
    have hh := (div_eq_one_iff_eq hn).mp e
    exact one_ne_zero (α:=K) (by linear_combination -hh)
  refine ⟨_,hr,change_order D ha hr _ he hs hn _ hz ?_,?_⟩
  · intro x
    unfold poly
    field_simp
    ring
  · have odd : Odd w := ⟨w/2, by have := D.half; omega⟩
    rw [div_pow,hs,div_one,odd.neg_pow]

lemma switch (hq : q % 4 = 3) (ha : good q a) (hs : a^w = 1 ∨ (1-a)^w = 1) :
    ∃ b, good q b ∧ order T w b = order T w a ∧ b^w = -(a^w) := by
  by_cases h : (1-a)^w = 1
  · exact exchange D hq ha h
  have hh := hs.resolve_right h
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr ha.2.2.symm
  have he : (1-a)^q = 1-a := by rw [D.sub,one_pow,ha.1]
  have hm := (PaleyThird.real_pm D he hn).resolve_left h
  have odd : Odd w := ⟨w/2,by have := D.half; omega⟩
  have ht : (1-a⁻¹)^w = 1 := by
    have ne := ha.2.1
    rw [show 1-a⁻¹ = -(1-a)/a by field_simp; ring,div_pow,odd.neg_pow,hm,hh]
    simp
  have hr : order T w a⁻¹ = order T w a := by
    apply change_order D ha (recip ha) _ ha.1 hh ha.2.1 0 (zero_pow (by have := D.half; omega))
    intro x
    have ne := ha.2.1
    unfold poly
    field_simp
    ring
  obtain ⟨b,hb,hc,hd⟩ := exchange D hq (recip ha) ht
  exact ⟨b,hb,hc.trans hr,by rw [hd,inv_pow,hh,inv_one]⟩

/-- Realize the base value for every order, and the bonus exactly for
multiples of eight in the 3 mod 4 case. -/
lemma signs (N : ℕ) (hn : curveOrders T q w N) :
    (∃ a, good q a ∧ order T w a = N ∧ ¬(q % 4 = 3 ∧ a^w = 1)) ∧
    (q % 4 = 3 → halves T q w → 8 ∣ N → ∃ a, good q a ∧ order T w a = N ∧ a^w = 1) := by
  obtain ⟨a,ha,he⟩ := hn
  constructor
  · by_cases h : q%4 = 3 ∧ a^w = 1
    · obtain ⟨b,hb,he',hs⟩ := switch D h.1 ha (Or.inl h.2)
      refine ⟨b,hb,he'.trans he,fun v => ?_⟩
      have hy := v.2
      rw [hs,h.2] at hy
      exact D.two (by linear_combination -hy)
    exact ⟨a,ha,he,h⟩
  intro h H hd
  by_cases h' : a^w = 1
  · exact ⟨a,ha,he,h'⟩
  obtain ⟨b,hb,he',hs⟩ := switch D h ha ((H a ha).mp (he.symm ▸ hd))
  have hneg := (PaleyThird.real_pm D ha.1 ha.2.1).resolve_left h'
  exact ⟨b,hb,he'.trans he,by rw [hs,hneg,neg_neg]⟩

def values (T : Finset K) (q w s : ℕ) : Prop :=
  ∃ N, curveOrders T q w N ∧
    (s=N/4+1 ∨ (q%4=3 ∧ 8 ∣ N ∧ s=N/4+3))

omit D in
/-- Exact spectrum in terms of rational point counts. The elliptic input
here only concerns division of rational two-torsion, not which orders occur. -/
theorem spectrum :
    ∃ Q : ℕ, ∀ q : ℕ, IsPrimePow q → Odd q → Q ≤ q →
      ∀ (E : Type) [Field E] [Fintype E] (T : Finset E) (w : ℕ),
      Plane T q w → halves T q w → ∀ s,
      (q ≤ 5*s ∧ occurs E s) ↔
      s=q ∨ s=(q+q%4)/2 ∨ values T q w s := by
  obtain ⟨Q,h⟩ := Conjectures.ArxivProblems.PaleyThirdSpectrum
  refine ⟨Q,?_⟩
  intro q hp ho hq E _ _ T w D H s
  obtain ⟨_,_,hs⟩ := h q hp ho hq E D.order
  have h' : (q ≤ 5*s ∧ occurs E s) ↔
      s=q ∨ s=(q+q%4)/2 ∨ ∃ r : E, good q r ∧ s=PaleyThird.level T q w r := by
    rw [PaleyThird.canon D,show w=(q-1)/2 by have := D.half; omega]
    simp only [occurs,PaleyEdge.IsClique,PaleyThird.level,PaleyThird.points,PaleyThird.cubic,
      good,mem_filter,mem_univ,true_and] at hs ⊢
    exact hs s
  rw [h']
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_,?_⟩)
  · rintro ⟨r,hr,rfl⟩
    refine ⟨order T w r⁻¹,⟨_,recip hr,rfl⟩,?_⟩
    by_cases e : q%4=3 ∧ r^w=1
    · have hv := (H _ (recip hr)).mpr (Or.inl (by rw [inv_pow,e.2,inv_one]))
      refine Or.inr ⟨e.1,hv,?_⟩
      rw [PaleyThird.level,ite_eq_left e,legendre D hr]
      omega
    left
    rw [PaleyThird.level,ite_eq_right e,legendre D hr]
    omega
  · rintro ⟨N,hn,hs'⟩
    obtain ⟨⟨a,ha,he,ht⟩,hb⟩ := signs D N hn
    have val (b : E) (h : good q b) (e : order T w b = N) :
        PaleyThird.level T q w b⁻¹ =
          N/4 + if q%4=3 ∧ b^w=1 then 3 else 1 := by
      have u := legendre D (recip h)
      rw [inv_inv,e] at u
      simp only [PaleyThird.level,inv_pow,inv_eq_one]
      split <;> omega
    rcases hs' with e|⟨hh,h8,e⟩
    · exact ⟨_,recip ha,by rw [val a ha he,ite_eq_right ht,e]⟩
    obtain ⟨b,hb',hbN,hb1⟩ := hb hh H h8
    exact ⟨_,recip hb',by rw [val b hb' hbN,ite_eq_left ⟨hh,hb1⟩,e]⟩

omit D in
/-- The only order-existence inputs needed for eventual consecutive sizes.
The paper obtains these from Waterhouse and Auer--Top. -/
theorem consecutive :
    ∃ Q : ℕ, ∀ q : ℕ, IsPrimePow q → q%4=3 → Q ≤ q →
      ∀ (E : Type) [Field E] [Fintype E] (T : Finset E) (w : ℕ),
      Plane T q w → halves T q w →
      curveOrders T q w (q+1+16) → curveOrders T q w (q+1+20) →
      let n := (q+1)/4+5
      2*((q+1)/8)+5 ≤ n ∧ occurs E n ∧ occurs E (n+1) := by
  obtain ⟨Q,h⟩ := spectrum
  refine ⟨Q,?_⟩
  intro q hp h3 hq E _ _ T w D H h1 h2 n
  have hs := h q hp ⟨q/2,by omega⟩ hq E T w D H
  refine ⟨by omega, ((hs n).mpr (Or.inr (Or.inr ?_))).2,
    ((hs (n+1)).mpr (Or.inr (Or.inr ?_))).2⟩
  · exact ⟨_,h1,Or.inl (by dsimp [n]; omega)⟩
  · exact ⟨_,h2,Or.inl (by dsimp [n]; omega)⟩

end PaleySizes
