import FiniteParity
import Taylor

/-! Two applications of the size results. The numerical test on triples
is the Hasse--Weil character estimate of Section 6, stated in integers. -/
noncomputable section
open Finset PaleyLimit PaleyNeighbors PaleyThird
open scoped Classical

namespace EffectiveSizes

variable {K : Type} [Field K] [Fintype K] {q w : ℕ} {T : Finset K}
open PaleySizes

/-- For three exterior conjugacy classes, the sum of the eight expanded
terms gives 8|B| ≤ q - 7 + 10√q. -/
def triple (T : Finset K) (q w : ℕ) :=
  ∀ V : Finset K, Reps q V → V.card = 3 →
    (8*(common T V q w).card+7-q)^2 ≤ 100*q

lemma strict {n : ℕ} (hq : 103 ≤ q) (hn : (8*n+7-q)^2 ≤ 100*q) :
    4*n < q+13 := by
  by_contra! h
  have he := Nat.pow_le_pow_left (show q+33 ≤ 8*n+7-q by omega) 2
  nlinarith

/-- Construct the whole maximal clique from a single order. -/
lemma fromOrder (D : Plane T q w) (hq : 103 ≤ q) (h3 : triple T q w)
    {N : ℕ} (hN : PaleySizes.curveOrders T q w N) (hm : q+17 ≤ N) :
    PaleySizes.occurs K (N/4+1) := by
  have hw : w ≠ 0 := by have := D.half; omega
  obtain ⟨u,hu⟩ : ∃ u : K, u ≠ u^q := by
    by_contra! h₀
    have ht : (univ : Finset K) ⊆ T := fun x _ => (D.fix _).mpr (h₀ _).symm
    have hi := card_le_card ht
    rw [card_univ,D.order,D.size] at hi
    nlinarith
  obtain ⟨r,hr,he,ns⟩ := (PaleySizes.signs D _ hN).1
  have hz := PaleySizes.recip hr
  obtain ⟨v,a,ha,hv⟩ := PaleySizes.Parity.actualPair D hw hu (show valid q r⁻¹ from hz)
  let V : Finset K := {u,v}
  have hv' : V.card = 2 := card_pair a.diff.symm
  have hV : Reps q V := a.reps D
  have hC : Clique V := by
    have hv : IsSquare (u-v) := (mirror_sq D).mpr ha
    simp [V,Clique,ha,hv]
  have hnum := hits_count D a ha
  rw [hv,trace_identity D hw hz.1 hz.2.1 hz.2.2] at hnum
  have hb := PaleySizes.legendre D hz
  rw [inv_inv,he] at hb
  have hlo : q+13 ≤ 4*(common T V q w).card := by unfold V; omega
  obtain ⟨S,hS,hs⟩ := extend_full D.negative (D.combine hC)
  have hsub : V ⊆ S := subset_union_left.trans hs
  have cov : S \ T ⊆ sat q V := by
    intro x hx
    obtain ⟨hx,hxt⟩ := mem_sdiff.mp hx
    by_contra hn
    have hg := hV.grow (v := x) (fun he => hxt ((D.fix x).mpr he.symm)) (D.period _) hn
    have he : (insert x V).card = 3 := by
      rw [card_insert_of_notMem (fun hc => hn (sat_contains hc)),hv']
    have hlt := strict hq (h3 _ hg he)
    have hc : common T V q w ⊆ common T (insert x V) q w := by
      intro y hy
      obtain ⟨ht,hab⟩ := mem_common.mp hy
      refine mem_common.mpr ⟨ht,fun z hz' => ?_⟩
      rcases mem_insert.mp hz' with rfl|hh
      · exact (D.test ht _).mp (hS.clique _ (hs (mem_union_right _ hy)) _ hx)
      exact hab _ hh
    have := card_le_card hc
    omega
  refine ⟨S,⟨off_diagonal.mp hS.clique,
    fun U hU => hS.maximal U (off_diagonal.mpr hU)⟩,?_⟩
  rw [size_pair D hS a hsub cov,hv,convert_param D hw hz,PaleyThird.level,
    ite_eq_right (by rw [inv_pow,inv_eq_one]; exact ns)]
  omega

/-- The effective family, with precisely the ordinary-order witnesses and
the triple estimate as inputs in addition to the finite-field data. -/
theorem adjacent (D : Plane T q w) (hq : 103 ≤ q) (hc : q%4=3)
    (h₁ : PaleySizes.curveOrders T q w (q+1+16))
    (h₂ : PaleySizes.curveOrders T q w (q+1+20)) (h3 : triple T q w) :
    let n := (q+1)/4+5
    2*((q+1)/8)+5 ≤ n ∧ PaleySizes.occurs K n ∧ PaleySizes.occurs K (n+1) := by
  intro n
  refine ⟨by omega,?_,?_⟩
  · rw [show n = (q+1+16)/4+1 by omega]
    exact fromOrder D hq h3 h₁ (by omega)
  · rw [show n+1 = (q+1+20)/4+1 by omega]
    exact fromOrder D hq h3 h₂ (by omega)

/-- No extra nonzero maximal sizes are introduced by changing the pole. -/
theorem lift_iff (D : Plane T q w) (n : ℕ) :
    (∃ A : Finset (Taylor.V K), Taylor.Full A ∧ A.card = n+1) ↔
    PaleySizes.occurs K n := by
  constructor
  · rintro ⟨B,hb,hsize⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨f,hf,he⟩ := Taylor.to_pole D x
    have h' := Taylor.full_image hf hb
    obtain ⟨U,hu⟩ := Taylor.unpack h'.1 (mem_image.mpr ⟨x,hx,he⟩)
    rw [hu] at h'
    have hc := congrArg Finset.card hu
    rw [Taylor.up_card,card_image_of_injective _ hf.1.1] at hc
    exact ⟨U,Taylor.up_full.mp h',by omega⟩
  · rintro ⟨S,hS,rfl⟩
    exact ⟨Taylor.up S,Taylor.up_full.mpr hS,Taylor.up_card S⟩


section
variable {L : Type} [Field L] [Fintype L]

/-- The norm identification over any copy of the field of order q. -/
theorem distance (D : Plane T q w) (hc : q%4=3) (hL : Fintype.card L = q)
    (ι : L →+* K) :
    ∃ f : L × L ≃ K, ∀ a b, a ≠ b →
      (IsSquare (f a-f b) ↔ IsSquare ((a.1-b.1)^2+(a.2-b.2)^2)) := by
  obtain ⟨i,hi⟩ := D.negative
  have hi' : i^2 = -1 := by rw [sq,←hi]
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi'
  have hcj : i^q = -i := by
    conv_lhs => arg 2; rw [show q = 2*(2*(q/4)+1)+1 by omega]
    rw [pow_succ,pow_mul,hi',pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_mul]
  have fix (x : L) : (ι x)^q = ι x := by rw [←map_pow,←hL,FiniteField.pow_card]
  let f := fun a : L × L => ι a.1 + i * ι a.2
  have fj (a : L × L) : (f a)^q = ι a.1-i*ι a.2 := by
    unfold f
    have h : ∀ a b : K, (a+b)^q = a^q+b^q := by
      intro a b
      have hh : (-b)^q = -(b^q) := by
        have hg := D.sub 0 b
        simpa [zero_pow (show q ≠ 0 by omega)] using hg
      simpa [hh] using D.sub a (-b)
    rw [h,fix,mul_pow,hcj,fix,neg_mul,sub_eq_add_neg]
  have inj : Function.Injective f := by
    intro a b h
    have hc' := congrArg (fun x : K => x^q) h
    rw [fj,fj] at hc'
    unfold f at h
    apply Prod.ext
    · apply ι.injective
      apply mul_left_cancel₀ D.two
      linear_combination h+hc'
    · apply ι.injective
      apply mul_left_cancel₀ hi0
      apply mul_left_cancel₀ D.two
      linear_combination h-hc'
  have bij := (Fintype.bijective_iff_injective_and_card f).2
    ⟨inj,by rw [Fintype.card_prod,hL,D.order,sq]⟩
  refine ⟨Equiv.ofBijective f bij,?_⟩
  intro a b hn
  let u := (a.1-b.1)^2+(a.2-b.2)^2
  have hne := sub_ne_zero.mpr (inj.ne hn)
  have hu : (f a-f b)*(f a-f b)^q = ι u := by
    rw [D.sub,fj,fj]
    unfold f u
    simp only [map_add,map_sub,map_pow]
    linear_combination -(ι a.2-ι b.2)^2*hi'
  have hu0 : u ≠ 0 := by
    intro h
    have hj := mul_ne_zero hne (pow_ne_zero q hne)
    exact hj (hu.trans (by rw [h,map_zero]))
  change IsSquare (f a-f b) ↔ IsSquare u
  rw [via_norm D hne,hu,←map_pow,←map_one ι,ι.injective.eq_iff]
  have hq := D.half
  constructor
  · intro ht
    refine ⟨u^((w+1)/2),?_⟩
    rw [←pow_add,show (w+1)/2+(w+1)/2 = w+1 by omega,pow_succ,ht,one_mul]
  · rintro ⟨y,hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp [hu0] at hy
    have hz := FiniteField.pow_card_sub_one_eq_one y hy0
    rw [hy,←sq,←pow_mul,show 2*w = Fintype.card L-1 by omega]
    exact hz

def Integral (A : Finset (L × L)) :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare ((a.1-b.1)^2+(a.2-b.2)^2)

theorem point_sets (D : Plane T q w) (hc : q%4=3) (hL : Fintype.card L = q)
    (ι : L →+* K) (n : ℕ) :
    PaleySizes.occurs K n ↔ ∃ A : Finset (L × L),
      Integral A ∧ (∀ B, Integral B → A ⊆ B → B = A) ∧ A.card = n := by
  obtain ⟨f,hf⟩ := distance D hc hL ι
  have tab (A : Finset (L × L)) : PaleyEdge.IsClique (A.map f.toEmbedding) ↔ Integral A := by
    constructor
    · intro h a ha b hb hn
      exact (hf a b hn).mp (h _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb) (f.injective.ne hn))
    · intro h a ha b hb hn
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
      have hne : x ≠ y := by rintro rfl; contradiction
      exact (hf x y hne).mpr (h x hx y hy hne)
  have onto (B : Finset K) : ∃ A, Finset.map f.toEmbedding A = B := by
    refine ⟨B.map f.symm.toEmbedding,?_⟩
    ext
    simp
  constructor
  · rintro ⟨S,⟨hS,hm⟩,hs⟩
    obtain ⟨A,rfl⟩ := onto S
    refine ⟨A,(tab _).mp hS,?_,by simpa using hs⟩
    intro B hb h
    exact Finset.map_injective f.toEmbedding (hm _ ((tab _).mpr hb) (map_subset_map.mpr h))
  · rintro ⟨A,hA,hm,hs⟩
    refine ⟨A.map f.toEmbedding,⟨(tab _).mpr hA,?_⟩,by simpa using hs⟩
    intro B hb h
    obtain ⟨C,rfl⟩ := onto B
    rw [hm C ((tab _).mp hb) (map_subset_map.mp h)]
end

end EffectiveSizes
