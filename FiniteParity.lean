import Arithmetic

/-!
# The finite threshold in the even-size counterexample

Specialize the interpolation and concentration lemmas at the actual field.
The chart reduction below adapts PaleyThirdSpectrum/Reduction.lean by
Zhongshu Li (see NOTICE). A smaller character window and an exact count
of the admissible derivatives replace the two eventual thresholds.
-/

noncomputable section
open Finset Polynomial PaleyLimit PaleyNeighbors PaleyThird
open scoped Classical
namespace PaleySizes.Parity

def deg : ℕ := (fieldSize-1)/2+8
def spanWidth : ℕ := 3^70+8*width

open PaleyDigits in
lemma block_count (n e : ℕ) (hn : n = 0+3*(1+3*(2+3*((3^e-1)/2)))) :
    (Sizes.orders 3 n).card = 6*2^e-1 := by
  have ht : (Sizes.orders 3 n).card + 1 = (PaleyDigits.J 3 n).card :=
    card_erase_add_one (mem_J.mpr (by rw [Nat.choose_self]; decide))
  have hi : (PaleyDigits.J 3 n).card = 6*2^e := by
    rw [hn,J_card_block (by decide),J_card_block (by decide),J_card_block (by decide),
      J_half_card (by decide)]
    ring
  omega

lemma derivative_count : (Sizes.orders 3 deg).card = rows := block_count deg 148 (by decide)

lemma budget : spanWidth*spanWidth + 10*fieldSize.sqrt*(width-1) < fieldSize/4 := by
  have hs : fieldSize.sqrt ≤ 2*J+2 := by
    have ht : fieldSize.sqrt < 2*J+2 := Nat.sqrt_lt.mpr (by decide)
    exact ht.le
  apply lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl (spanWidth*spanWidth)) (Nat.mul_le_mul_right (width-1)
    (Nat.mul_le_mul_left 10 hs)))
  decide

set_option maxHeartbeats 800000 in
theorem interpolation {L : Type*} [Field L] [CharP L 3]
    {S : Finset L} (hs : fieldSize < 4*S.card) {d : ℕ} (hd : 2*d = fieldSize+1)
    (heq : ∀ z ∈ S, ∀ t ∈ S, (t-z)^d = (t^fieldSize-z^fieldSize)^d) :
    ∃ (b c : ℕ) (F : L[X][X]), c ≤ fieldSize.sqrt ∧ b*b+10*fieldSize.sqrt*c < S.card ∧
      F ≠ 0 ∧ PaleyCurve.xdeg F ≤ b ∧ F.natDegree ≤ c ∧
      ∀ z ∈ S, F.evalEval z (z^fieldSize) = 0 := by
  have hn : 2*deg = fieldSize+15 := by decide
  have big : 100 < fieldSize := by decide
  have hp : 2*d < 3^(151+1) := hd.trans_lt (by decide)
  have ha : Pole.Access 3 deg (8*width) spanWidth :=
    Or.inr ⟨70, by decide, by decide⟩
  have hc : 12*8*8*(151+2)*fieldSize < (Sizes.orders 3 deg).card*width := by
    rw [derivative_count]; decide
  have hx : fieldSize*width ≤ S.card*(8*width) :=
    (Nat.mul_le_mul_right width (show fieldSize ≤ S.card*8 by omega)).trans_eq (mul_assoc ..)
  obtain ⟨F,hF,h1,h2,h3⟩ := Pole.curve (p := 3) (e := 151) (q := fieldSize)
    (n := deg) (h := 8) (s := width) (N := 8*width) (W := spanWidth)
    rfl hd hp (by omega) (by decide) (S := S) (by omega) (by decide) (by decide)
    (U := Sizes.orders 3 deg) (fun _ ht => Sizes.orders_lt ht) (erase_subset ..) hc heq
    (by decide) (by decide) (by decide) ha hx
  exact ⟨spanWidth,width-1,F,Nat.le_sqrt.mpr (by decide),budget.trans_le (by omega),hF,h1,h2,h3⟩

variable {K : Type} [Field K] [Fintype K] {q w : ℕ} {T S V : Finset K} {r x y u v z : K}
variable {p e : ℕ}

theorem chart [CharP K 3] (D : Plane T q w) (hq : q = fieldSize)
    (hS : Full S) (hs : q < 4*S.card) :
    ∃ Z, Full Z ∧ Z.card = S.card ∧ 4*q.sqrt < (Z ∩ T).card := by
  subst q
  let q := fieldSize
  have hpow : q = 3^151 := rfl
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  let _ : CharP L 3 := charP_of_injective_ringHom φ.injective 3
  let σ := iterateFrobenius L 3 151
  have hσ (z : L) : σ z = z^q := by rw [hpow];exact iterateFrobenius_def _ _ _
  let M := S.image φ
  have hm : M.card = S.card := card_image_of_injective S φ.injective
  have hM (z : L) (hz : z ∈ M) : (z^q)^q = z := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    rw [← map_pow,← map_pow,D.period]
  have hsquare (z : L) (hz : z ∈ M) (u : L) (hu : u ∈ M) :
      (u-z)^(w+1) = (u^q-z^q)^(w+1) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have ht := (D.square _).mp (hS.clique b hb a ha)
    rw [D.sub] at ht
    simpa only [map_pow,map_sub] using congrArg φ ht
  have hg (z : L) (hz : z ∈ M) (u : L) (hu : u ∈ M) :
      (z-u)*(z^q-u^q) = 0 ∨ ((z-u)*(z^q-u^q))^w = 1 := by
    by_cases he' : z = u
    · left;rw [he',sub_self,zero_mul]
    have hsub (x y : L) : (x-y)^q = x^q-y^q := by rw [← hσ,map_sub,hσ,hσ]
    right
    exact (split_norm D.half (sub_ne_zero.mpr he') (hsub z u)
      (by rw [hsub,hM _ hz,hM _ hu])).2.mpr (hsquare _ hu _ hz)
  obtain ⟨b,c,F,hc',hb,hF,hx,hy,hvan⟩ := interpolation (S := M)
    (by rw [hm]; exact hs) (d := w+1) (by have := D.half; change 2*w+1 = fieldSize at this; omega) hsquare
  have hq : 25 ≤ q := by decide
  obtain ⟨U,hU,hsize,hfrac⟩ := concentration hpow D.half hq hM hg hc' hb F hF hx hy hvan
  choose f hf hf' using fun i : U => mem_image.mp (hU i.property)
  have hi : Function.Injective f := by
    intro i j heq
    exact Subtype.ext (by rw [← hf' i,← hf' j,heq])
  have hfr : PaleyMixed.HasMobius (fun i => φ (f i)) q := by
    simp_rw [hf']
    exact hfrac
  exact chart_from_mobius φ σ hσ D.toBase D.negative hS f hi hf
    (by rwa [Fintype.card_coe]) hfr

/-- Three exterior classes together already force a smaller clique. -/
lemma at_most_two [Fact p.Prime] [CharP K p] (hp : q = p^e)
    (D : Plane T q w) (h : Window 24 q) (hV : Reps q V)
    (hr : 4*q.sqrt < (common T V q w).card)
    {n : ℕ} (hs : q ≤ 5*n) (hb : n ≤ (common T V q w).card+2*V.card) :
    V.card ≤ 2 := by
  by_contra! hlt
  have hf := h.few hp D.toBase D.two hV hr
  obtain ⟨W,hw,hc⟩ := exists_subset_card_eq (show 3 ≤ V.card by omega)
  let b := (common T W q w).card
  have hwb : n ≤ b+2*q.sqrt := by
    have he : (common T V q w).card ≤ b := card_le_card (common_anti hw)
    omega
  have hc' := common_near hp D.toBase h.error (hV.sub hw) (by omega)
  rw [hc] at hc'
  have hu := (h.cover (n := b+2*q.sqrt) hc' (Nat.le_add_right ..) le_rfl).1
  change 24*(8*(b+2*q.sqrt)) ≤ 24*q+8*q at hu
  have := h.large
  omega

lemma dichotomy [CharP K 3] (D : Plane T q w)
    (hq : q = fieldSize) (h : Window 24 q) (hS : Full S) (hs : q < 4*S.card) :
    S.card = q ∨ S.card = (q+q % 4)/2 ∨ ∃ r : K, valid q r ∧ S.card = param q w r := by
  obtain ⟨Z,hZ,hn,hr⟩ := chart D hq hS hs
  have hpow : q = 3^151 := hq
  obtain ⟨V,hi,hV,hv⟩ := representatives (q := q) (W := Z \ T)
    (fun v hv ef => (mem_sdiff.mp hv).2 ((D.fix _).mpr ef.symm)) (fun v _ => D.period _)
  have eq : Z ∩ T = common T V q w :=
    (D.intersection hZ).trans (Subset.antisymm (common_anti hi) (common_sat hV hv))
  have hc' : V.card ≤ 2 := by
    apply at_most_two hpow D h hV (by rwa [← eq]) (show q ≤ 5*S.card by omega)
    rw [← eq]
    have ho := (card_le_card hv).trans card_sat
    have := card_sdiff_add_card_inter Z T
    omega
  have sub : V ⊆ Z := hi.trans sdiff_subset
  have cov := hv
  rw [← hn]
  rcases (show V.card = 0 ∨ V.card = 1 ∨ V.card = 2 by omega) with h0|h1|h2
  · rw [card_eq_zero.mp h0] at cov
    exact Or.inl (size_none D hZ cov)
  · obtain ⟨u,rfl⟩ := card_eq_one.mp h1
    exact Or.inr (Or.inl (size_singleton D hZ (hV.free (mem_singleton_self _)) sub cov))
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp h2
  have a : Pair q u v :=
    ⟨hV.free (mem_insert_self ..),hV.free (by simp),hne.symm,hV.apart v (by simp) u (by simp)⟩
  exact Or.inr (Or.inr ⟨_,⟨norm_fixed D _,a.allowed D⟩,size_pair D hZ a sub cov⟩)

/-- A positive fiber gives adjacent representatives without a density estimate. -/
lemma actualPair (D : Plane T q w) (hw : w ≠ 0) (hu : u ≠ u^q) (hr : valid q r) :
    ∃ v, Pair q u v ∧ IsSquare (v-u) ∧ coord q u v*(coord q u v)^q = r := by
  have ht := trace_identity D hw hr.1 hr.2.1 hr.2.2
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (PaleyThird.hits q r).card by omega)
  have hit := mem_hits.mp hz
  obtain ⟨y,b,hb⟩ := decode D hu (hit.1.trans_ne hr.2.1) (hit.1.trans_ne hr.2.2)
  refine ⟨y,b,(sign_inf D b).mp ?_,?_⟩
  · rw [hb]
    exact hit.2
  · rw [hb,hit.1]

lemma realize [CharP K 3] (D : Plane T q w) (hf : q = fieldSize)
    (h : Window 24 q) (hr : valid q r) :
    PaleyThird.occurs K (PaleyThird.level T q w r) := by
  have hw : w ≠ 0 := by have := h.base; have := D.half; omega
  obtain ⟨u,hu⟩ : ∃ u : K, u ≠ u^q := by
    by_contra! h₀
    have ht : (univ : Finset K) ⊆ T := fun x _ => (D.fix _).mpr (h₀ _).symm
    have hi := card_le_card ht
    rw [card_univ,D.order,D.size] at hi
    have := h.base
    nlinarith
  rw [← convert_param D hw hr]
  obtain ⟨v,a,ha,rfl⟩ := actualPair D hw hu hr
  have hC : Clique {u,v} := by
    have hv : IsSquare (u-v) := (mirror_sq D).mpr ha
    simp [Clique,ha,hv]
  obtain ⟨S,hS,hs⟩ := extend_full D.negative (D.combine hC)
  have he := D.confined (show q = 3^151 from hf) h (a.reps D)
    (by rw [card_pair a.diff.symm]; decide) hS.clique hs
  refine ⟨S,hS,size_pair D hS a (subset_union_left.trans hs) ?_⟩
  intro x hx
  have hm := mem_sdiff.mp hx
  exact (mem_union.mp (he hm.1)).resolve_left fun hz => hm.2 (mem_common.mp hz).1

/-- Actual maximal cliques, with only the classical Legendre order input.
Neither a large-field assumption nor a formal halving criterion is required. -/
theorem no_successor [CharP K 3] (D : Plane T q w) (hf : q = fieldSize)
    (A : ∀ N, curveOrders T q w N ↔ allowed N) :
    Even level ∧ PaleySizes.occurs K level ∧ ¬ PaleySizes.occurs K (level+1) := by
  have h : Window 24 q := by rw [hf]; exact ⟨by decide,by decide,by decide⟩
  have hw : w ≠ 0 := by have := h.base; have := D.half; omega
  have h3 : q%4=3 := by rw [hf]; decide
  have ht : 2*(level+1)<q+3 := by rw [hf]; decide
  have hlt : q < 4*(level+1) := by rw [hf]; decide
  have ht' : level+1 < q := by rw [hf]; decide
  refine ⟨Nat.even_iff.mpr (by decide),?_,?_⟩
  · have ha := (A (4*(level-1))).mpr (by decide)
    obtain ⟨a,ga,na,sa⟩ := (PaleySizes.signs D _ ha).1
    have hb := legendre D (recip ga)
    rw [inv_inv,na] at hb
    have hv : PaleyThird.level T q w a⁻¹ = level := by
      rw [PaleyThird.level,ite_eq_right (by rw [inv_pow,inv_eq_one]; exact sa)]
      have : 1 ≤ level := by decide
      omega
    obtain ⟨S,hS,hs⟩ := realize D hf h (show valid q a⁻¹ from recip ga)
    exact ⟨S,⟨off_diagonal.mp hS.clique,
      fun U hU => hS.maximal U (off_diagonal.mpr hU)⟩,hs.trans hv⟩
  · rintro ⟨S,⟨hc,hm⟩,hs⟩
    have hs' := full_of_maximal D.negative (off_diagonal.mpr hc)
      (fun U hu => hm U (off_diagonal.mp hu))
    rcases dichotomy D hf h hs' (by omega) with h1|h2|⟨r,hr,hv⟩
    · omega
    · omega
    rw [convert_param D hw hr] at hv
    have hh := (A _).mp ⟨r⁻¹,recip hr,rfl⟩
    have h4 : 4 ∣ order T w r⁻¹ := hh.1
    have hb := legendre D (show good q r from hr)
    rw [PaleyThird.level] at hv
    split at hv
    · have he : order T w r⁻¹ = 4*(level-2) := by
        have : 4 ≤ level := by decide
        omega
      rw [he] at hh
      exact (show ¬ allowed (4*(level-2)) by decide) hh
    · have he : order T w r⁻¹ = 4*level := by omega
      rw [he] at hh
      exact (show ¬ allowed (4*level) by decide) hh


lemma hasse_upper {N : ℕ} (ha : allowed N) : N ≤ 4*(level-1) := by
  have ht : 4*fieldSize < (4*(J+1))^2 := by decide
  have hb : Nat.dist N (fieldSize+1) < 4*(J+1) := by
    by_contra! h
    exact (not_le.mpr ht) ((Nat.pow_le_pow_left h 2).trans ha.2.1)
  have hm := ha.1
  have he : 4*(level-1) = fieldSize+1+4*J := by decide
  unfold Nat.dist at hb
  omega

/-- Only the two larger levels remain. The additional halving input
rules out the second-list bonus at the very top ordinary order. -/
theorem third [CharP K 3] (D : Plane T q w) (hf : q = fieldSize)
    (A : ∀ N, curveOrders T q w N ↔ allowed N) (H : halves T q w) :
    PaleySizes.occurs K level ∧ level < (q+q%4)/2 ∧ (q+q%4)/2 < q ∧
    ∀ n, level < n → (PaleySizes.occurs K n ↔ n = (q+q%4)/2 ∨ n = q) := by
  have h : Window 24 q := by rw [hf]; exact ⟨by decide,by decide,by decide⟩
  have hw : w ≠ 0 := by have := h.base; have := D.half; omega
  have hc := no_successor D hf A
  refine ⟨hc.2.1, by rw [hf]; decide, by rw [hf]; decide, ?_⟩
  intro n hn
  constructor
  · rintro ⟨S,⟨hc',hm⟩,hs⟩
    have hs' := full_of_maximal D.negative (off_diagonal.mpr hc')
      (fun U hu => hm U (off_diagonal.mp hu))
    have hlt : q < 4*level := by rw [hf]; decide
    rcases dichotomy D hf h hs' (by omega) with h1|h2|⟨r,hr,hv⟩
    · exact Or.inr (hs.symm.trans h1)
    · exact Or.inl (hs.symm.trans h2)
    rw [convert_param D hw hr] at hv
    have hN := (A _).mp ⟨r⁻¹,recip hr,rfl⟩
    have hd : 4 ∣ order T w r⁻¹ := hN.1
    have hu := hasse_upper hN
    have hb := legendre D (show good q r from hr)
    have hn' : n ≠ level+1 := by
      rintro rfl
      exact hc.2.2 ⟨S,⟨hc',hm⟩,hs⟩
    rw [PaleyThird.level] at hv
    split at hv
    · rename_i h₁
      have h8 := (H _ (recip hr)).mpr (Or.inl (by rw [inv_pow,h₁.2,inv_one]))
      have he : 4*(level-1)%8 = 4 := by decide
      omega
    · omega
  have make (n) (hn : PaleyThird.occurs K n) : PaleySizes.occurs K n := by
    obtain ⟨S,hS,hs⟩ := hn
    exact ⟨S,⟨off_diagonal.mp hS.clique,
      fun U hU => hS.maximal U (off_diagonal.mpr hU)⟩,hs⟩
  rintro (rfl | rfl)
  · apply make
    obtain ⟨u,hu⟩ : ∃ u : K, u ≠ u^q := by
      by_contra! h₀
      have ht : (univ : Finset K) ⊆ T := fun x _ => (D.fix _).mpr (h₀ _).symm
      have hi := card_le_card ht
      rw [card_univ,D.order,D.size] at hi
      have := h.base
      nlinarith
    have hv : Reps q {u} := ⟨fun _ _ => D.period _,by simp [hu]⟩
    obtain ⟨S,hS,hs⟩ := extend_full D.negative (D.combine (V := {u}) (by simp [Clique]))
    have he := D.confined (show q = 3^151 from hf) h hv (by simp) hS.clique hs
    refine ⟨S,hS,size_singleton D hS hu (subset_union_left.trans hs) ?_⟩
    intro x hx
    have hm := mem_sdiff.mp hx
    exact (mem_union.mp (he hm.1)).resolve_left fun hz => hm.2 (mem_common.mp hz).1
  · exact make _ (PaleyThird.first D)

end PaleySizes.Parity
