import Branch
import Conjectures.ArxivProblems.PaleyThirdSpectrum.Coordinates

/-! Taylor extension. The sheets are the two truth values. -/
noncomputable section
open scoped Classical
open Finset PaleyEdge PaleyLimit OrbitCompletion
namespace Taylor

variable {K : Type} [Field K] [Fintype K] {q w : ℕ} {T : Finset K}

abbrev V (K : Type) := Option K × Prop
def pos (x : K) : V K := (some x, True)
def pole : V K := (none, True)
def sign : Option K → Option K → Prop
  | some x, some y => IsSquare (x-y)
  | _, _ => True

def adj (x y : V K) : Prop :=
  x.1 ≠ y.1 ∧ ((x.2 ↔ y.2) ↔ sign x.1 y.1)

def Auto (f : V K → V K) : Prop :=
  Function.Bijective f ∧ ∀ x y, adj (f x) (f y) ↔ adj x y

def Same (A B : Finset (V K)) := ∃ f, Auto f ∧ A.image f = B
def up (S : Finset K) := insert pole (S.image pos)

omit [Fintype K] in
lemma Same.trans {A B C : Finset (V K)} (h : Same A B) (k : Same B C) : Same A C := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := k
  exact ⟨g ∘ f,⟨hg.1.comp hf.1,fun x y => (hg.2 _ _).trans (hf.2 x y)⟩,image_image.symm⟩

omit [Fintype K] in
lemma Same.symm {A B : Finset (V K)} (h : Same A B) : Same B A := by
  obtain ⟨f,hf,rfl⟩ := h
  let e := Equiv.ofBijective f hf.1
  refine ⟨e.symm,⟨e.symm.bijective,?_⟩,?_⟩
  · intro x y
    have h' : adj (e (e.symm x)) (e (e.symm y)) ↔ adj (e.symm x) (e.symm y) := hf.2 _ _
    simpa using h'.symm
  · change (A.image e).image e.symm = _
    simp [image_image]

def aff (b c : K) (x : V K) : V K := (x.1.map (sim b c), x.2)

omit [Fintype K] in
lemma affine (b c : K) (hc : c ≠ 0) (hs : Power 2 c) : Auto (aff b c) := by
  have hi := sim_inj hc b
  constructor
  · constructor
    · rintro ⟨x,s⟩ ⟨y,t⟩ h
      cases x <;> cases y <;> simp [aff,hi.eq_iff] at h ⊢ <;> assumption
    · rintro ⟨_|y,t⟩
      · exact ⟨(none,t),rfl⟩
      obtain ⟨x,rfl⟩ := sim_right hc b y
      exact ⟨(some x,t),rfl⟩
  · rintro ⟨x,s⟩ ⟨y,t⟩
    have hsq (x y : K) : IsSquare (sim b c x-sim b c y) ↔ IsSquare (x-y) := by
      simpa only [power_sq] using sim_power hs hc b x y
    cases x <;> cases y <;> simp [adj,sign,aff,hi.eq_iff,hsq]

omit [Fintype K] in
lemma copied {A B : Finset K} (h : Copy A B) : Same (up B) (up A) := by
  obtain ⟨b,c,hc,hs,rfl⟩ := h
  refine ⟨aff b c,affine b c hc hs,?_⟩
  simp only [up,image_insert,image_image]
  rfl

def rev : Option K → Option K
  | none => some 0
  | some x => if x = 0 then none else some x⁻¹

def label : Option K → Prop
  | none => True
  | some x => IsSquare x

def pivot (x : V K) : V K := (rev x.1, x.2 ↔ label x.1)

omit [Fintype K] in
lemma rev_rev (x : Option K) : rev (rev x) = x := by
  cases x with
  | none => simp [rev]
  | some x => by_cases h : x = 0 <;> simp [rev,h]

omit [Fintype K] in
lemma pivot_twice : Function.Involutive (pivot (K := K)) := by
  rintro ⟨x,t⟩
  have h : label (rev x) ↔ label x := by
    cases x with
    | none => simp [rev,label]
    | some x => by_cases hx : x = 0 <;> simp [rev,label,hx]
  simp only [pivot,rev_rev,h]
  exact Prod.ext rfl (propext (by dsimp; tauto))

variable (D : Plane T q w)
include D

lemma parity {x y : Option K} (h : x ≠ y) :
    sign (rev x) (rev y) ↔ (sign x y ↔ (label x ↔ label y)) := by
  have neg (a : K) : IsSquare (-a) ↔ IsSquare a := by
    simpa using PaleyThird.mirror_sq (x := 0) (y := a) D
  cases x with
  | none =>
    cases y with
    | none => contradiction
    | some y => by_cases hy : y = 0 <;> simp [rev,label,sign,hy,neg]
  | some x =>
    cases y with
    | none => by_cases hx : x = 0 <;> simp [rev,label,sign,hx]
    | some y =>
      by_cases hx : x = 0
      · subst x
        simp [rev,label,sign,neg]
      by_cases hy : y = 0
      · subst y
        simp [rev,label,sign,hx]
      have hn : y ≠ x := fun e => h (by rw [e])
      have he : x⁻¹-y⁻¹=(y-x)/(x*y) := by field_simp
      simp only [rev,hx,hy,ite_false,label,sign,he,
        PaleyThird.div_sq D (sub_ne_zero.mpr hn) (mul_ne_zero hx hy),
        PaleyThird.mul_sq D hx hy,PaleyThird.mirror_sq D (x := y) (y := x)]

lemma pivot_auto : Auto (pivot (K := K)) := by
  refine ⟨pivot_twice.bijective,?_⟩
  rintro ⟨x,s⟩ ⟨y,t⟩
  have hi : Function.Injective (rev (K := K)) :=
    Function.LeftInverse.injective rev_rev
  by_cases h : x = y
  · simp [adj,pivot,h]
  simp only [adj,pivot,ne_eq,hi.eq_iff,parity D h]
  tauto

lemma pointed_turn (S : Finset K) (hs : IsClique S) {u : K} (hu : u ∈ S) :
    Same (up S) (up (S.image (turn u 0 1))) := by
  have hf := affine (-u) 1 one_ne_zero unit_power
  have hp := pivot_auto D
  refine ⟨pivot ∘ aff (-u) 1,⟨hp.1.comp hf.1, fun x y =>
    (hp.2 _ _).trans (hf.2 x y)⟩,?_⟩
  have atPole : pivot (aff (-u) 1 pole) = pos 0 := by simp [pole,aff,pivot,rev,label,pos]
  have atMark : pivot (aff (-u) 1 (pos u)) = pole := by
    simp [pos,aff,sim,pivot,rev,label,pole]
  have atOther (x : K) (hx : x ∈ S) (hn : x ≠ u) :
      pivot (aff (-u) 1 (pos x)) = pos (turn u 0 1 x) := by
    simp [pos,aff,sim,pivot,rev,label,turn,show -u+x = x-u by ring,
      sub_ne_zero.mpr hn,hs x hx u hu hn]
  simp only [up,image_insert,image_image,Function.comp_apply,atPole]
  ext y
  simp only [mem_insert,mem_image,Function.comp_apply]
  constructor
  · rintro (rfl|⟨x,hx,rfl⟩)
    · exact Or.inr ⟨u,hu,by simp [turn]⟩
    by_cases e : x = u
    · exact Or.inl (by rw [e,atMark])
    exact Or.inr ⟨x,hx,(atOther x hx e).symm⟩
  · rintro (rfl|⟨x,hx,rfl⟩)
    · exact Or.inr ⟨u,hu,atMark⟩
    by_cases e : x = u
    · exact Or.inl (by simp [turn,e])
    exact Or.inr ⟨x,hx,atOther x hx e⟩

/-- Through the pole, both Paley models are in one Taylor orbit. -/
theorem fusion {d : ℕ} (h : TwoModels K q d) :
    ∃ A : Finset K, Extremal q A ∧ ∀ S : Finset K, Extremal q S → Same (up A) (up S) := by
  obtain ⟨⟨u,hu⟩,H⟩ := h
  have hd := (H u hu).1
  have ha := (hd (direct q d u)).mpr (Or.inl (Copy.refl _))
  refine ⟨_,ha,?_⟩
  intro S hs
  rcases (hd S).mp hs with h₁ | h₂
  · exact copied h₁
  · exact (pointed_turn D _ ha.1 (anchor q d u)).trans (copied h₂)


def Complete (A : Finset (V K)) := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → adj x y

def Full (A : Finset (V K)) :=
  Complete A ∧ ∀ B, Complete B → A ⊆ B → B = A

omit D in
lemma unpack {A : Finset (V K)} (ha : Complete A) (hp : pole ∈ A) :
    ∃ S, A = up S := by
  refine ⟨univ.filter (fun x : K => pos x ∈ A),?_⟩
  ext z
  simp only [up,mem_insert,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    by_cases h' : z = pole
    · exact Or.inl h'
    have hz := ha z h pole hp h'
    rcases z with ⟨_|x,t⟩
    · exact False.elim (hz.1 rfl)
    have ht : t := by simpa [adj,pole,sign] using hz
    have he : pos x = (some x,t) := by simp [pos,ht]
    exact Or.inr ⟨x,he.symm ▸ h,he⟩
  · rintro (rfl|⟨x,hx,rfl⟩)
    · exact hp
    · exact hx

omit D [Field K] [Fintype K] in
lemma orders {A B : Finset K} : up A ⊆ up B ↔ A ⊆ B := by
  constructor
  · intro h x hx
    have := h (show pos x ∈ up A by simp [up,pos,hx])
    simpa [up,pos,pole] using this
  · exact fun h => insert_subset_insert _ (image_subset_image h)

omit D [Fintype K] in
lemma complete_iff (S : Finset K) : Complete (up S) ↔ IsClique S := by
  constructor
  · intro h x hx y hy hn
    have := h (pos x) (by simp [up,pos,hx]) (pos y) (by simp [up,pos,hy])
      (by simp [pos,hn])
    exact (this.2.mp (Iff.rfl : True ↔ True))
  · intro h x hx y hy hn
    simp only [up,mem_insert,mem_image] at hx hy
    rcases hx with rfl | ⟨u,hu,rfl⟩ <;> rcases hy with rfl | ⟨v,hv,rfl⟩
    · contradiction
    · simp [adj,pole,pos,sign]
    · simp [adj,pole,pos,sign]
    have huv : u ≠ v := by simpa [pos] using hn
    simp [adj,pos,sign,huv,h u hu v hv huv]

omit D in
lemma up_full {S : Finset K} :
    Full (up S) ↔ IsClique S ∧ ∀ B, IsClique B → S ⊆ B → B = S := by
  rw [Full,complete_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h B hb hs
    have e := h (up B) ((complete_iff B).mpr hb) (orders.mpr hs)
    exact Subset.antisymm (orders.mp (by rw [e])) hs
  · intro h B hb hs
    obtain ⟨U,rfl⟩ := unpack hb (hs (by simp [up]))
    rw [h _ ((complete_iff U).mp hb) (orders.mp hs)]

omit D [Fintype K] in
lemma up_card (S : Finset K) : (up S).card = S.card + 1 := by
  have hi : Function.Injective (pos (K:=K)) := by intro x y; simp [pos]
  rw [up,card_insert_of_notMem (by simp [pole,pos]),card_image_of_injective _ hi]

omit D [Fintype K] in
lemma full_image {f : V K → V K} (hf : Auto f) {A : Finset (V K)} (ha : Full A) :
    Full (A.image f) := by
  constructor
  · intro x hx y hy hn
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (hf.2 _ _).mpr (ha.1 a ha' b hb (mt (congrArg f) hn))
  · intro B hb hs
    let e := Equiv.ofBijective f hf.1
    have hh : Complete (B.image e.symm) := by
      intro x hx y hy hn
      obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
      apply (hf.2 _ _).mp
      change adj (e (e.symm a)) (e (e.symm b))
      simpa using hb a ha' b hb' (mt (congrArg e.symm) hn)
    have eqn := ha.2 _ hh (fun a h => mem_image.mpr
      ⟨e a,hs (mem_image.mpr ⟨a,h,rfl⟩),e.symm_apply_apply _⟩)
    change B = A.image e
    rw [← eqn]
    simp [image_image]

lemma to_pole (x : V K) : ∃ f, Auto f ∧ f x = pole := by
  have h : ∃ f, Auto f ∧ (f x).1 = none := by
    rcases x with ⟨_|a,t⟩
    · exact ⟨id,⟨Function.bijective_id,fun _ _ => Iff.rfl⟩,rfl⟩
    have hf := affine (-a) 1 one_ne_zero unit_power
    have hp := pivot_auto D
    exact ⟨pivot ∘ aff (-a) 1,⟨hp.1.comp hf.1,fun _ _ =>
      (hp.2 _ _).trans (hf.2 _ _)⟩,by simp [aff,pivot,rev,sim]⟩
  obtain ⟨f,hf,he⟩ := h
  let g (z : V K) : V K := (z.1,z.2 ↔ (f x).2)
  have hg : Auto g := by
    have hi : Function.Involutive g := by
      intro z
      exact Prod.ext rfl (propext (by simp only [g]; tauto))
    refine ⟨hi.bijective,?_⟩
    intro a b
    by_cases hx : (f x).2 <;> simp [g,adj,hx]
    tauto
  exact ⟨g ∘ f,⟨hg.1.comp hf.1,fun _ _ => (hg.2 _ _).trans (hf.2 _ _)⟩,
    by simp [g,pole,he]⟩

/-- The two-model classification gives exactly one orbit of maximal cliques
with one additional vertex in the Taylor extension. -/
theorem one_orbit {d : ℕ} (h : TwoModels K q d) :
    ∃ A : Finset (V K), Full A ∧ 2*A.card = q + q%4 + 2 ∧
      ∀ B : Finset (V K), Full B → 2*B.card = q + q%4 + 2 → Same A B := by
  obtain ⟨S,hS,hh⟩ := fusion D h
  refine ⟨up S,up_full.mpr ⟨hS.1,hS.2.1⟩,by rw [up_card]; have := hS.2.2; omega,?_⟩
  intro B hb hsize
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨f,hf,he⟩ := to_pole D x
  have h' := full_image hf hb
  obtain ⟨U,hu⟩ := unpack h'.1 (mem_image.mpr ⟨x,hx,he⟩)
  rw [hu] at h'
  have he' := up_full.mp h'
  have hc := congrArg Finset.card hu
  rw [up_card,card_image_of_injective _ hf.1.1] at hc
  exact (hh U ⟨he'.1,he'.2,by omega⟩).trans (Same.symm ⟨f,hf,hu⟩)

end Taylor
