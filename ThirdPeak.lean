import Conjectures.ArxivProblems.PaleyThirdSpectrum
/-- An extremal certificate using only the cubic-value table.
The quantified upper bound includes maximal cliques below the density cutoff. -/
theorem ThirdPeak.certificate :
  (by
  classical
  exact ∃ Q : ℕ, ∀ q : ℕ, IsPrimePow q → Odd q → Q ≤ q →
    ∀ (E : Type) [Field E] [Fintype E], Fintype.card E = q ^ 2 →
    let T := Finset.univ.filter (fun x : E => x ^ q = x)
    let R := (T.erase 0).erase 1
    let w := (q - 1) / 2
    let weight := fun r : E =>
      (T.filter fun x => (r*x*(x-1)*(x-r)) ^ w = 1).card +
        if q % 4 = 3 ∧ r ^ w = 1 then 8 else 4
    let C := fun S : Finset E => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x-y)
    let M := fun S : Finset E => C S ∧ ∀ U, C U → S ⊆ U → U = S
    let below := fun S : Finset E => M S ∧ S.card < (q + q % 4) / 2
    (∃ S, below S ∧ 2 * S.card = R.sup weight) ∧
    (∀ n, (∀ S, below S → S.card ≤ n) ↔ ∀ r ∈ R, weight r ≤ 2 * n)) := by
  classical
  obtain ⟨Q,h⟩ := Conjectures.ArxivProblems.PaleyThirdSpectrum
  refine ⟨Q,?_⟩
  intro q hp ho hQ E _ _ hE
  obtain ⟨⟨v,hv⟩,hr,hs⟩ := h q hp ho hQ E hE
  intro T R w weight C M below
  let A := fun r : E => (T.filter fun x => (r*x*(x-1)*(x-r)) ^ w = 1).card
  let L := fun r : E => A r / 2 + if q % 4 = 3 ∧ r ^ w = 1 then 4 else 2
  have ok (r : E) : r ∈ R ↔ r ∈ T ∧ r ≠ 0 ∧ r ≠ 1 := by
    simp only [R,Finset.mem_erase]
    tauto
  have info (r : E) (hi : r ∈ R) :
      weight r = 2 * L r ∧ q ≤ 5 * L r ∧ 3 * L r ≤ q := by
    obtain ⟨he,ha,hb⟩ := hr _ ((ok r).mp hi)
    refine ⟨?_,ha,hb⟩
    change 2 ∣ A r at he
    change A r + (if q % 4 = 3 ∧ r ^ w = 1 then 8 else 4) = 2 * L r
    unfold L
    split <;> omega
  have hq := hp.one_lt
  have hv' := (ok v).mpr hv
  have give (r : E) (hi : r ∈ R) : ∃ S, below S ∧ 2*S.card = weight r := by
    obtain ⟨he,_,hb⟩ := info r hi
    obtain ⟨_,S,hS,hc⟩ := (hs (L r)).mpr (Or.inr (Or.inr ⟨r,(ok _).mp hi,rfl⟩))
    change S.card = L r at hc
    exact ⟨S,⟨hS,by omega⟩,by omega⟩
  constructor
  · obtain ⟨u,hu,he⟩ := Finset.exists_mem_eq_sup R (show R.Nonempty from ⟨v,hv'⟩) weight
    rw [he]
    exact give _ hu
  intro n
  constructor
  · intro hb r hi
    obtain ⟨S,hS,he⟩ := give r hi
    have := hb _ hS
    omega
  intro hb S hS
  have bound (r : E) (hi : r ∈ R) : L r ≤ n := by
    have := (info r hi).1
    have := hb r hi
    omega
  by_cases h5 : q ≤ 5*S.card
  · have hlt := hS.2
    rcases (hs S.card).mp ⟨h5,S,hS.1,rfl⟩ with h₁|h₂|⟨r,hi,he⟩
    · omega
    · omega
    change S.card = L r at he
    rw [he]
    exact bound _ ((ok r).mpr hi)
  have := bound v hv'
  have := (info v hv').2.1
  omega
