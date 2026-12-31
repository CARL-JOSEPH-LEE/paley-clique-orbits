import Orders

/-! Finite arithmetic for the third size. No asymptotic threshold is specialized
by the kernel. Signs of the two endpoints at a square are handled in the paper. -/

namespace PaleySizes

/-- Arithmetic description of the two lists, with A the predicate on orders. -/
def lists (q : ℕ) (A : ℕ → Prop) (s : ℕ) :=
  ∃ N, A N ∧ (s=N/4+1 ∨ (q%4=3 ∧ 8 ∣ N ∧ s=N/4+3))

theorem of_orders {K : Type} [Field K] [Fintype K] {T : Finset K} {w q : ℕ}
    {A : ℕ → Prop} (h : ∀ N, curveOrders T q w N ↔ A N) (s : ℕ) :
    values T q w s ↔ lists q A s := by simp only [values,lists,h]

/-- For d = 4 or 8 the top two candidates cannot both have excluded traces.
The endpoint exception, if any, has trace divisible by the characteristic. -/
theorem top_two {p q low high d : ℕ} {A : ℕ → Prop}
    (hd : d = 4 ∨ d = 8) (hp : ¬ p ∣ d) (hlen : low + 2*d ≤ high)
    (upper : ∀ N, A N → N ≤ high)
    (ordinary : ∀ N, low ≤ N → N ≤ high → d ∣ N → ¬p ∣ Nat.dist N (q+1) → A N) :
    let U := high/d*d
    ∃ M, (M=U ∨ M=U-d) ∧ A M ∧ d ∣ M ∧ ∀ N, A N → d ∣ N → N ≤ M := by
  intro U
  have hdu : d ∣ U := dvd_mul_left d _
  have hu : U ≤ high ∧ low+d ≤ U := by
    rcases hd with rfl|rfl <;> dsimp [U] <;> omega
  have hu' (N) (ha : A N) (hn : d ∣ N) : N ≤ U := by
    have := upper N ha
    rcases hd with rfl|rfl <;> dsimp [U] <;> omega
  by_cases ha : A U
  · exact ⟨U,Or.inl rfl,ha,hdu,hu'⟩
  have hdv : d ∣ U-d := Nat.dvd_sub hdu (dvd_refl _)
  have hv : A (U-d) := by
    apply ordinary _ (by omega) (by omega) hdv
    intro h
    have h' : p ∣ Nat.dist U (q+1) := by
      by_contra hh
      exact ha (ordinary _ (by omega) hu.1 hdu hh)
    apply hp
    unfold Nat.dist at h h'
    by_cases e : U ≤ q+1
    · have z := Nat.dvd_sub h h'
      rwa [show (U-d-(q+1)+(q+1-(U-d)))-(U-(q+1)+(q+1-U)) = d by omega] at z
    by_cases e' : q+1 ≤ U-d
    · have z := Nat.dvd_sub h' h
      rwa [show (U-(q+1)+(q+1-U))-(U-d-(q+1)+(q+1-(U-d))) = d by omega] at z
    have z := dvd_add h h'
    rwa [show U-d-(q+1)+(q+1-(U-d))+(U-(q+1)+(q+1-U)) = d by omega] at z
  refine ⟨U-d,Or.inr rfl,hv,hdv,?_⟩
  intro N hN hn
  have h1 := hu' N hN hn
  have h2 : N ≠ U := by rintro rfl; contradiction
  rcases hd with rfl|rfl <;> omega

/-- For q = 3 modulo 4, the two ordinary orders used in the paper
supply adjacent sizes above the Kiermaier--Kurz threshold. -/
theorem neighbours {q : ℕ} (hq : 103 ≤ q) (hc : q%4=3) {A : ℕ → Prop}
    (ordinary : ∀ t, t^2 ≤ 4*q → 4 ∣ q+1+t → Nat.Coprime t q → A (q+1+t))
    (h5 : ¬5 ∣ q) :
    let n := (q+1)/4+5
    2*((q+1)/8)+5 ≤ n ∧ lists q A n ∧ lists q A (n+1) := by
  intro n
  have ht : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
  have hu : Nat.Coprime 5 q := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5
  refine ⟨by omega,⟨_,ordinary 16 (by norm_num; omega) (by omega) (ht.pow_left 4),
    Or.inl (by omega)⟩,⟨_,ordinary 20 (by norm_num; omega) (by omega)
      ((ht.pow_left 2).mul_left hu),Or.inl (by omega)⟩⟩

namespace Parity
def fieldSize : ℕ := 3^151
def J : ℕ := 526774490438124034348714302172053826
def level : ℕ := (fieldSize+1)/4 + J + 1

/-- The Hasse interval and the allowed even traces for this odd extension. -/
def allowed (N : ℕ) :=
  4 ∣ N ∧ Nat.dist N (fieldSize+1) ^ 2 ≤ 4*fieldSize ∧
    (N = fieldSize+1 ∨ ¬ 3 ∣ Nat.dist N (fieldSize+1))

instance (N : ℕ) : Decidable (allowed N) := by unfold allowed; infer_instance

theorem obstruction :
    4*J^2 ≤ fieldSize ∧ fieldSize < 4*(J+1)^2 ∧ J%6 = 4 ∧
    fieldSize % 4 = 3 ∧ level%2 = 0 ∧ fieldSize < 4*level ∧
    2*(level+1) < fieldSize+3 ∧ lists fieldSize allowed level ∧
    ¬ lists fieldSize allowed (level+1) := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    ⟨4*(level-1),by decide,Or.inl (by decide)⟩,?_⟩
  rintro ⟨N,hN,he⟩
  have hm := hN.1
  rcases he with e | ⟨_,_,e⟩
  · have h : N = 4*level := by omega
    rw [h] at hN
    exact (show ¬ allowed (4*level) by decide) hN
  · have h : N = 4*(level-2) := by omega
    rw [h] at hN
    exact (show ¬ allowed (4*(level-2)) by decide) hN

/-- Explicit sizes used to apply the pair interpolation argument from
the density paper, §§3–4. These are numerical checks, not a new oracle. -/
def rows := 6*2^148-1
def width := 12*8^2*153*fieldSize/rows+1
theorem widths :
    (10000*width)^2 < fieldSize ∧ (100*(56*width+48))^2 < fieldSize ∧
    (fieldSize-1)/2+8 = ((3^148-1)/2)*27 + 21 ∧
    4*((fieldSize-1)/2+8) < 16*level := by decide

end Parity
end PaleySizes
