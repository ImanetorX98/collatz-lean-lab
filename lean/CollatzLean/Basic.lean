import Mathlib

/-!
# Mappa accelerata di Collatz e teorema di Terras sui vettori di parità

* `T n = n / 2` se `n` è pari, `(3n + 1) / 2` se è dispari.
* `parityVec k n` codifica le parità di `n, T n, …, T^[k-1] n` come intero
  `< 2^k` (bit `j` = parità di `T^[j] n`).

Teorema (Terras 1976, Everett 1977): `parityVec k a = parityVec k b` se e solo se
`a ≡ b [MOD 2^k]`; quindi `n mod 2^k ↦ parityVec k n` è una biiezione di
`Fin (2^k)`.
-/

namespace Collatz

/-- Mappa di Collatz accelerata (Terras). -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Vettore di parità dei primi `k` passi di `T`, letto come numero binario. -/
def parityVec : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + 2 * parityVec k (T n)

lemma parityVec_lt (k n : ℕ) : parityVec k n < 2 ^ k := by
  induction k generalizing n with
  | zero => simp [parityVec]
  | succ k ih =>
    have h1 := ih (T n)
    have h2 := Nat.mod_lt n (show 2 > 0 by norm_num)
    simp only [parityVec, pow_succ]
    omega

/-- Spostare `n` di un multiplo di `2^(k+1)` sposta `T n` di un multiplo di `2^k`. -/
lemma T_add (n k m : ℕ) :
    T (n + 2 ^ (k + 1) * m) = T n + 2 ^ k * (3 ^ (n % 2) * m) := by
  have hp : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
  rw [hp]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h, pow_zero, one_mul]
    generalize 2 ^ k * m = x
    have h' : (n + 2 * x) % 2 = 0 := by omega
    simp only [T, h, h', ite_true]
    omega
  · rw [h, pow_one, mul_left_comm (2 ^ k) 3 m]
    generalize 2 ^ k * m = x
    have h' : (n + 2 * x) % 2 = 1 := by omega
    simp only [T, h, h', one_ne_zero, ite_false]
    omega

/-- Periodicità: `parityVec k` dipende solo da `n mod 2^k`. -/
lemma parityVec_add (k : ℕ) : ∀ n m, parityVec k (n + 2 ^ k * m) = parityVec k n := by
  induction k with
  | zero => intro n m; simp [parityVec]
  | succ k ih =>
    intro n m
    have hmod : (n + 2 ^ (k + 1) * m) % 2 = n % 2 := by
      rw [show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by ring, Nat.add_mul_mod_self_left]
    simp only [parityVec]
    rw [T_add, ih, hmod]

lemma parityVec_mod (k n : ℕ) : parityVec k (n % 2 ^ k) = parityVec k n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ k)]
  rw [parityVec_add]

/-- Se due interi hanno la stessa parità e `T a ≡ T b [MOD 2^k]`,
allora `a ≡ b [MOD 2^(k+1)]`. -/
lemma modEq_of_T_modEq {a b k : ℕ} (hab : a % 2 = b % 2)
    (h : T a ≡ T b [MOD 2 ^ k]) : a ≡ b [MOD 2 ^ (k + 1)] := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · have hb : b % 2 = 0 := by omega
    simp only [T, ha, hb, ite_true] at h
    have := Nat.ModEq.mul_left' 2 h
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha),
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb)] at this
    rwa [pow_succ, mul_comm (2 ^ k)]
  · have hb : b % 2 = 1 := by omega
    simp only [T, ha, hb, one_ne_zero, ite_false] at h
    have h2 := Nat.ModEq.mul_left' 2 h
    rw [Nat.mul_div_cancel' (by omega), Nat.mul_div_cancel' (by omega)] at h2
    -- 3a + 1 ≡ 3b + 1 [MOD 2^(k+1)], e 3 è invertibile modulo 2^(k+1)
    have h3 : 3 * a ≡ 3 * b [MOD 2 ^ (k + 1)] := by
      rw [pow_succ, mul_comm (2 ^ k)]
      exact Nat.ModEq.add_right_cancel' 1 h2
    have hcop : Nat.Coprime (2 ^ (k + 1)) 3 :=
      Nat.Coprime.pow_left _ (by norm_num)
    exact Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.gcd_comm] using hcop) h3

/-- **Teorema di Terras.** Due interi hanno lo stesso vettore di parità di
lunghezza `k` se e solo se sono congrui modulo `2^k`. -/
theorem parityVec_eq_iff (k : ℕ) :
    ∀ a b, parityVec k a = parityVec k b ↔ a ≡ b [MOD 2 ^ k] := by
  induction k with
  | zero => intro a b; simp [parityVec, Nat.modEq_one]
  | succ k ih =>
    intro a b
    constructor
    · intro h
      simp only [parityVec] at h
      have hpar : a % 2 = b % 2 := by
        have := congrArg (· % 2) h
        simp only [Nat.add_mul_mod_self_left, Nat.mod_mod] at this
        exact this
      have hT : parityVec k (T a) = parityVec k (T b) := by omega
      exact modEq_of_T_modEq hpar ((ih _ _).1 hT)
    · intro h
      rw [← parityVec_mod, ← parityVec_mod (k + 1) b]
      exact congrArg _ h

/-- **Corollario (biiezione di Terras).** `r ↦ parityVec k r` è una
permutazione di `Fin (2^k)`. -/
theorem parityVec_bijective (k : ℕ) :
    Function.Bijective
      (fun r : Fin (2 ^ k) => (⟨parityVec k r, parityVec_lt k r⟩ : Fin (2 ^ k))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro r s hrs
  have h : parityVec k r = parityVec k s := congrArg Fin.val hrs
  have hm := (parityVec_eq_iff k r s).1 h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hm r.isLt s.isLt)

end Collatz
