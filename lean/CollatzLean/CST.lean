import CollatzLean.Basic

/-!
# Congettura CST di Terras: la disuguaglianza chiave

Per `T^[j] n = (3^q / 2^j) n + E` (con `q` passi dispari) il tempo di arresto del
coefficiente `τ(n)` è il primo `j` con `3^q < 2^j`. La congettura CST di Terras (1976) dice
che `n` scende sotto se stesso esattamente al passo `τ(n)`.

Qui si dimostra, in aritmetica sui naturali, la disuguaglianza alla base del metodo di
Eliahou (1993) e di Rozier–Terracol (arXiv:2502.00948, Teorema 4.2 e Corollario 4.4),
nella forma in cui la media armonica è sostituita dal minimo `n`:

> se `T^[i] n ≥ n` per ogni `i ≤ j`, allora `2^j · n^q ≤ (3n + 1)^q`.

In particolare un controesempio alla CST con `τ(n) = j` soddisfa
`log₂ 3 < j/q ≤ log₂ (3 + 1/n)`. La parte numerica (frazioni continue di `log₂ 3`) è in
`lab/cst_soglia.py`.
-/

namespace Collatz

/-- Numero di termini dispari tra `n, T n, …, T^[j-1] n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, n => n % 2 + oddCount j (T n)

lemma two_mul_T_ge (x : ℕ) : 3 ^ (x % 2) * x ≤ 2 * T x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [h]; simp only [T, h, ite_true, pow_zero, one_mul]; omega
  · rw [h]; simp only [T, h, one_ne_zero, ite_false, pow_one]; omega

/-- Limite inferiore: `3^q · n ≤ 2^j · T^[j] n`. -/
lemma iterate_lower (j : ℕ) : ∀ n, 3 ^ oddCount j n * n ≤ 2 ^ j * T^[j] n := by
  induction j with
  | zero => intro n; simp [oddCount]
  | succ j ih =>
    intro n
    simp only [oddCount, Function.iterate_succ_apply, pow_add, pow_succ]
    calc 3 ^ (n % 2) * 3 ^ oddCount j (T n) * n
        = 3 ^ oddCount j (T n) * (3 ^ (n % 2) * n) := by ring
      _ ≤ 3 ^ oddCount j (T n) * (2 * T n) := Nat.mul_le_mul_left _ (two_mul_T_ge n)
      _ = 2 * (3 ^ oddCount j (T n) * T n) := by ring
      _ ≤ 2 * (2 ^ j * T^[j] (T n)) := Nat.mul_le_mul_left _ (ih (T n))
      _ = 2 ^ j * 2 * T^[j] (T n) := by ring

lemma two_mul_T_le {m x : ℕ} (hm : m ≤ x) :
    2 * m ^ (x % 2) * T x ≤ (3 * m + 1) ^ (x % 2) * x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [h]; simp only [T, h, ite_true, pow_zero, mul_one, one_mul]; omega
  · rw [h]; simp only [T, h, one_ne_zero, ite_false, pow_one]
    have e : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
    calc 2 * m * ((3 * x + 1) / 2) = m * (2 * ((3 * x + 1) / 2)) := by ring
      _ = m * (3 * x + 1) := by rw [e]
      _ = 3 * m * x + m := by ring
      _ ≤ 3 * m * x + x := by omega
      _ = (3 * m + 1) * x := by ring

/-- Limite superiore: se tutti i termini `T^[i] x` con `i < j` sono `≥ m`, allora
`2^j · m^q · T^[j] x ≤ (3m + 1)^q · x`. -/
lemma iterate_upper (m j : ℕ) : ∀ x, (∀ i < j, m ≤ T^[i] x) →
    2 ^ j * m ^ oddCount j x * T^[j] x ≤ (3 * m + 1) ^ oddCount j x * x := by
  induction j with
  | zero => intro x _; simp [oddCount]
  | succ j ih =>
    intro x hx
    have hx0 : m ≤ x := by simpa using hx 0 (by omega)
    have hT : ∀ i < j, m ≤ T^[i] (T x) := by
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact hx (i + 1) (by omega)
    have h1 := ih (T x) hT
    have h2 := two_mul_T_le hx0
    simp only [oddCount, Function.iterate_succ_apply, pow_add, pow_succ]
    set q := oddCount j (T x)
    set y := T^[j] (T x)
    calc 2 ^ j * 2 * (m ^ (x % 2) * m ^ q) * y
        = (2 ^ j * m ^ q * y) * (2 * m ^ (x % 2)) := by ring
      _ ≤ ((3 * m + 1) ^ q * T x) * (2 * m ^ (x % 2)) := Nat.mul_le_mul_right _ h1
      _ = (3 * m + 1) ^ q * (2 * m ^ (x % 2) * T x) := by ring
      _ ≤ (3 * m + 1) ^ q * ((3 * m + 1) ^ (x % 2) * x) := Nat.mul_le_mul_left _ h2
      _ = (3 * m + 1) ^ (x % 2) * (3 * m + 1) ^ q * x := by ring

/-- Prima di `τ(n)` il coefficiente è `≥ 1`, quindi i termini restano `≥ n`. -/
lemma ge_of_coeff {n i : ℕ} (h : 2 ^ i ≤ 3 ^ oddCount i n) : n ≤ T^[i] n := by
  have hl := iterate_lower i n
  have hp : 0 < 2 ^ i := pow_pos (by norm_num) i
  have : 2 ^ i * n ≤ 2 ^ i * T^[i] n :=
    le_trans (Nat.mul_le_mul_right n h) hl
  exact Nat.le_of_mul_le_mul_left this hp

/-- **Disuguaglianza chiave.** Se `T^[i] n ≥ n` per ogni `i ≤ j` e `n ≥ 1`, allora
`2^j · n^q ≤ (3n + 1)^q`, con `q` il numero di passi dispari nei primi `j`. -/
theorem key_inequality {n j : ℕ} (hn : 1 ≤ n) (hge : ∀ i ≤ j, n ≤ T^[i] n) :
    2 ^ j * n ^ oddCount j n ≤ (3 * n + 1) ^ oddCount j n := by
  have hu := iterate_upper n j n (fun i hi => hge i hi.le)
  have hj := hge j le_rfl
  have : 2 ^ j * n ^ oddCount j n * n ≤ (3 * n + 1) ^ oddCount j n * n :=
    le_trans (Nat.mul_le_mul_left _ hj) hu
  exact Nat.le_of_mul_le_mul_right this hn

/-- **Controesempio alla CST.** Se `j = τ(n)` (coefficiente `≥ 1` prima di `j` e `< 1` al
passo `j`) e `n` non è ancora sceso al passo `j`, allora
`3^q < 2^j` e `2^j · n^q ≤ (3n + 1)^q`, cioè `log₂ 3 < j/q ≤ log₂(3 + 1/n)`. -/
theorem cst_counterexample_bound {n j : ℕ} (hn : 1 ≤ n)
    (hτ : ∀ i < j, 2 ^ i ≤ 3 ^ oddCount i n) (hj : 3 ^ oddCount j n < 2 ^ j)
    (hfail : n ≤ T^[j] n) :
    3 ^ oddCount j n < 2 ^ j ∧ 2 ^ j * n ^ oddCount j n ≤ (3 * n + 1) ^ oddCount j n := by
  refine ⟨hj, key_inequality hn ?_⟩
  intro i hi
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · exact ge_of_coeff (hτ i h)
  · exact hfail

end Collatz
