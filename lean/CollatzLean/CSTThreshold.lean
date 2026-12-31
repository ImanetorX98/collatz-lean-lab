import Mathlib
import CollatzLean.CST

/-!
# Soglia esplicita per la congettura CST

Formalizza il certificato di `nota/cst-threshold.tex` (Teorema 1): un controesempio `n`
alla congettura CST con `n ≥ N = 2.8·10^19` ha `τ(n) ≥ 10 439 860 591`.
Combinato con il Corollario 5.4 di Rozier–Terracol (CST per `n ≤ 2.8·10^19`, preso qui come
ipotesi perché è un risultato numerico esterno) dà: la CST vale per ogni `n ≥ 2` con
`τ(n) < 10 439 860 591`.

Struttura:
1. lemma di Farey sui naturali;
2. dalle disuguaglianze di `cst_counterexample_bound` a `a/b < j/q < c/d`;
3. le due disuguaglianze numeriche giganti `2^a < 3^b` e `(3N+1)^d < 2^c N^d`, dimostrate
   tramite limiti razionali di `log 2` e `log (3/2)` a 22 cifre (serie di Mathlib).

Frazioni vicine (`bc - ad = 1`):
`a/b = 9809721694/6189245291 < log₂ 3`, `c/d = 630138897/397573379 > log₂ (3 + 1/N)`.
-/

open Real Finset

namespace Collatz

/-! ## 1. Lemma di Farey -/

/-- Ogni frazione `p/q` strettamente compresa tra due frazioni vicine `a/b < c/d`
(`bc - ad = 1`) ha numeratore `p ≥ a + c`. -/
lemma farey_numerator {a b c d p q : ℕ} (hdet : b * c = a * d + 1)
    (h1 : a * q < p * b) (h2 : p * d < c * q) : a + c ≤ p := by
  have hdet' : (b : ℤ) * c = a * d + 1 := by exact_mod_cast hdet
  have key : (p : ℤ) = a * ((c : ℤ) * q - d * p) + c * ((b : ℤ) * p - a * q) := by
    linear_combination (-(p : ℤ)) * hdet'
  have hu : (1 : ℤ) ≤ c * q - d * p := by
    have : ((p * d : ℕ) : ℤ) < ((c * q : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at this; linarith
  have hv : (1 : ℤ) ≤ b * p - a * q := by
    have : ((a * q : ℕ) : ℤ) < ((p * b : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at this; linarith
  have ha : (0 : ℤ) ≤ a := by positivity
  have hc : (0 : ℤ) ≤ c := by positivity
  have : (a : ℤ) + c ≤ p := by nlinarith
  exact_mod_cast this

/-! ## 2. Confronto dei rapporti -/

/-- Da `2^a < 3^b` e `3^q < 2^j` segue `a/b < j/q`. -/
lemma ratio_lower {a b j q : ℕ} (hb : 0 < b) (hab : 2 ^ a < 3 ^ b) (hj : 3 ^ q < 2 ^ j) :
    a * q < j * b := by
  by_contra h
  push Not at h
  have h1 : 3 ^ (q * b) < 2 ^ (j * b) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_lt_pow_left hj hb.ne'
  have h2 : 2 ^ (j * b) ≤ 2 ^ (a * q) := Nat.pow_le_pow_right (by norm_num) h
  have h3 : 2 ^ (a * q) ≤ 3 ^ (b * q) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left hab.le q
  rw [Nat.mul_comm q b] at h1
  exact absurd (lt_of_lt_of_le h1 (h2.trans h3)) (lt_irrefl _)

/-- Da `(3N+1)^d < 2^c N^d`, `2^j n^q ≤ (3n+1)^q` e `N ≤ n` segue `j/q < c/d`. -/
lemma ratio_upper {c d j q n N : ℕ} (hq : 0 < q) (hN : 0 < N) (hNn : N ≤ n)
    (hcd : (3 * N + 1) ^ d < 2 ^ c * N ^ d) (hk : 2 ^ j * n ^ q ≤ (3 * n + 1) ^ q) :
    j * d < c * q := by
  by_contra h
  push Not at h
  have A : 2 ^ (j * d) * n ^ (q * d) ≤ (3 * n + 1) ^ (q * d) := by
    have := Nat.pow_le_pow_left hk d
    rwa [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at this
  have B : (3 * N + 1) ^ (q * d) < 2 ^ (c * q) * N ^ (q * d) := by
    have := Nat.pow_lt_pow_left hcd hq.ne'
    rwa [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm d q] at this
  have C : (3 * n + 1) * N ≤ (3 * N + 1) * n := by nlinarith
  have C' : (3 * n + 1) ^ (q * d) * N ^ (q * d) ≤ (3 * N + 1) ^ (q * d) * n ^ (q * d) := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left C _
  have D : 2 ^ (c * q) ≤ 2 ^ (j * d) := Nat.pow_le_pow_right (by norm_num) h
  have hP : 0 < n ^ (q * d) := pow_pos (by omega) _
  generalize 2 ^ (c * q) = X at *
  generalize 2 ^ (j * d) = Y at *
  generalize n ^ (q * d) = P at *
  generalize N ^ (q * d) = Q at *
  generalize (3 * n + 1) ^ (q * d) = R at *
  generalize (3 * N + 1) ^ (q * d) = S at *
  have s1 : X * Q * P ≤ Y * P * Q := by
    calc X * Q * P = X * (P * Q) := by ring
      _ ≤ Y * (P * Q) := Nat.mul_le_mul_right _ D
      _ = Y * P * Q := by ring
  have s2 : Y * P * Q ≤ R * Q := Nat.mul_le_mul_right _ A
  have s3 : S * P < X * Q * P := Nat.mul_lt_mul_of_pos_right B hP
  exact absurd (s1.trans (s2.trans C')) (not_le.mpr s3)

/-! ## 3. Limiti razionali sui logaritmi (22 cifre) -/

lemma log_two_bounds :
    (6931471805599453094171 / 10 ^ 22 : ℝ) < log 2 ∧
      log 2 < 6931471805599453094174 / 10 ^ 22 := by
  have z := Real.abs_log_sub_add_sum_range_le (x := (1 / 2 : ℝ)) (by norm_num) 75
  rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
    Real.log_inv] at z
  obtain ⟨z1, z2⟩ := abs_le.mp z
  norm_num [Finset.sum_range_succ] at z1 z2
  constructor <;> linarith

lemma log_three_halves_bounds :
    (4054651081081643819779 / 10 ^ 22 : ℝ) < log 3 - log 2 ∧
      log 3 - log 2 < 4054651081081643819782 / 10 ^ 22 := by
  have z := Real.abs_log_sub_add_sum_range_le (x := (1 / 3 : ℝ)) (by norm_num) 48
  rw [show |(1 / 3 : ℝ)| = 1 / 3 by norm_num, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num)] at z
  obtain ⟨z1, z2⟩ := abs_le.mp z
  norm_num [Finset.sum_range_succ] at z1 z2
  constructor <;> linarith

/-! ## 4. Le due disuguaglianze numeriche -/

/-- Passaggio ai logaritmi, con esponenti variabili (per non far calcolare a Lean le
potenze giganti). -/
lemma nat_pow_lt_of_log {x y m k : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : (m : ℝ) * Real.log x < k * Real.log y) : x ^ m < y ^ k := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have : (x : ℝ) ^ m < (y : ℝ) ^ k := by
    rw [← Real.log_lt_log_iff (pow_pos hx' _) (pow_pos hy' _), Real.log_pow, Real.log_pow]
    exact h
  exact_mod_cast this

lemma nat_pow_lt_mul_pow_of_log {x y z m k l : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : (m : ℝ) * Real.log x < k * Real.log y + l * Real.log z) : x ^ m < y ^ k * z ^ l := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have : (x : ℝ) ^ m < (y : ℝ) ^ k * (z : ℝ) ^ l := by
    rw [← Real.log_lt_log_iff (pow_pos hx' _) (mul_pos (pow_pos hy' _) (pow_pos hz' _)),
      Real.log_mul (pow_pos hy' _).ne' (pow_pos hz' _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow]
    exact h
  exact_mod_cast this

/-- `9809721694/6189245291 < log₂ 3`. -/
theorem two_pow_a_lt : (2 : ℕ) ^ 9809721694 < 3 ^ 6189245291 := by
  obtain ⟨l2lo, l2hi⟩ := log_two_bounds
  obtain ⟨dlo, dhi⟩ := log_three_halves_bounds
  apply nat_pow_lt_of_log (by norm_num) (by norm_num)
  push_cast
  linarith

/-- `log₂ (3 + 1/N) < 630138897/397573379` con `N = 2.8·10^19`. -/
theorem pow_c_gt :
    (84000000000000000001 : ℕ) ^ 397573379 <
      2 ^ 630138897 * (28000000000000000000 : ℕ) ^ 397573379 := by
  obtain ⟨l2lo, l2hi⟩ := log_two_bounds
  obtain ⟨dlo, dhi⟩ := log_three_halves_bounds
  have hx := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < 84000000000000000001 / 84000000000000000000 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),
    show (84000000000000000000 : ℝ) = 3 * 28000000000000000000 by norm_num,
    Real.log_mul (by norm_num) (by norm_num),
    show (84000000000000000001 : ℝ) / (3 * 28000000000000000000) - 1
      = 1 / 84000000000000000000 by norm_num] at hx
  apply nat_pow_lt_mul_pow_of_log (by norm_num) (by norm_num) (by norm_num)
  push_cast
  linarith

/-! ## 5. Teoremi finali -/

/-- **Soglia.** Un controesempio alla CST con `n ≥ 2.8·10^19` e `τ(n) = j`
(coefficiente `≥ 1` prima di `j`, `< 1` al passo `j`, ma `T^[j] n ≥ n`) ha
`j ≥ 10 439 860 591`. -/
theorem cst_threshold {n j : ℕ} (hn : 28000000000000000000 ≤ n)
    (hτ : ∀ i < j, 2 ^ i ≤ 3 ^ oddCount i n) (hj : 3 ^ oddCount j n < 2 ^ j)
    (hfail : n ≤ T^[j] n) : 10439860591 ≤ j := by
  obtain ⟨h1, h2⟩ := cst_counterexample_bound (by omega) hτ hj hfail
  generalize oddCount j n = q at h1 h2
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      have : 2 ^ j ≤ 1 := by simpa using h2
      have : 1 < 2 ^ j := by simpa using h1
      omega
    · exact h
  have L := ratio_lower (by norm_num) two_pow_a_lt h1
  have hc : (3 * 28000000000000000000 + 1) ^ 397573379 <
      2 ^ 630138897 * 28000000000000000000 ^ 397573379 := by
    rw [show (3 * 28000000000000000000 + 1 : ℕ) = 84000000000000000001 from rfl]
    exact pow_c_gt
  have U := ratio_upper hq (by norm_num) hn hc h2
  have := farey_numerator (a := 9809721694) (b := 6189245291) (c := 630138897)
    (d := 397573379) (by norm_num) L U
  omega

/-- **Corollario.** Assumendo una forma ristretta del Corollario 5.4 di Rozier–Terracol
(che vale per `2 ≤ m ≤ 2.8·10^19`; qui si chiede solo `2 ≤ m < 2.8·10^19`, perché l'estremo
è coperto da `cst_threshold`), la CST vale per ogni `n ≥ 2` con `τ(n) < 10 439 860 591`. -/
theorem cst_of_small_tau
    (hRT : ∀ m j, 2 ≤ m → m < 28000000000000000000 →
      (∀ i < j, 2 ^ i ≤ 3 ^ oddCount i m) → 3 ^ oddCount j m < 2 ^ j → T^[j] m < m)
    {n j : ℕ} (hn : 2 ≤ n)
    (hτ : ∀ i < j, 2 ^ i ≤ 3 ^ oddCount i n) (hj : 3 ^ oddCount j n < 2 ^ j)
    (hsmall : j < 10439860591) : T^[j] n < n := by
  by_contra hfail
  push Not at hfail
  by_cases hN : n < 28000000000000000000
  · exact absurd (hRT n j hn hN hτ hj) (not_lt.mpr hfail)
  · have := cst_threshold (by omega) hτ hj hfail
    omega

end Collatz
