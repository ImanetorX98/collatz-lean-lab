import CollatzLean.Merge

/-!
# Crivelli di ricongiungimento di Hercher e Angeltveit

Riferimenti:
* C. Hercher, *There are no Collatz m-cycles with m ≤ 91*, J. Integer Seq. 26 (2023),
  Lemmi 8 e 9.
* V. Angeltveit, *An improved algorithm for checking the Collatz conjecture for all
  n < 2^N*, arXiv:2602.10466 (2026), Lemmi 2.6, 2.7, 2.8 e Odd-Even-Even Sieve.

Tutto è scritto per la mappa accelerata `T`.
-/

namespace Collatz

/-! ## Predecessori (Angeltveit, Lemma 2.6) -/

lemma T_pred_two {n : ℕ} (h : n % 3 = 2) : T ((2 * n - 1) / 3) = n := by
  simp only [T]
  split_ifs <;> omega

lemma T3_pred_four {n : ℕ} (h : n % 9 = 4) : T^[3] ((8 * n - 5) / 9) = n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 9 * t + 4 := ⟨n / 9, by omega⟩
  have e : (8 * (9 * t + 4) - 5) / 9 = 8 * t + 3 := by omega
  have h1 : T (8 * t + 3) = 12 * t + 5 := by simp only [T]; split_ifs <;> omega
  have h2 : T (12 * t + 5) = 18 * t + 8 := by simp only [T]; split_ifs <;> omega
  have h3 : T (18 * t + 8) = 9 * t + 4 := by simp only [T]; split_ifs <;> omega
  show T (T (T _)) = _
  rw [e, h1, h2, h3]

/-- **Mod 9 Preimage Sieve.** Se `n ≡ 2, 4, 5, 8 (mod 9)` e `n ≥ 2`, `n` non è il minimo
controesempio. -/
theorem preimage_sieve {n : ℕ} (hn : 2 ≤ n)
    (hmin : ∀ m, 1 ≤ m → m < n → ReachesOne m)
    (h9 : n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 8) : ReachesOne n := by
  rcases h9 with h | h | h | h
  · exact not_minimal_of_merge (m := (2 * n - 1) / 3) (i := 0) (j := 1) hmin
      (by omega) (by omega) (by rw [Function.iterate_one, T_pred_two (by omega)]; rfl)
  · exact not_minimal_of_merge (m := (8 * n - 5) / 9) (i := 0) (j := 3) hmin
      (by omega) (by omega) (by rw [T3_pred_four h]; rfl)
  · exact not_minimal_of_merge (m := (2 * n - 1) / 3) (i := 0) (j := 1) hmin
      (by omega) (by omega) (by rw [Function.iterate_one, T_pred_two (by omega)]; rfl)
  · exact not_minimal_of_merge (m := (2 * n - 1) / 3) (i := 0) (j := 1) hmin
      (by omega) (by omega) (by rw [Function.iterate_one, T_pred_two (by omega)]; rfl)

/-! ## Path-Merging Sieve (Angeltveit, Lemmi 2.7 e 2.8) -/

/-- **Path-Merging Sieve.** Se `m = T^[k] n ≡ 2 (mod 3)` e `(2m - 1)/3 < n`, `n` non è
il minimo controesempio. -/
theorem path_merging_sieve {n k : ℕ} (hmin : ∀ m, 1 ≤ m → m < n → ReachesOne m)
    (h3 : T^[k] n % 3 = 2) (hlt : (2 * T^[k] n - 1) / 3 < n) : ReachesOne n :=
  not_minimal_of_merge (i := k) (j := 1) hmin (by omega) hlt
    (by rw [Function.iterate_one, T_pred_two h3])

lemma two_pow_mod_three (e : ℕ) : 2 ^ e % 3 = if e % 2 = 0 then 1 else 2 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- **Lemma 2.8.** Dopo un passo dispari da `x`, seguito da `e` passi pari che portano a
`m`, vale `m ≡ 2 (mod 3)` se e solo se `e` è pari. -/
theorem mod_three_after_evens {x e m : ℕ} (hx : x % 2 = 1) (h : T x = 2 ^ e * m) :
    m % 3 = 2 ↔ e % 2 = 0 := by
  have hT : T x % 3 = 2 := by simp only [T]; split_ifs <;> omega
  rw [h, Nat.mul_mod, two_pow_mod_three] at hT
  split_ifs at hT with he <;> omega

/-! ## Lemmi 8 e 9 di Hercher (Odd-Even-Even Sieve) -/

lemma T_two_pow_sub_one (k t : ℕ) (ht : 1 ≤ t) :
    T (2 ^ (k + 1) * t - 1) = 2 ^ k * (3 * t) - 1 := by
  have hx : 1 ≤ 2 ^ k * t := Nat.mul_pos (pow_pos (by norm_num) k) ht
  rw [show 2 ^ (k + 1) * t = 2 * (2 ^ k * t) by ring,
    show 2 ^ k * (3 * t) = 3 * (2 ^ k * t) by ring]
  generalize 2 ^ k * t = x at hx ⊢
  simp only [T]
  split_ifs <;> omega

/-- Salita: `T^[k] (2^k t - 1) = 3^k t - 1`. -/
lemma iterate_climb (k : ℕ) : ∀ t, 1 ≤ t → T^[k] (2 ^ k * t - 1) = 3 ^ k * t - 1 := by
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    rw [Function.iterate_succ_apply, T_two_pow_sub_one k t ht, ih (3 * t) (by omega)]
    congr 1
    ring

/-- **Lemma 8 di Hercher.** Se i primi `k` passi da `n` sono dispari, `2^k ∣ n + 1`. -/
lemma odd_steps_dvd (k : ℕ) : ∀ n, (∀ j < k, T^[j] n % 2 = 1) → 2 ^ k ∣ n + 1 := by
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n h
    have hn : n % 2 = 1 := by simpa using h 0 (by omega)
    have hT : ∀ j < k, T^[j] (T n) % 2 = 1 := by
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact h (j + 1) (by omega)
    have h1 := ih (T n) hT
    have e : T n + 1 = 3 * ((n + 1) / 2) := by simp only [T]; split_ifs <;> omega
    rw [e] at h1
    have hcop : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left _ (by norm_num)
    have h2 : 2 ^ k ∣ (n + 1) / 2 := hcop.dvd_of_dvd_mul_left h1
    have e2 : n + 1 = 2 * ((n + 1) / 2) := by omega
    rw [e2, pow_succ, mul_comm (2 ^ k)]
    exact Nat.mul_dvd_mul_left 2 h2

/-- Lemma 9 di Hercher in forma parametrica. -/
theorem hercher_lemma9_param (k t : ℕ) (ht : t % 2 = 1) (h4 : 3 ^ (k + 1) * t % 4 = 1) :
    T^[k + 3] (2 ^ (k + 1) * t - 1) = T^[k + 2] (2 ^ k * t - 1) := by
  have ht1 : 1 ≤ t := by omega
  rw [show k + 3 = 2 + (k + 1) by ring, Function.iterate_add_apply,
    iterate_climb (k + 1) t ht1, show k + 2 = 2 + k by ring, Function.iterate_add_apply,
    iterate_climb k t ht1]
  have hodd : 3 ^ k * t % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]; norm_num [ht]
  rw [show 3 ^ (k + 1) * t = 3 * (3 ^ k * t) by ring] at h4 ⊢
  generalize 3 ^ k * t = x at hodd h4 ⊢
  show T (T _) = T (T _)
  simp only [T]
  split_ifs <;> omega

/-- **Lemma 9 di Hercher.** Se `n` ha esattamente `k ≥ 1` passi dispari seguiti da almeno
due passi pari, le orbite di `n` e `(n - 1)/2` si ricongiungono:
`T^[k+2] n = T^[k+1] ((n - 1)/2)`. -/
theorem hercher_lemma9 {n k : ℕ} (hk : 1 ≤ k) (hodd : ∀ j < k, T^[j] n % 2 = 1)
    (he1 : T^[k] n % 2 = 0) (he2 : T^[k + 1] n % 2 = 0) :
    T^[k + 2] n = T^[k + 1] ((n - 1) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨t, ht⟩ := odd_steps_dvd (k + 1) n hodd
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at ht; omega
    · exact h
  have hn : n = 2 ^ (k + 1) * t - 1 := by omega
  have hn' : (n - 1) / 2 = 2 ^ k * t - 1 := by
    rw [hn, show 2 ^ (k + 1) * t = 2 * (2 ^ k * t) by ring]
    have : 1 ≤ 2 ^ k * t := Nat.mul_pos (pow_pos (by norm_num) k) ht1
    omega
  have hclimb := iterate_climb (k + 1) t ht1
  rw [← hn] at hclimb
  -- `T^[k+1] n = 3^(k+1) t - 1` è pari, quindi `3^(k+1) t` e `t` sono dispari
  rw [hclimb] at he1
  have hpos : 1 ≤ 3 ^ (k + 1) * t := Nat.mul_pos (pow_pos (by norm_num) _) ht1
  have h3odd : 3 ^ (k + 1) * t % 2 = 1 := by omega
  have htodd : t % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [Nat.mul_mod, h] at h3odd; simp at h3odd
    · exact h
  -- il passo successivo è pari: `3^(k+1) t ≡ 1 (mod 4)`
  rw [Function.iterate_succ_apply', hclimb] at he2
  have h4 : 3 ^ (k + 1) * t % 4 = 1 := by
    generalize 3 ^ (k + 1) * t = x at hpos h3odd he2 ⊢
    simp only [T] at he2
    split_ifs at he2 <;> omega
  rw [hn', hn]
  exact hercher_lemma9_param k t htodd h4

/-- **Odd-Even-Even Sieve.** Se da `m = T^[i] n` partono `k ≥ 1` passi dispari e poi due
pari, e `(m - 1)/2` è compreso tra 1 e `n - 1`, allora `n` non è il minimo controesempio. -/
theorem odd_even_even_sieve {n i k : ℕ} (hmin : ∀ m, 1 ≤ m → m < n → ReachesOne m)
    (hk : 1 ≤ k) (hodd : ∀ j < k, T^[j] (T^[i] n) % 2 = 1)
    (he1 : T^[k] (T^[i] n) % 2 = 0) (he2 : T^[k + 1] (T^[i] n) % 2 = 0)
    (h1 : 1 ≤ (T^[i] n - 1) / 2) (hlt : (T^[i] n - 1) / 2 < n) : ReachesOne n :=
  not_minimal_of_merge (i := k + 2 + i) (j := k + 1) hmin h1 hlt
    (by rw [Function.iterate_add_apply]; exact hercher_lemma9 hk hodd he1 he2)

end Collatz
