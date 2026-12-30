import CollatzLean.Basic

/-!
# Ricongiungimenti di orbite

* `reachesOne_of_merge`: se `T^[i] n = T^[j] m` e `m` arriva a 1, anche `n` ci arriva.
* `not_minimal_of_merge`: se l'orbita di `n` incontra quella di un `m` con `1 ≤ m < n`,
  `n` non è il minimo controesempio.
* Passi su forme affini `a q + b` (vedi `note/ricongiungimenti.md`): in avanti con `a` pari,
  all'indietro nel ramo pari e in quello dispari.
-/

namespace Collatz

/-- L'orbita di `n` sotto `T` raggiunge 1. -/
def ReachesOne (n : ℕ) : Prop := ∃ k, T^[k] n = 1

lemma T_one : T 1 = 2 := by decide
lemma T_two : T 2 = 1 := by decide

lemma iterate_one (t : ℕ) : T^[t] 1 = 1 ∨ T^[t] 1 = 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · exact Or.inr T_one
    · exact Or.inl T_two

lemma reachesOne_iterate {n : ℕ} (h : ReachesOne n) (i : ℕ) : ReachesOne (T^[i] n) := by
  obtain ⟨k, hk⟩ := h
  rcases le_total i k with hik | hki
  · refine ⟨k - i, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hik, hk]
  · have : T^[i] n = T^[i - k] 1 := by
      rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hki]
    rw [this]
    rcases iterate_one (i - k) with h1 | h2
    · exact ⟨0, by simpa using h1⟩
    · exact ⟨1, by simp [h2, T_two]⟩

lemma reachesOne_of_iterate {n i : ℕ} (h : ReachesOne (T^[i] n)) : ReachesOne n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + i, by rw [Function.iterate_add_apply, hk]⟩

theorem reachesOne_of_merge {n m i j : ℕ} (hmerge : T^[i] n = T^[j] m)
    (hm : ReachesOne m) : ReachesOne n :=
  reachesOne_of_iterate (i := i) (hmerge ▸ reachesOne_iterate hm j)

/-- **Criterio del minimo controesempio.** Se ogni `m` con `1 ≤ m < n` arriva a 1 e
l'orbita di `n` incontra quella di uno di essi, allora `n` arriva a 1. -/
theorem not_minimal_of_merge {n m i j : ℕ} (hmin : ∀ m, 1 ≤ m → m < n → ReachesOne m)
    (hm1 : 1 ≤ m) (hmn : m < n) (hmerge : T^[i] n = T^[j] m) : ReachesOne n :=
  reachesOne_of_merge hmerge (hmin m hm1 hmn)

/-! ## Passi su forme affini -/

lemma T_affine_even {a b : ℕ} (q : ℕ) (ha : 2 ∣ a) (hb : b % 2 = 0) :
    T (a * q + b) = a / 2 * q + b / 2 := by
  obtain ⟨a', rfl⟩ := ha
  rw [show 2 * a' * q = 2 * (a' * q) by ring, Nat.mul_div_cancel_left _ two_pos]
  generalize a' * q = x
  simp only [T]
  split_ifs <;> omega

lemma T_affine_odd {a b : ℕ} (q : ℕ) (ha : 2 ∣ a) (hb : b % 2 = 1) :
    T (a * q + b) = 3 * a / 2 * q + (3 * b + 1) / 2 := by
  obtain ⟨a', rfl⟩ := ha
  rw [show 3 * (2 * a') = 2 * (3 * a') by ring, Nat.mul_div_cancel_left _ two_pos,
    show 2 * a' * q = 2 * (a' * q) by ring, show 3 * a' * q = 3 * (a' * q) by ring]
  generalize a' * q = x
  simp only [T]
  split_ifs <;> omega

lemma T_back_even (y : ℕ) : T (2 * y) = y := by
  simp only [T]
  split_ifs <;> omega

lemma T_back_odd {a b : ℕ} (q : ℕ) (ha : 3 ∣ a) (hb : b % 3 = 2)
    (hd : ((2 * b - 1) / 3) % 2 = 1) :
    T (2 * a / 3 * q + (2 * b - 1) / 3) = a * q + b := by
  obtain ⟨a', rfl⟩ := ha
  rw [show 2 * (3 * a') = 3 * (2 * a') by ring, Nat.mul_div_cancel_left _ (by norm_num : 0 < 3),
    show 2 * a' * q = 2 * (a' * q) by ring, show 3 * a' * q = 3 * (a' * q) by ring]
  generalize a' * q = x
  simp only [T]
  split_ifs <;> omega

lemma T_pos {n : ℕ} (h : 0 < n) : 0 < T n := by
  simp only [T]
  split_ifs <;> omega

lemma iterate_pos {n : ℕ} (h : 0 < n) (i : ℕ) : 0 < T^[i] n := by
  induction i with
  | zero => simpa
  | succ i ih => rw [Function.iterate_succ_apply']; exact T_pos ih

lemma T_zero : T 0 = 0 := by decide

lemma iterate_zero_eq (j : ℕ) : T^[j] 0 = 0 :=
  Function.iterate_fixed T_zero j

/-- **Certificato per una classe.** Se `T^[i] (N q + r) = T^[j] (c q + d)` per ogni `q`,
con `c ≤ N` e `c q₀ + d < N q₀ + r`, allora per ogni `q ≥ q₀` con `N q + r ≥ 1`
il numero `N q + r` non è il minimo controesempio. -/
theorem class_certified {N r c d i j q₀ : ℕ}
    (hid : ∀ q, T^[i] (N * q + r) = T^[j] (c * q + d))
    (hc : c ≤ N) (hlt : c * q₀ + d < N * q₀ + r)
    {q : ℕ} (hq : q₀ ≤ q) (hn : 1 ≤ N * q + r)
    (hmin : ∀ m, 1 ≤ m → m < N * q + r → ReachesOne m) :
    ReachesOne (N * q + r) := by
  have hmn : c * q + d < N * q + r := by
    have : c * (q - q₀) ≤ N * (q - q₀) := Nat.mul_le_mul_right _ hc
    have e1 : c * q = c * q₀ + c * (q - q₀) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hq]
    have e2 : N * q = N * q₀ + N * (q - q₀) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hq]
    omega
  have hm1 : 1 ≤ c * q + d := by
    by_contra h0
    have h0' : c * q + d = 0 := by omega
    have := iterate_pos (show 0 < N * q + r by omega) i
    rw [hid q, h0', iterate_zero_eq] at this
    exact absurd this (lt_irrefl 0)
  exact not_minimal_of_merge hmin hm1 hmn (hid q)

/-- Esempio della nota: `T^[6] (256 q + 207) = T (216 q + 175)` per ogni `q`. -/
example (q : ℕ) : T^[6] (256 * q + 207) = T^[1] (216 * q + 175) := by
  show T (T (T (T (T (T (256 * q + 207)))))) = T (216 * q + 175)
  rw [T_affine_odd q ⟨128, rfl⟩ rfl]; norm_num
  rw [T_affine_odd q ⟨192, rfl⟩ rfl]; norm_num
  rw [T_affine_odd q ⟨288, rfl⟩ rfl]; norm_num
  rw [T_affine_odd q ⟨432, rfl⟩ rfl]; norm_num
  rw [T_affine_even q ⟨648, rfl⟩ rfl]; norm_num
  rw [T_affine_even q ⟨324, rfl⟩ rfl, T_affine_odd q ⟨108, rfl⟩ rfl]

end Collatz
