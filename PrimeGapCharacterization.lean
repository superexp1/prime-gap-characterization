import Mathlib

/-!
# The Consecutive-Prime Gap Characterization Theorem

For any integers `2 ≤ p < q`, the 3D Euler-product inequality
```
  (p + 1) * (q + 1) * (n / ψ(n)) + p * q * (J₂(n) / n²)
    ≤ ((p + 1) * (q + 1) - 1) * (φ(n) / n) + (p * q + 1)
```
holds for **every** `n ≠ 0` **if and only if** there is no prime strictly between `p` and `q`.

This module proves:
- `prime_gap_3d_real_finset`: Master inequality for arbitrary finite real sets disjoint from `(P, Q)`.
- `prime_gap_3d_euler_prod`: Generalized `k`-th power Euler-product form (`k ≥ 1`).
- `prime_gap_3d_iff`: Exact `↔` characterization of prime-free intervals `(p, q)`.
- `prime_gap_3d_two_three` & `prime_gap_3d_three_five`: Concrete consecutive-prime facets.
-/

namespace PrimeGapCharacterization

/-! ### Part 1: The Consecutive-Prime Gap Characterization Theorem -/

private lemma prod_le_one_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ g i) (h1 : ∀ i ∈ s, g i ≤ 1) :
    ∏ i ∈ s, g i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, g i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, g i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Master 3D gap inequality for arbitrary finite sets of reals `> 1` disjoint from `(P, Q)`:
for `1 < P < Q` and `S` with `∀ x ∈ S, 1 < x ∧ (x ≤ P ∨ Q ≤ x)`,
```
  ((P + 1)*(Q + 1) - 1) * ∏(1 - 1/x) + (P*Q + 1)
    ≥ (P + 1)*(Q + 1) * ∏(x/(x + 1)) + P*Q * ∏(1 - 1/x^2).
``` -/
theorem prime_gap_3d_real_finset {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ)
    (P Q : ℝ) (hP : 1 < P) (hPQ : P < Q)
    (hS : ∀ i ∈ S, 1 < f i ∧ (f i ≤ P ∨ Q ≤ f i)) :
    (P + 1) * (Q + 1) * (∏ i ∈ S, (f i / (f i + 1))) +
      P * Q * (∏ i ∈ S, (1 - 1 / (f i) ^ 2)) ≤
      ((P + 1) * (Q + 1) - 1) * (∏ i ∈ S, (1 - 1 / f i)) + (P * Q + 1) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    linarith
  | @insert a s has ih =>
    have ⟨ha1, ha_out⟩ := hS a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 1 < f i ∧ (f i ≤ P ∨ Q ≤ f i) := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have hih := ih hs
    set u := ∏ i ∈ s, (f i / (f i + 1))
    set v := ∏ i ∈ s, (1 - 1 / f i)
    set w := ∏ i ∈ s, (1 - 1 / (f i) ^ 2)
    have hu_pos : 0 < u := Finset.prod_pos fun i hi => div_pos (by linarith [(hs i hi).1]) (by linarith [(hs i hi).1])
    have hu_le1 : u ≤ 1 := by
      refine prod_le_one_real s _ (fun i hi => div_nonneg (by linarith [(hs i hi).1]) (by linarith [(hs i hi).1]))
        (fun i hi => (div_le_one (by linarith [(hs i hi).1])).mpr (by linarith))
    have hw_pos : 0 < w := by
      refine Finset.prod_pos fun i hi => ?_
      have hi1 := (hs i hi).1
      have : 1 / (f i) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      linarith
    have hw_le1 : w ≤ 1 := by
      refine prod_le_one_real s _ (fun i hi => ?_) (fun i hi => ?_)
      · have hi1 := (hs i hi).1
        have : 1 / (f i) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
      · have : 0 ≤ 1 / (f i) ^ 2 := by positivity
        linarith
    have hv_eq : v = u * w := by
      simp only [u, v, w, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi0 : f i ≠ 0 := by linarith [(hs i hi).1]
      have hi1 : f i + 1 ≠ 0 := by linarith [(hs i hi).1]
      field_simp
      ring
    have hv_pos : 0 < v := by rw [hv_eq]; exact mul_pos hu_pos hw_pos
    -- Rewrite the `insert a s` products
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.prod_insert has]
    change (P + 1) * (Q + 1) * (f a / (f a + 1) * u) + P * Q * ((1 - 1 / (f a) ^ 2) * w) ≤
        ((P + 1) * (Q + 1) - 1) * ((1 - 1 / f a) * v) + (P * Q + 1)
    -- Step difference: `Δ = (P+1)(Q+1)*u/(f a + 1) + P*Q*w/(f a)^2 - ((P+1)(Q+1)-1)*v/(f a) ≥ 0`!
    set r := f a
    have hr0 : 0 < r := by linarith
    have hr1 : 0 < r + 1 := by linarith
    have hstep_eq :
        (((P + 1) * (Q + 1) - 1) * ((1 - 1 / r) * v) + (P * Q + 1)) -
          ((P + 1) * (Q + 1) * (r / (r + 1) * u) + P * Q * ((1 - 1 / r ^ 2) * w)) =
        ((((P + 1) * (Q + 1) - 1) * v + (P * Q + 1)) - ((P + 1) * (Q + 1) * u + P * Q * w)) +
          ((P + 1) * (Q + 1) * u / (r + 1) + P * Q * w / r ^ 2 - ((P + 1) * (Q + 1) - 1) * v / r) := by
      have hrne : r ≠ 0 := ne_of_gt hr0
      have hr1ne : r + 1 ≠ 0 := ne_of_gt hr1
      field_simp
      ring
    -- Since `v = u * w ≤ u` and `v = u * w ≤ w`, we lower-bound `u ≥ v` and `w ≥ v`!
    have hv_le_u : v ≤ u := by rw [hv_eq]; nlinarith
    have hv_le_w : v ≤ w := by rw [hv_eq]; nlinarith
    have hPQ_pos : 0 < P * Q := mul_pos (by linarith) (by linarith)
    have hP1Q1_pos : 0 < (P + 1) * (Q + 1) := mul_pos (by linarith) (by linarith)
    have hdelta_ge :
        v * ((P + 1) * (Q + 1) / (r + 1) + P * Q / r ^ 2 - ((P + 1) * (Q + 1) - 1) / r) ≤
        (P + 1) * (Q + 1) * u / (r + 1) + P * Q * w / r ^ 2 - ((P + 1) * (Q + 1) - 1) * v / r := by
      have h1 : (P + 1) * (Q + 1) * v / (r + 1) ≤ (P + 1) * (Q + 1) * u / (r + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le_u (le_of_lt hP1Q1_pos)) (le_of_lt hr1)
      have h2 : P * Q * v / r ^ 2 ≤ P * Q * w / r ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le_w (le_of_lt hPQ_pos)) (sq_nonneg r)
      linarith [show v * ((P + 1) * (Q + 1) / (r + 1) + P * Q / r ^ 2 - ((P + 1) * (Q + 1) - 1) / r) =
          (P + 1) * (Q + 1) * v / (r + 1) + P * Q * v / r ^ 2 - ((P + 1) * (Q + 1) - 1) * v / r by ring]
    have hquad_eq :
        (P + 1) * (Q + 1) / (r + 1) + P * Q / r ^ 2 - ((P + 1) * (Q + 1) - 1) / r =
        (r - P) * (r - Q) / (r ^ 2 * (r + 1)) := by
      have hrne : r ≠ 0 := ne_of_gt hr0
      have hr1ne : r + 1 ≠ 0 := ne_of_gt hr1
      field_simp
      ring
    have hquad_nn : 0 ≤ (r - P) * (r - Q) / (r ^ 2 * (r + 1)) := by
      refine div_nonneg ?_ (by positivity)
      rcases ha_out with hle | hge
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    have hdelta_nn : 0 ≤ (P + 1) * (Q + 1) * u / (r + 1) + P * Q * w / r ^ 2 - ((P + 1) * (Q + 1) - 1) * v / r := by
      rw [hquad_eq] at hdelta_ge
      have := mul_nonneg (le_of_lt hv_pos) hquad_nn
      linarith
    linarith

/-- Generalized `k`-th power Euler-product form of the Consecutive-Prime Gap Theorem. -/
theorem prime_gap_3d_euler_prod (p q n k : ℕ) (hp : 2 ≤ p) (hpq : p < q) (hk : 1 ≤ k)
    (hgap : ∀ r ∈ n.primeFactors, r ≤ p ∨ q ≤ r) :
    ((p : ℝ) ^ k + 1) * ((q : ℝ) ^ k + 1) * (∏ r ∈ n.primeFactors, (1 + (1 : ℝ) / (r : ℝ) ^ k))⁻¹ +
      (p : ℝ) ^ k * (q : ℝ) ^ k * (∏ r ∈ n.primeFactors, (1 - (1 : ℝ) / (r : ℝ) ^ (2 * k))) ≤
      (((p : ℝ) ^ k + 1) * ((q : ℝ) ^ k + 1) - 1) * (∏ r ∈ n.primeFactors, (1 - (1 : ℝ) / (r : ℝ) ^ k)) +
      ((p : ℝ) ^ k * (q : ℝ) ^ k + 1) := by
  have hP : (1 : ℝ) < (p : ℝ) ^ k := one_lt_pow₀ (by exact_mod_cast (show 1 < p by omega)) (by omega : k ≠ 0)
  have hPQ : (p : ℝ) ^ k < (q : ℝ) ^ k :=
    pow_lt_pow_left₀ (by exact_mod_cast hpq) (Nat.cast_nonneg p) (by omega : k ≠ 0)
  have hS : ∀ r ∈ n.primeFactors, (1 : ℝ) < (r : ℝ) ^ k ∧ ((r : ℝ) ^ k ≤ (p : ℝ) ^ k ∨ (q : ℝ) ^ k ≤ (r : ℝ) ^ k) := by
    intro r hr
    have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).one_lt
    refine ⟨one_lt_pow₀ hr1 (by omega : k ≠ 0), ?_⟩
    rcases hgap r hr with hle | hge
    · exact Or.inl (pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast hle) k)
    · exact Or.inr (pow_le_pow_left₀ (Nat.cast_nonneg q) (by exact_mod_cast hge) k)
  have hmain := prime_gap_3d_real_finset n.primeFactors (fun r => (r : ℝ) ^ k) ((p : ℝ) ^ k) ((q : ℝ) ^ k) hP hPQ hS
  have hinv_eq : (∏ r ∈ n.primeFactors, (1 + (1 : ℝ) / (r : ℝ) ^ k))⁻¹ =
      ∏ r ∈ n.primeFactors, ((r : ℝ) ^ k / ((r : ℝ) ^ k + 1)) := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrne : (r : ℝ) ^ k ≠ 0 := by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos
      positivity
    field_simp
  have hsq_eq : ∏ r ∈ n.primeFactors, (1 - (1 : ℝ) / (r : ℝ) ^ (2 * k)) =
      ∏ r ∈ n.primeFactors, (1 - 1 / ((r : ℝ) ^ k) ^ 2) := by
    refine Finset.prod_congr rfl fun r _ => by rw [← pow_mul, mul_comm k 2]
  rw [hinv_eq, hsq_eq]
  exact hmain

/-- **Exact `iff` Characterization of Prime-Free Intervals `(p, q)`:**
For any integers `2 ≤ p < q`, the 3D Euler-product inequality
```
  (p+1)*(q+1) * (n/ψ(n)) + p*q * (J₂(n)/n²) ≤ ((p+1)*(q+1) - 1) * (φ(n)/n) + (p*q + 1)
```
holds for **every** `n ≠ 0` **if and only if** there is no prime strictly between `p` and `q`. -/
theorem prime_gap_3d_iff (p q : ℕ) (hp : 2 ≤ p) (hpq : p < q) :
    (∀ n : ℕ, n ≠ 0 →
      ((p : ℝ) + 1) * ((q : ℝ) + 1) * (∏ r ∈ n.primeFactors, (1 + (1 : ℝ) / (r : ℝ)))⁻¹ +
        (p : ℝ) * (q : ℝ) * (∏ r ∈ n.primeFactors, (1 - (1 : ℝ) / (r : ℝ) ^ 2)) ≤
        (((p : ℝ) + 1) * ((q : ℝ) + 1) - 1) * (∏ r ∈ n.primeFactors, (1 - (1 : ℝ) / (r : ℝ))) +
        ((p : ℝ) * (q : ℝ) + 1)) ↔
    (∀ r : ℕ, Nat.Prime r → r ≤ p ∨ q ≤ r) := by
  constructor
  · intro hall r hr
    by_contra hnot
    have hlt_p : p < r := by omega
    have hlt_q : r < q := by omega
    have hspec := hall r hr.ne_zero
    rw [Nat.Prime.primeFactors hr, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton] at hspec
    have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
    have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    have hrne : (r : ℝ) ≠ 0 := ne_of_gt hr0
    have hr1ne : (r : ℝ) + 1 ≠ 0 := ne_of_gt hr1
    have hdiff_eq :
        ((((p : ℝ) + 1) * ((q : ℝ) + 1) - 1) * (1 - 1 / (r : ℝ)) + ((p : ℝ) * (q : ℝ) + 1)) -
        (((p : ℝ) + 1) * ((q : ℝ) + 1) * (1 + 1 / (r : ℝ))⁻¹ + (p : ℝ) * (q : ℝ) * (1 - 1 / (r : ℝ) ^ 2)) =
        (((r : ℝ) - (p : ℝ)) * ((r : ℝ) - (q : ℝ))) / ((r : ℝ) ^ 2 * ((r : ℝ) + 1)) := by
      field_simp
      ring
    have hpr : (p : ℝ) < (r : ℝ) := by exact_mod_cast hlt_p
    have hrq : (r : ℝ) < (q : ℝ) := by exact_mod_cast hlt_q
    have hneg : (((r : ℝ) - (p : ℝ)) * ((r : ℝ) - (q : ℝ))) / ((r : ℝ) ^ 2 * ((r : ℝ) + 1)) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by positivity)
    linarith
  · intro hgap n _
    have h := prime_gap_3d_euler_prod p q n 1 hp hpq le_rfl (fun r hr => hgap r (Nat.prime_of_mem_primeFactors hr))
    simpa only [pow_one, mul_one] using h

/-- Concrete consecutive-prime facet `(p, q) = (2, 3)`:
`12 * (n/ψ(n)) + 6 * (J₂(n)/n²) ≤ 11 * (φ(n)/n) + 7` for all `n ≠ 0`. -/
theorem prime_gap_3d_two_three (n : ℕ) (hn : n ≠ 0) :
    12 * (∏ r ∈ n.primeFactors, (1 + (1 : ℝ) / (r : ℝ)))⁻¹ +
      6 * (∏ r ∈ n.primeFactors, (1 - (1 : ℝ) / (r : ℝ) ^ 2)) ≤
      11 * (∏ r ∈ n.primeFactors, (1 - (1 : ℝ) / (r : ℝ))) + 7 := by
  have h := (prime_gap_3d_iff 2 3 le_rfl (by omega)).mpr (fun r _ => by omega) n hn
  norm_num at h
  simpa only [one_div] using h

/-- Concrete consecutive-prime facet `(p, q) = (3, 5)`:
`24 * (n/ψ(n)) + 15 * (J₂(n)/n²) ≤ 23 * (φ(n)/n) + 16` for all `n ≠ 0`. -/
theorem prime_gap_3d_three_five (n : ℕ) (hn : n ≠ 0) :
    24 * (∏ r ∈ n.primeFactors, (1 + (1 : ℝ) / (r : ℝ)))⁻¹ +
      15 * (∏ r ∈ n.primeFactors, (1 - (1 : ℝ) / (r : ℝ) ^ 2)) ≤
      23 * (∏ r ∈ n.primeFactors, (1 - (1 : ℝ) / (r : ℝ))) + 16 := by
  have hgap : ∀ r : ℕ, Nat.Prime r → r ≤ 3 ∨ 5 ≤ r := by
    intro r hr
    by_contra hnot
    have hr4 : r = 4 := by omega
    subst hr4
    exact absurd hr (by decide)
  have h := (prime_gap_3d_iff 3 5 (by omega) (by omega)).mpr hgap n hn
  norm_num at h
  simpa only [one_div] using h


end PrimeGapCharacterization
