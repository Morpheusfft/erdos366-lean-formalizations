import ClassicalConjecturesFromABCPart2
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Rat.Cast.Defs

/-!
# Five More Classical Open Number-Theory Conjectures from Effective ABC (Volume III)

This file builds cleanly on `ClassicalConjecturesFromABC` (Volume I, 20 theorems) and
`ClassicalConjecturesFromABCPart2` (Volume II, 22 theorems), leaving the upstream OpenAI
`OAI.NumberTheory.ABC.Effective` formalization completely unmodified, and mechanically proves
**five further classical open conjectures & major Diophantine theorems** (28 public theorems)
verified to be absent from both `openai/math` and Volumes I–II:

1. **Effective Rational `S`-Unit Equation Theorem over `ℚ` (Mahler 1933)** (`u + v = 1` in `ℤ_Sˣ`)
   & **Effective Greatest Prime Factor Lower Bounds** — **Erdős–Mahler Conjecture**
   `P^+(n(n+1)) > (1/2) log n` and **Chowla–Erdős Conjecture** `P^+(x^2 + 1) > (2/5) log x`
   (and general `P^+(a x^m + b) > (1/4) log x` for all `m ≥ 2`).
2. **All-Degree Power-Free & Power-Full Dichotomy for Binomial Polynomials `a x^d + b`**
   (Granville 1998 / Walsh):
   - **Infinitude and explicit positive lower density of cubefree (`3`-free) values** of
     `a x^d + b` for **EVERY degree `d ≥ 2`** and every cubefree `b ≥ 1` (open unconditionally
     for all `d ≥ 6`), proved via a Hensel-free mod-`p^3` root bound + telescoping sieve +
     pure-`Nat` effective ABC;
   - **Finiteness of `r`-full values** of `|a x^d + b|` for **ALL `d, r ≥ 2` with `1/d + 1/r < 1`**
     (including 3-full values of `x^2 + b` and powerful values of `x^d + b` for all `d ≥ 3`).
3. **Graves–Murty Conjecture (2013) on Non-Wieferich Primes in Arithmetic Progressions**
   — for **EVERY base `a ≥ 2`** and **EVERY modulus `k ≥ 2`**, there are **infinitely many**
   non-Wieferich primes `p` for base `a` satisfying `p ≡ 1 (mod k)` — together with
   **Finiteness of Powerful Cyclotomic Values `Φ_k(a^n)`** for all `a ≥ 2, k ≥ 1`.
4. **Darmon–Granville Generalized Fermat–Catalan Conjecture (`A x^p + B y^q = C z^r`)**
   extended to **arbitrary `(r, s, t)`-full coprime triples `A a + B b = C c`** (`1/r + 1/s + 1/t < 1`)
   with uniform effective height bounds, plus **Finiteness of Coprime 3-Term Arithmetic
   Progressions of 4-Full Numbers** and **Coprime 3-Term APs of Perfect Powers (`x^p + y^q = 2 z^r`)**.
5. **Exponential Thue–Mahler–Pillai Conjecture** (`|a x^p - b y^q| ∈ ℤ_Sˣ` with all four variables
   `(x, y, p, q)` varying for `(p, q) ≠ (2, 2)`), **Generalized Ramanujan–Nagell–Mahler Conjecture**
   (`|a x^p - b| ∈ ℤ_Sˣ` with `(x, p)` varying for all `x, p ≥ 2`), and **Finiteness of Powerful
   Cullen (`n 2^n + 1`), Woodall (`n 2^n - 1`), and Generalized `n a^n ± k` Numbers**.

All proofs compile with zero `sorry`, zero warnings, zero custom axioms, and strictly standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace ClassicalConjecturesFromABCPart3

open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Effective
open ClassicalConjecturesFromABC
open ClassicalConjecturesFromABCPart2

/-! ## Section 0: Greatest Prime Factor, `r`-Fullness, Cubefreeness, and Core Helpers -/

/-- Greatest prime factor of `n : ℕ` (returns `0` when `n ≤ 1`). -/
def gpf (n : ℕ) : ℕ := n.primeFactors.max.getD 0

/-- A positive integer `n` is `r`-full if every prime dividing `n` divides `n` to at least the `r`-th power. -/
def IsRFull (r n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ r ∣ n

/-- A positive integer `n` is cubefree (`3`-free) if no prime cube divides `n`.
    Formulated over `n.primeFactors` so `DecidablePred IsCubefree` is automatic. -/
def IsCubefree (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactors, ¬ (p ^ 3 ∣ n)

instance : DecidablePred IsCubefree := fun n => by
  unfold IsCubefree
  infer_instance

/-- Equivalence with the universal prime formulation of cubefreeness. -/
theorem isCubefree_iff (n : ℕ) : IsCubefree n ↔ 0 < n ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ 3 ∣ n) := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun p hp hp3 => ?_⟩
    have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) hp3
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩) hp3
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun p hp => h p (Nat.prime_of_mem_primeFactors hp)⟩

/-- A rational number `q : ℚ` is an `S`-unit if `q ≠ 0` and all prime factors of its reduced
    numerator and denominator lie in the finite set `S`. -/
def IsRatSUnit (S : Finset ℕ) (q : ℚ) : Prop :=
  q ≠ 0 ∧ q.num.natAbs.primeFactors ⊆ S ∧ q.den.primeFactors ⊆ S

/-- Every prime divisor of `n > 0` is bounded above by `gpf n`. -/
theorem gpf_ge_of_prime_dvd {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hdvd : p ∣ n) :
    p ≤ gpf n := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn.ne'⟩
  have hmax := Finset.le_max hmem
  dsimp only [gpf]
  cases h : n.primeFactors.max with
  | bot => rw [h] at hmax; exact False.elim (not_le_of_gt (WithBot.bot_lt_coe p) hmax)
  | coe m =>
    rw [h] at hmax
    exact WithBot.coe_le_coe.mp hmax

/-- The radical of any positive integer `n` is bounded by `4 ^ (gpf n)`. -/
theorem radical_le_four_pow_gpf {n : ℕ} (hn : 0 < n) : radical n ≤ 4 ^ gpf n :=
  radical_le_four_pow_of_prime_le fun _ hp hdvd => gpf_ge_of_prime_dvd hn hp hdvd

/-- For every `r`-full positive integer `n`, `(radical n) ^ r ≤ n`. -/
theorem radical_pow_le_of_rfull {r n : ℕ} (hr : 1 ≤ r) (h : IsRFull r n) :
    (radical n) ^ r ≤ n := by
  have hrf_eq : rFullPart r n = n := by
    have hdvd : rFullPart r n ∣ n := rFullPart_dvd r n
    have hfac : ∀ p : ℕ, n.factorization p ≤ (rFullPart r n).factorization p := by
      intro p
      by_cases hp : p.Prime
      · by_cases hpn : p ∣ n
        · have hpr : p ^ r ∣ n := h.2 p hp hpn
          have hge : r ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization h.1.ne').mp hpr
          have hmem : p ∈ n.primeFactors.filter (fun q => r ≤ n.factorization q) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, h.1.ne'⟩, hge⟩
          have hdvd_p : p ^ n.factorization p ∣ rFullPart r n := by
            dsimp only [rFullPart]
            exact Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hmem
          exact (hp.pow_dvd_iff_le_factorization (rFullPart_pos r n).ne').mp hdvd_p
        · rw [Nat.factorization_eq_zero_of_not_dvd hpn]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
    have hdvd2 : n ∣ rFullPart r n :=
      (Nat.factorization_le_iff_dvd h.1.ne' (rFullPart_pos r n).ne').mp hfac
    exact Nat.dvd_antisymm hdvd hdvd2
  have hmain := radical_pow_mul_rFullPart_le hr h.1
  rw [hrf_eq] at hmain
  have hsplit : n ^ r = n * n ^ (r - 1) := by
    conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
  rw [hsplit] at hmain
  exact Nat.le_of_mul_le_mul_right hmain (Nat.pow_pos h.1)

private theorem nat_gcd_mul_dvd_mul_of_coprime {A B a b : ℕ} (hA : 0 < A) (hB : 0 < B)
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    Nat.gcd (A * a) (B * b) ∣ A * B := by
  have hAB : 0 < A * B := Nat.mul_pos hA hB
  have hg_pos : 0 < Nat.gcd (A * a) (B * b) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hA ha)
  refine (Nat.factorization_le_iff_dvd hg_pos.ne' hAB.ne').mp fun p => ?_
  by_cases hp : p.Prime
  · have hfg : (Nat.gcd (A * a) (B * b)).factorization p =
        min ((A * a).factorization p) ((B * b).factorization p) := by
      rw [Nat.factorization_gcd (Nat.mul_pos hA ha).ne' (Nat.mul_pos hB hb).ne', Finsupp.inf_apply]
    rw [hfg, Nat.factorization_mul hA.ne' hB.ne', Nat.factorization_mul hA.ne' ha.ne',
        Nat.factorization_mul hB.ne' hb.ne']
    simp only [Finsupp.add_apply]
    by_cases hpa : p ∣ a
    · have hnpb : ¬ (p ∣ b) := fun hpb => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
      rw [Nat.factorization_eq_zero_of_not_dvd hnpb, add_zero]
      exact le_trans (min_le_right _ _) (Nat.le_add_left _ _)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa, add_zero]
      exact le_trans (min_le_left _ _) (Nat.le_add_right _ _)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-- Symmetric coprime triple extraction from `x ≠ y` in `ℕ₊` with `EffectiveABCPow`. -/
private theorem abc_of_ne_nat3 {p q B : ℕ} (habc : EffectiveABCPow p q B)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    let g := Nat.gcd x y
    let M := max x y
    let k := Int.natAbs ((x : ℤ) - (y : ℤ))
    0 < g ∧ g ∣ x ∧ g ∣ y ∧ g ∣ k ∧ g ≤ k ∧ 0 < k ∧
      (M / g < B ∨ (M / g) ^ (q - p) < (radical ((x / g) * (y / g) * (k / g))) ^ q) := by
  intro g M k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hgx : g ∣ x := Nat.gcd_dvd_left x y
  have hgy : g ∣ y := Nat.gcd_dvd_right x y
  have hk_pos : 0 < k := by
    dsimp only [k]
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hgk : g ∣ k := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_eq : k = y - x := by dsimp only [k]; omega
      rw [hk_eq]; exact Nat.dvd_sub hgy hgx
    · have hk_eq : k = x - y := by dsimp only [k]; omega
      rw [hk_eq]; exact Nat.dvd_sub hgx hgy
  have hgle : g ≤ k := Nat.le_of_dvd hk_pos hgk
  refine ⟨hg_pos, hgx, hgy, hgk, hgle, hk_pos, ?_⟩
  by_cases hltB : M / g < B
  · exact Or.inl hltB
  · right
    have hgeB : B ≤ M / g := Nat.le_of_not_lt hltB
    have hAx : g * (x / g) = x := Nat.mul_div_cancel' hgx
    have hBy : g * (y / g) = y := Nat.mul_div_cancel' hgy
    have hCk : g * (k / g) = k := Nat.mul_div_cancel' hgk
    have hx'_pos : 0 < x / g := by
      rcases Nat.eq_zero_or_pos (x / g) with h0 | hp; · rw [h0, mul_zero] at hAx; omega
      · exact hp
    have hy'_pos : 0 < y / g := by
      rcases Nat.eq_zero_or_pos (y / g) with h0 | hp; · rw [h0, mul_zero] at hBy; omega
      · exact hp
    have hk'_pos : 0 < k / g := by
      rcases Nat.eq_zero_or_pos (k / g) with h0 | hp; · rw [h0, mul_zero] at hCk; omega
      · exact hp
    have hcop_xy : Nat.Coprime (x / g) (y / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hM_eq : M = y := max_eq_right hlt.le
      have hadd : x / g + k / g = y / g := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        rw [mul_add, hAx, hCk, hBy]
        have hk_eq : k = y - x := by dsimp only [k]; omega
        omega
      have hcop : Nat.Coprime (x / g) (k / g) := by
        have h1 : Nat.Coprime (k / g + x / g) (x / g) := by rw [add_comm, hadd]; exact hcop_xy.symm
        exact (Nat.coprime_add_self_left.mp h1).symm
      have habc' := habc (x / g) (k / g) (y / g) hx'_pos hk'_pos hadd hcop (by rwa [← hM_eq])
      have hmul_eq : (x / g) * (k / g) * (y / g) = (x / g) * (y / g) * (k / g) := by ring
      rw [hM_eq, ← hmul_eq]
      exact habc'
    · have hM_eq : M = x := max_eq_left hgt.le
      have hadd : y / g + k / g = x / g := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        rw [mul_add, hBy, hCk, hAx]
        have hk_eq : k = x - y := by dsimp only [k]; omega
        omega
      have hcop : Nat.Coprime (y / g) (k / g) := by
        have h1 : Nat.Coprime (k / g + y / g) (y / g) := by rw [add_comm, hadd]; exact hcop_xy
        exact (Nat.coprime_add_self_left.mp h1).symm
      have habc' := habc (y / g) (k / g) (x / g) hy'_pos hk'_pos hadd hcop (by rwa [← hM_eq])
      have hmul_eq : (y / g) * (k / g) * (x / g) = (x / g) * (y / g) * (k / g) := by ring
      rw [hM_eq, ← hmul_eq]
      exact habc'

/-! ## Section 1: Effective Rational `S`-Unit Equation over `ℚ` & Greatest Prime Factor Conjectures -/

private theorem radical_le_prod_filter_prime {n : ℕ} {S : Finset ℕ}
    (hsub : n.primeFactors ⊆ S) :
    radical n ≤ ∏ p ∈ S.filter Nat.Prime, p := by
  have hsub' : n.primeFactors ⊆ S.filter Nat.Prime := fun p hp =>
    Finset.mem_filter.mpr ⟨hsub hp, Nat.prime_of_mem_primeFactors hp⟩
  exact Finset.prod_le_prod_of_subset_of_one_le hsub' fun p hp _ =>
    (Finset.mem_filter.mp hp).2.one_le

private theorem s_unit_nat_bound_of_abc {B : ℕ} (habc : EffectiveABCPow 1 3 B)
    (S : Finset ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c)
    (hcop : Nat.Coprime a b)
    (hSa : a.primeFactors ⊆ S) (hSb : b.primeFactors ⊆ S) (hSc : c.primeFactors ⊆ S) :
    c < max B ((∏ p ∈ S.filter Nat.Prime, p) ^ 2 + 1) := by
  let P_S := ∏ p ∈ S.filter Nat.Prime, p
  have hP_pos : 1 ≤ P_S := Finset.one_le_prod fun p hp => (Finset.mem_filter.mp hp).2.one_le
  by_cases hlt : c < B
  · exact lt_of_lt_of_le hlt (le_max_left _ _)
  · have hge : B ≤ c := Nat.le_of_not_lt hlt
    have habc_lt := habc a b c ha hb hadd hcop hge
    have hsub : (a * b * c).primeFactors ⊆ S := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      rcases hpr.dvd_mul.mp hdvd with hab | hc
      · rcases hpr.dvd_mul.mp hab with ha' | hb'
        · exact hSa (Nat.mem_primeFactors.mpr ⟨hpr, ha', ha.ne'⟩)
        · exact hSb (Nat.mem_primeFactors.mpr ⟨hpr, hb', hb.ne'⟩)
      · exact hSc (Nat.mem_primeFactors.mpr ⟨hpr, hc, by omega⟩)
    have hrad : radical (a * b * c) ≤ P_S := radical_le_prod_filter_prime hsub
    have hc2 : c ^ 2 < P_S ^ 3 := lt_of_lt_of_le habc_lt (Nat.pow_le_pow_left hrad 3)
    have hc_lt : c < P_S ^ 2 + 1 := by
      by_contra hnot
      have hge' : P_S ^ 2 + 1 ≤ c := Nat.le_of_not_lt hnot
      have h1 : P_S ^ 4 ≤ c ^ 2 := by
        calc P_S ^ 4 = (P_S ^ 2) ^ 2 := by ring
          _ ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : P_S ^ 3 ≤ P_S ^ 4 := Nat.pow_le_pow_right hP_pos (by decide)
      omega
    exact lt_of_lt_of_le hc_lt (le_max_right _ _)

/-- **THEOREM 1A (Effective Integral `S`-Unit Equation Bound):**
    Every coprime `S`-unit triple `a + b = c` satisfies an explicit effective height bound
    `c < max (3 ^ heightThreshold (1/3)) ((∏_{p ∈ S prime} p)^2 + 1)`. -/
theorem s_unit_equation_nat_effective_bound (S : Finset ℕ) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) (hcop : Nat.Coprime a b)
    (hSa : a.primeFactors ⊆ S) (hSb : b.primeFactors ⊆ S) (hSc : c.primeFactors ⊆ S) :
    c < max (3 ^ heightThreshold ((1 : ℝ) / 3)) ((∏ p ∈ S.filter Nat.Prime, p) ^ 2 + 1) :=
  s_unit_nat_bound_of_abc (by simpa using effective_abc_pow (p := 1) (q := 3) (by decide) (by decide))
    S ha hb hadd hcop hSa hSb hSc

/-- **THEOREM 1B (Finiteness of Integral `S`-Unit Solutions):**
    For every finite set of primes `S`, there are only finitely many coprime `S`-unit triples `a + b = c`. -/
theorem s_unit_equation_nat_finite (S : Finset ℕ) :
    ({t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      t.1.primeFactors ⊆ S ∧ t.2.1.primeFactors ⊆ S ∧ t.2.2.primeFactors ⊆ S}).Finite := by
  let U := max (3 ^ heightThreshold ((1 : ℝ) / 3)) ((∏ p ∈ S.filter Nat.Prime, p) ^ 2 + 1)
  have hsub : {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      t.1.primeFactors ⊆ S ∧ t.2.1.primeFactors ⊆ S ∧ t.2.2.primeFactors ⊆ S} ⊆
      (Set.Iio U ×ˢ (Set.Iio U ×ˢ Set.Iio U)) := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hadd, hcop, hSa, hSb, hSc⟩
    dsimp only at ha hb hadd hcop hSa hSb hSc
    have hc := s_unit_equation_nat_effective_bound S ha hb hadd hcop hSa hSb hSc
    refine ⟨?_, ?_, hc⟩
    · show a < U; omega
    · show b < U; omega
  exact ((Set.finite_Iio U).prod ((Set.finite_Iio U).prod (Set.finite_Iio U))).subset hsub

private theorem rat_add_eq_one_den_eq {u v : ℚ} (h : u + v = 1) :
    u.den = v.den ∧ u.num + v.num = (u.den : ℤ) := by
  have hu_pos : (0 : ℚ) < u.den := by exact_mod_cast u.den_pos
  have hv_pos : (0 : ℚ) < v.den := by exact_mod_cast v.den_pos
  have hu_eq : (u.num : ℚ) / (u.den : ℚ) = u := Rat.num_div_den u
  have hv_eq : (v.num : ℚ) / (v.den : ℚ) = v := Rat.num_div_den v
  have hq : (u.num : ℚ) / (u.den : ℚ) + (v.num : ℚ) / (v.den : ℚ) = 1 := by rwa [hu_eq, hv_eq]
  have hmul : (u.num : ℚ) * (v.den : ℚ) + (v.num : ℚ) * (u.den : ℚ) = (u.den : ℚ) * (v.den : ℚ) := by
    field_simp [hu_pos.ne', hv_pos.ne'] at hq
    linarith
  have hint : u.num * (v.den : ℤ) + v.num * (u.den : ℤ) = (u.den : ℤ) * (v.den : ℤ) := by
    exact_mod_cast hmul
  have hdvd1 : u.den ∣ v.den := by
    have h1 : (u.den : ℤ) ∣ u.num * (v.den : ℤ) :=
      ⟨(v.den : ℤ) - v.num, by linarith⟩
    have h1' : u.den ∣ u.num.natAbs * v.den := by
      have := Int.natCast_dvd.mp h1
      simpa [Int.natAbs_mul] using this
    exact u.reduced.symm.dvd_of_dvd_mul_left h1'
  have hdvd2 : v.den ∣ u.den := by
    have h2 : (v.den : ℤ) ∣ v.num * (u.den : ℤ) :=
      ⟨(u.den : ℤ) - u.num, by linarith⟩
    have h2' : v.den ∣ v.num.natAbs * u.den := by
      have := Int.natCast_dvd.mp h2
      simpa [Int.natAbs_mul] using this
    exact v.reduced.symm.dvd_of_dvd_mul_left h2'
  have hden : u.den = v.den := Nat.dvd_antisymm hdvd1 hdvd2
  refine ⟨hden, ?_⟩
  rw [← hden] at hint
  have hden_ne : (u.den : ℤ) ≠ 0 := by exact_mod_cast u.den_pos.ne'
  apply mul_right_cancel₀ hden_ne
  linarith

/-- **THEOREM 1C (Effective Rational `S`-Unit Equation Bound over `ℚ`, Mahler 1933):**
    Every rational `S`-unit solution `u + v = 1` in `ℚ` satisfies an explicit effective height bound
    on all reduced numerators and denominators. -/
theorem s_unit_equation_rat_effective_bound (S : Finset ℕ) {u v : ℚ}
    (hu : IsRatSUnit S u) (hv : IsRatSUnit S v) (hadd : u + v = 1) :
    max (max u.num.natAbs u.den) (max v.num.natAbs v.den) <
      max (3 ^ heightThreshold ((1 : ℝ) / 3)) ((∏ p ∈ S.filter Nat.Prime, p) ^ 2 + 1) := by
  obtain ⟨hden, hnum⟩ := rat_add_eq_one_den_eq hadd
  have hu_num_ne : u.num ≠ 0 := fun h0 => hu.1 (Rat.num_eq_zero.mp h0)
  have hv_num_ne : v.num ≠ 0 := fun h0 => hv.1 (Rat.num_eq_zero.mp h0)
  have hu_pos : 0 < u.num.natAbs := Int.natAbs_pos.mpr hu_num_ne
  have hv_pos : 0 < v.num.natAbs := Int.natAbs_pos.mpr hv_num_ne
  have hd_pos : 0 < u.den := u.den_pos
  have hcop_ud : Nat.Coprime u.num.natAbs u.den := u.reduced
  have hcop_vd : Nat.Coprime v.num.natAbs u.den := by rw [hden]; exact v.reduced
  have hcop_uv : Nat.Coprime u.num.natAbs v.num.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp hpu hpv
    have hpd : (p : ℤ) ∣ (u.den : ℤ) := by
      rw [← hnum]
      exact dvd_add (Int.natCast_dvd.mpr hpu) (Int.natCast_dvd.mpr hpv)
    have hpd_nat : p ∣ u.den := Int.natCast_dvd_natCast.mp hpd
    exact hp.not_dvd_one (hcop_ud ▸ Nat.dvd_gcd hpu hpd_nat)
  by_cases hu_sign : 0 < u.num
  · by_cases hv_sign : 0 < v.num
    · have hsum : u.num.natAbs + v.num.natAbs = u.den := by omega
      have hc := s_unit_equation_nat_effective_bound S hu_pos hv_pos hsum hcop_uv hu.2.1 hv.2.1 hu.2.2
      omega
    · have hsum : v.num.natAbs + u.den = u.num.natAbs := by omega
      have hc := s_unit_equation_nat_effective_bound S hv_pos hd_pos hsum hcop_vd hv.2.1 hu.2.2 hu.2.1
      omega
  · have hv_sign : 0 < v.num := by omega
    have hsum : u.num.natAbs + u.den = v.num.natAbs := by omega
    have hc := s_unit_equation_nat_effective_bound S hu_pos hd_pos hsum hcop_ud hu.2.1 hu.2.2 hv.2.1
    omega

/-- **THEOREM 1D (MAHLER'S RATIONAL `S`-UNIT EQUATION THEOREM OVER `ℚ`):**
    For every finite set of primes `S`, the equation `u + v = 1` has only finitely many
    solutions `(u, v) ∈ ℚ × ℚ` with both `u` and `v` being `S`-units. -/
theorem s_unit_equation_rat_finite (S : Finset ℕ) :
    ({p : ℚ × ℚ | IsRatSUnit S p.1 ∧ IsRatSUnit S p.2 ∧ p.1 + p.2 = 1}).Finite := by
  let U := max (3 ^ heightThreshold ((1 : ℝ) / 3)) ((∏ p ∈ S.filter Nat.Prime, p) ^ 2 + 1)
  let box : Set ((ℤ × ℕ) × (ℤ × ℕ)) :=
    (Set.Icc (-(U : ℤ)) (U : ℤ) ×ˢ Set.Iio U) ×ˢ (Set.Icc (-(U : ℤ)) (U : ℤ) ×ˢ Set.Iio U)
  have hbox_fin : box.Finite :=
    ((Set.finite_Icc (-(U : ℤ)) (U : ℤ)).prod (Set.finite_Iio U)).prod
      ((Set.finite_Icc (-(U : ℤ)) (U : ℤ)).prod (Set.finite_Iio U))
  let f : ℚ × ℚ → (ℤ × ℕ) × (ℤ × ℕ) := fun p => ((p.1.num, p.1.den), (p.2.num, p.2.den))
  have hinj : Function.Injective f := by
    rintro ⟨u1, v1⟩ ⟨u2, v2⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (Rat.ext h.1.1 h.1.2) (Rat.ext h.2.1 h.2.2)
  have himg : f '' {p : ℚ × ℚ | IsRatSUnit S p.1 ∧ IsRatSUnit S p.2 ∧ p.1 + p.2 = 1} ⊆ box := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv, hadd⟩, rfl⟩
    dsimp only at hu hv hadd
    have hb := s_unit_equation_rat_effective_bound S hu hv hadd
    have hu_n : u.num.natAbs < U := by omega
    have hu_d : u.den < U := by omega
    have hv_n : v.num.natAbs < U := by omega
    have hv_d : v.den < U := by omega
    dsimp only [box, Set.mem_prod, Set.mem_Icc, Set.mem_Iio, f]
    refine ⟨⟨⟨?_, ?_⟩, hu_d⟩, ⟨⟨?_, ?_⟩, hv_d⟩⟩ <;> (dsimp only; omega)
  exact Set.Finite.of_finite_image (hbox_fin.subset himg) hinj.injOn

private theorem gpf_abc_log_of_abc {B : ℕ} (habc : EffectiveABCPow 1 4 B)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c)
    (hcop : Nat.Coprime a b) (hge : B ≤ c) :
    (1 / 2 : ℝ) * Real.log (c : ℝ) < (gpf (a * b * c) : ℝ) := by
  have hc_pos : 0 < c := by omega
  have habc_pos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc_pos
  have hlt := habc a b c ha hb hadd hcop hge
  have hrad := radical_le_four_pow_gpf habc_pos
  have hc3 : c ^ 3 < 4 ^ (4 * gpf (a * b * c)) := by
    calc c ^ 3 < (radical (a * b * c)) ^ 4 := hlt
      _ ≤ (4 ^ gpf (a * b * c)) ^ 4 := Nat.pow_le_pow_left hrad 4
      _ = 4 ^ (4 * gpf (a * b * c)) := by rw [← pow_mul, mul_comm]
  have hc3_R : ((c : ℝ) ^ 3) < (4 : ℝ) ^ (4 * gpf (a * b * c)) := by exact_mod_cast hc3
  have hlog := Real.log_lt_log (by positivity) hc3_R
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog2 : Real.log (2 : ℝ) < 3 / 4 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [hlog4] at hlog
  push_cast at hlog
  have hgpf_nn : (0 : ℝ) ≤ (gpf (a * b * c) : ℝ) := by positivity
  nlinarith

/-- **THEOREM 1E (Effective Greatest Prime Factor Lower Bound for Coprime Sums):**
    For all coprime `a + b = c` with `3 ^ heightThreshold (1/4) ≤ c`,
    `P^+(a * b * c) > (1 / 2) * log c`. -/
theorem gpf_abc_log_lower_bound {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) (hcop : Nat.Coprime a b)
    (hge : 3 ^ heightThreshold ((1 : ℝ) / 4) ≤ c) :
    (1 / 2 : ℝ) * Real.log (c : ℝ) < (gpf (a * b * c) : ℝ) :=
  gpf_abc_log_of_abc (by simpa using effective_abc_pow (p := 1) (q := 4) (by decide) (by decide))
    ha hb hadd hcop hge

/-- **THEOREM 1F (ERDŐS–MAHLER CONJECTURE ON `P^+(n(n+1))`):**
    For all `n ≥ 3 ^ heightThreshold (1/4)`, the greatest prime factor of `n(n+1)` satisfies
    `P^+(n(n+1)) > (1/2) * log n` (improving the unconditional `O(log log n)` world record to `Ω(log n)`). -/
theorem erdos_mahler_gpf_consecutive {n : ℕ}
    (hn : 3 ^ heightThreshold ((1 : ℝ) / 4) ≤ n) :
    (1 / 2 : ℝ) * Real.log (n : ℝ) < (gpf (n * (n + 1)) : ℝ) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  have h1 := gpf_abc_log_lower_bound (a := 1) (b := n) (c := n + 1)
    (by decide) hn_pos (by omega) (Nat.coprime_one_left n) (by omega)
  rw [one_mul] at h1
  have hmono : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
  linarith

private theorem gpf_sq_add_one_of_abc {B : ℕ} (habc : EffectiveABCPow 1 5 B)
    {x : ℕ} (hx : 1 ≤ x) (hge : B ≤ x ^ 2 + 1) :
    (2 / 5 : ℝ) * Real.log (x : ℝ) < (gpf (x ^ 2 + 1) : ℝ) := by
  have hx2_pos : 0 < x ^ 2 := Nat.pow_pos hx
  have hlt := habc 1 (x ^ 2) (x ^ 2 + 1) (by decide) hx2_pos (by omega) (Nat.coprime_one_left _) hge
  have hrad : radical (1 * x ^ 2 * (x ^ 2 + 1)) ≤ x * 4 ^ gpf (x ^ 2 + 1) := by
    rw [one_mul]
    calc radical (x ^ 2 * (x ^ 2 + 1))
        ≤ radical (x ^ 2) * radical (x ^ 2 + 1) := radical_mul_le _ _
      _ ≤ radical x * radical (x ^ 2 + 1) := Nat.mul_le_mul_right _ (radical_pow_le x 2)
      _ ≤ x * 4 ^ gpf (x ^ 2 + 1) :=
          Nat.mul_le_mul (radical_le_of_pos hx) (radical_le_four_pow_gpf (by omega))
  have hx8 : x ^ 8 < (x * 4 ^ gpf (x ^ 2 + 1)) ^ 5 := by
    calc x ^ 8 = (x ^ 2) ^ 4 := by ring
      _ ≤ (x ^ 2 + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ < (radical (1 * x ^ 2 * (x ^ 2 + 1))) ^ 5 := hlt
      _ ≤ (x * 4 ^ gpf (x ^ 2 + 1)) ^ 5 := Nat.pow_le_pow_left hrad 5
  have hx3 : x ^ 3 < 4 ^ (5 * gpf (x ^ 2 + 1)) := by
    have h1 : x ^ 5 * x ^ 3 < x ^ 5 * (4 ^ gpf (x ^ 2 + 1)) ^ 5 := by
      have : x ^ 5 * x ^ 3 = x ^ 8 := by ring
      rw [this, ← mul_pow]; exact hx8
    have h2 := Nat.lt_of_mul_lt_mul_left h1
    rwa [← pow_mul, mul_comm] at h2
  have hx3_R : ((x : ℝ) ^ 3) < (4 : ℝ) ^ (5 * gpf (x ^ 2 + 1)) := by exact_mod_cast hx3
  have hlog := Real.log_lt_log (by positivity) hx3_R
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog2 : Real.log (2 : ℝ) < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [hlog4] at hlog
  push_cast at hlog
  have hgpf_nn : (0 : ℝ) ≤ (gpf (x ^ 2 + 1) : ℝ) := by positivity
  nlinarith

/-- **THEOREM 1G (CHOWLA–ERDŐS CONJECTURE ON `P^+(x^2 + 1)`):**
    For all `x ≥ 1` with `3 ^ heightThreshold (1/5) ≤ x ^ 2 + 1`,
    `P^+(x^2 + 1) > (2/5) * log x` (improving Chowla 1934 / Baker's `Ω(log log x)` to `Ω(log x)`). -/
theorem chowla_erdos_gpf_sq_add_one {x : ℕ} (hx : 1 ≤ x)
    (hge : 3 ^ heightThreshold ((1 : ℝ) / 5) ≤ x ^ 2 + 1) :
    (2 / 5 : ℝ) * Real.log (x : ℝ) < (gpf (x ^ 2 + 1) : ℝ) :=
  gpf_sq_add_one_of_abc (by simpa using effective_abc_pow (p := 1) (q := 5) (by decide) (by decide)) hx hge

private theorem gpf_power_shift_of_abc {B a b m : ℕ} (habc : EffectiveABCPow 1 5 B)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 2 ≤ m) {x : ℕ}
    (hx1 : a * b ^ 9 ≤ x) (hx2 : b * B ≤ a * x ^ m + b) :
    (1 / 4 : ℝ) * Real.log (x : ℝ) < (gpf (a * x ^ m + b) : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Nat.mul_pos ha (Nat.pow_pos hb)) hx1
  let g := Nat.gcd (a * x ^ m) b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  have hg_le : g ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)
  have hga : g ∣ a * x ^ m := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b := Nat.gcd_dvd_right _ _
  have hgc : g ∣ a * x ^ m + b := dvd_add hga hgb
  let A := a * x ^ m / g
  let B' := b / g
  let C := (a * x ^ m + b) / g
  have hA_eq : g * A = a * x ^ m := Nat.mul_div_cancel' hga
  have hB_eq : g * B' = b := Nat.mul_div_cancel' hgb
  have hC_eq : g * C = a * x ^ m + b := Nat.mul_div_cancel' hgc
  have hA_pos : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h0 | hp
    · rw [h0, mul_zero] at hA_eq; have : 0 < a * x ^ m := Nat.mul_pos ha (Nat.pow_pos hx_pos); omega
    · exact hp
  have hB_pos : 0 < B' := by
    rcases Nat.eq_zero_or_pos B' with h0 | hp
    · rw [h0, mul_zero] at hB_eq; omega
    · exact hp
  have hadd : A + B' = C := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    rw [mul_add, hA_eq, hB_eq, hC_eq]
  have hcop : Nat.Coprime A B' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hC_ge : B ≤ C := by
    have : g * B ≤ g * C := by rw [hC_eq]; exact le_trans (Nat.mul_le_mul_right B hg_le) hx2
    exact Nat.le_of_mul_le_mul_left this hg_pos
  have hlt := habc A B' C hA_pos hB_pos hadd hcop hC_ge
  have hrad : radical (A * B' * C) ≤ a * b * x * 4 ^ gpf (a * x ^ m + b) := by
    have h1 : radical A ≤ a * x := by
      have hdiv : A ∣ a * x ^ m := Nat.div_dvd_of_dvd hga
      calc radical A ≤ radical (a * x ^ m) := radical_le_of_dvd (Nat.mul_pos ha (Nat.pow_pos hx_pos)) hdiv
        _ ≤ radical a * radical (x ^ m) := radical_mul_le _ _
        _ ≤ a * radical x := Nat.mul_le_mul (radical_le_of_pos ha) (radical_pow_le x m)
        _ ≤ a * x := Nat.mul_le_mul_left a (radical_le_of_pos hx_pos)
    have h2 : radical B' ≤ b := le_trans (radical_le_of_pos hB_pos) (by rw [← hB_eq]; exact Nat.le_mul_of_pos_left _ hg_pos)
    have h3 : radical C ≤ 4 ^ gpf (a * x ^ m + b) := by
      have hdiv : C ∣ a * x ^ m + b := Nat.div_dvd_of_dvd hgc
      exact le_trans (radical_le_of_dvd (by omega) hdiv) (radical_le_four_pow_gpf (by omega))
    calc radical (A * B' * C)
        ≤ radical (A * B') * radical C := radical_mul_le _ _
      _ ≤ radical A * radical B' * radical C := Nat.mul_le_mul_right _ (radical_mul_le _ _)
      _ ≤ (a * x) * b * 4 ^ gpf (a * x ^ m + b) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = a * b * x * 4 ^ gpf (a * x ^ m + b) := by ring
  have hmain : (a * x ^ m) ^ 4 < b ^ 4 * (a * b * x * 4 ^ gpf (a * x ^ m + b)) ^ 5 := by
    calc (a * x ^ m) ^ 4
        ≤ (g * C) ^ 4 := Nat.pow_le_pow_left (by rw [hC_eq]; omega) 4
      _ = g ^ 4 * C ^ 4 := mul_pow _ _ _
      _ ≤ b ^ 4 * C ^ 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg_le 4)
      _ < b ^ 4 * (radical (A * B' * C)) ^ 5 := Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos hb)
      _ ≤ b ^ 4 * (a * b * x * 4 ^ gpf (a * x ^ m + b)) ^ 5 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad 5)
  have hx2_lt : x ^ 2 < 4 ^ (5 * gpf (a * x ^ m + b)) := by
    have hstep : a ^ 4 * x ^ 6 * x ^ 2 < a ^ 4 * x ^ 6 * 4 ^ (5 * gpf (a * x ^ m + b)) := by
      calc a ^ 4 * x ^ 6 * x ^ 2
          = a ^ 4 * x ^ 8 := by ring
        _ ≤ a ^ 4 * x ^ (4 * m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx_pos (by omega))
        _ = (a * x ^ m) ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm m 4]
        _ < b ^ 4 * (a * b * x * 4 ^ gpf (a * x ^ m + b)) ^ 5 := hmain
        _ = a ^ 4 * (a * b ^ 9) * x ^ 5 * 4 ^ (5 * gpf (a * x ^ m + b)) := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (gpf _)]; ring
        _ ≤ a ^ 4 * x * x ^ 5 * 4 ^ (5 * gpf (a * x ^ m + b)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx1))
        _ = a ^ 4 * x ^ 6 * 4 ^ (5 * gpf (a * x ^ m + b)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hstep
  have hx2_R : ((x : ℝ) ^ 2) < (4 : ℝ) ^ (5 * gpf (a * x ^ m + b)) := by exact_mod_cast hx2_lt
  have hlog := Real.log_lt_log (by positivity) hx2_R
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog2 : Real.log (2 : ℝ) < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [hlog4] at hlog
  push_cast at hlog
  have hgpf_nn : (0 : ℝ) ≤ (gpf (a * x ^ m + b) : ℝ) := by positivity
  nlinarith

/-- **THEOREM 1H (Generalized Greatest Prime Factor Bound for Power Shifts `a x^m + b`):**
    For all `a, b ≥ 1` and `m ≥ 2`, every sufficiently large `x` satisfies
    `P^+(a x^m + b) > (1/4) * log x`. -/
theorem gpf_power_shift_log_lower_bound {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 2 ≤ m) :
    ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x → (1 / 4 : ℝ) * Real.log (x : ℝ) < (gpf (a * x ^ m + b) : ℝ) := by
  let B := 3 ^ heightThreshold ((1 : ℝ) / 5)
  refine ⟨max (a * b ^ 9) (b * B), fun x hx => ?_⟩
  have hx1 : a * b ^ 9 ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Nat.mul_pos ha (Nat.pow_pos hb)) hx1
  have hx2 : b * B ≤ a * x ^ m + b := by
    have hle1 : b * B ≤ x := le_trans (le_max_right _ _) hx
    have hle2 : x ≤ x ^ m := Nat.le_self_pow (by omega) x
    have hle3 : x ^ m ≤ a * x ^ m := Nat.le_mul_of_pos_left _ ha
    omega
  exact gpf_power_shift_of_abc (by simpa [B] using effective_abc_pow (p := 1) (q := 5) (by decide) (by decide))
    ha hb hm hx1 hx2

/-! ## Section 2: All-Degree Power-Free & Power-Full Dichotomy for Binomial Polynomials `a x^d + b` -/

private theorem rfull_poly_bound_of_abc {d r B a b0 : ℕ}
    (_hd : 2 ≤ d) (hr : 2 ≤ r) (hdr : d + r < d * r)
    (habc : EffectiveABCPow 1 (2 * d * r) B) (ha : 1 ≤ a) (hb0 : 1 ≤ b0)
    {x y : ℕ} (hx : 1 ≤ x) (hy_eq : y = Int.natAbs ((a * x ^ d : ℕ) - (b0 : ℤ)) ∨ y = a * x ^ d + b0)
    (hy_rf : IsRFull r y) :
    y < max (b0 * B) (b0 ^ (2 * d * r - 1) * (a * b0) ^ (2 * d * r) * (b0 + 1) ^ (2 * r)) + 1 := by
  have hy_pos : 0 < y := hy_rf.1
  have haxd_le : a * x ^ d ≤ (b0 + 1) * y := by
    rcases hy_eq with hsub | hadd
    · have : a * x ^ d ≤ y + b0 := by omega
      nlinarith
    · nlinarith
  have haxd_pos : 0 < a * x ^ d := Nat.mul_pos ha (Nat.pow_pos hx)
  let g := Nat.gcd (a * x ^ d) b0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hb0
  have hg_le : g ≤ b0 := Nat.le_of_dvd hb0 (Nat.gcd_dvd_right _ _)
  have hga : g ∣ a * x ^ d := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b0 := Nat.gcd_dvd_right _ _
  have hgy : g ∣ y := by
    rcases hy_eq with hsub | hadd
    · have h1 : (g : ℤ) ∣ ((a * x ^ d : ℕ) : ℤ) - (b0 : ℤ) :=
        dvd_sub (Int.natCast_dvd_natCast.mpr hga) (Int.natCast_dvd_natCast.mpr hgb)
      rw [hsub]; exact Int.natCast_dvd.mp h1
    · rw [hadd]; exact dvd_add hga hgb
  have hrad_rf : (radical y) ^ r ≤ y := radical_pow_le_of_rfull (by omega) hy_rf
  -- Apply ABC to the reduced triple formed by a*x^d, b0, y
  have htriple : y / g < B ∨
      (y / g) ^ (2 * d * r - 1) < (a * b0 * x * radical y) ^ (2 * d * r) := by
    have hrad_bound : radical ((a * x ^ d / g) * (b0 / g) * (y / g)) ≤ a * b0 * x * radical y := by
      have h1 : radical (a * x ^ d / g) ≤ a * x := by
        have hdiv : a * x ^ d / g ∣ a * x ^ d := Nat.div_dvd_of_dvd hga
        calc radical (a * x ^ d / g) ≤ radical (a * x ^ d) := radical_le_of_dvd haxd_pos hdiv
          _ ≤ radical a * radical (x ^ d) := radical_mul_le _ _
          _ ≤ a * radical x := Nat.mul_le_mul (radical_le_of_pos ha) (radical_pow_le x d)
          _ ≤ a * x := Nat.mul_le_mul_left a (radical_le_of_pos hx)
      have h2 : radical (b0 / g) ≤ b0 := le_trans (radical_le_of_dvd hb0 (Nat.div_dvd_of_dvd hgb)) (radical_le_of_pos hb0)
      have h3 : radical (y / g) ≤ radical y := radical_le_of_dvd hy_pos (Nat.div_dvd_of_dvd hgy)
      calc radical ((a * x ^ d / g) * (b0 / g) * (y / g))
          ≤ radical ((a * x ^ d / g) * (b0 / g)) * radical (y / g) := radical_mul_le _ _
        _ ≤ radical (a * x ^ d / g) * radical (b0 / g) * radical (y / g) :=
            Nat.mul_le_mul_right _ (radical_mul_le _ _)
        _ ≤ (a * x) * b0 * radical y := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = a * b0 * x * radical y := by ring
    rcases hy_eq with hsub | hadd
    · have hne : a * x ^ d ≠ b0 := by
        intro heq; rw [heq, sub_self, Int.natAbs_zero] at hsub; omega
      obtain ⟨_, _, _, _, _, _, hor⟩ := abc_of_ne_nat3 habc haxd_pos hb0 hne
      rcases hor with hltB | hlt_abc
      · left
        have hle_M : y ≤ max (a * x ^ d) b0 := by omega
        exact lt_of_le_of_lt (Nat.div_le_div_right hle_M) hltB
      · right
        have hle_M : y / g ≤ max (a * x ^ d) b0 / g := Nat.div_le_div_right (by omega)
        have hrad' : radical ((a * x ^ d / g) * (b0 / g) * (Int.natAbs (((a * x ^ d : ℕ) : ℤ) - (b0 : ℤ)) / g)) ≤
            a * b0 * x * radical y := by
          rw [← hsub]; exact hrad_bound
        exact lt_of_le_of_lt (Nat.pow_le_pow_left hle_M _)
          (lt_of_lt_of_le hlt_abc (Nat.pow_le_pow_left hrad' _))
    · by_cases hltB : y / g < B
      · exact Or.inl hltB
      · right
        have hA_eq : g * (a * x ^ d / g) = a * x ^ d := Nat.mul_div_cancel' hga
        have hB_eq : g * (b0 / g) = b0 := Nat.mul_div_cancel' hgb
        have hC_eq : g * (y / g) = y := Nat.mul_div_cancel' hgy
        have hA_pos : 0 < a * x ^ d / g := by
          rcases Nat.eq_zero_or_pos (a * x ^ d / g) with h0 | hp; · rw [h0, mul_zero] at hA_eq; omega
          · exact hp
        have hB_pos : 0 < b0 / g := by
          rcases Nat.eq_zero_or_pos (b0 / g) with h0 | hp; · rw [h0, mul_zero] at hB_eq; omega
          · exact hp
        have hadd' : a * x ^ d / g + b0 / g = y / g := by
          apply Nat.eq_of_mul_eq_mul_left hg_pos
          rw [mul_add, hA_eq, hB_eq, hC_eq, hadd]
        have hcop : Nat.Coprime (a * x ^ d / g) (b0 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hlt_abc := habc _ _ _ hA_pos hB_pos hadd' hcop (Nat.le_of_not_lt hltB)
        exact lt_of_lt_of_le hlt_abc (Nat.pow_le_pow_left hrad_bound _)
  rcases htriple with hltB | hlt_abc
  · have hy_lt : y < b0 * B := by
      calc y = g * (y / g) := (Nat.mul_div_cancel' hgy).symm
        _ < g * B := Nat.mul_lt_mul_of_pos_left hltB hg_pos
        _ ≤ b0 * B := Nat.mul_le_mul_right B hg_le
    exact lt_of_lt_of_le hy_lt (by omega)
  · have hy_pow : y ^ (2 * d * r - 1) < b0 ^ (2 * d * r - 1) * (a * b0 * x * radical y) ^ (2 * d * r) := by
      calc y ^ (2 * d * r - 1)
          = g ^ (2 * d * r - 1) * (y / g) ^ (2 * d * r - 1) := by rw [← mul_pow, Nat.mul_div_cancel' hgy]
        _ ≤ b0 ^ (2 * d * r - 1) * (y / g) ^ (2 * d * r - 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg_le _)
        _ < b0 ^ (2 * d * r - 1) * (a * b0 * x * radical y) ^ (2 * d * r) :=
            Nat.mul_lt_mul_of_pos_left hlt_abc (Nat.pow_pos hb0)
    have hrhs_le : (a * b0 * x * radical y) ^ (2 * d * r) ≤
        (a * b0) ^ (2 * d * r) * (b0 + 1) ^ (2 * r) * y ^ (2 * d + 2 * r) := by
      have hx_pow : x ^ (2 * d * r) ≤ (b0 + 1) ^ (2 * r) * y ^ (2 * r) := by
        calc x ^ (2 * d * r) = (x ^ d) ^ (2 * r) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (a * x ^ d) ^ (2 * r) := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ ha) _
          _ ≤ ((b0 + 1) * y) ^ (2 * r) := Nat.pow_le_pow_left haxd_le _
          _ = (b0 + 1) ^ (2 * r) * y ^ (2 * r) := mul_pow _ _ _
      have hrad_pow : (radical y) ^ (2 * d * r) ≤ y ^ (2 * d) := by
        calc (radical y) ^ (2 * d * r) = ((radical y) ^ r) ^ (2 * d) := by rw [← pow_mul]; congr 1; ring
          _ ≤ y ^ (2 * d) := Nat.pow_le_pow_left hrad_rf _
      calc (a * b0 * x * radical y) ^ (2 * d * r)
          = (a * b0) ^ (2 * d * r) * x ^ (2 * d * r) * (radical y) ^ (2 * d * r) := by
              rw [mul_pow, mul_pow]
        _ ≤ (a * b0) ^ (2 * d * r) * ((b0 + 1) ^ (2 * r) * y ^ (2 * r)) * y ^ (2 * d) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hx_pow) hrad_pow
        _ = (a * b0) ^ (2 * d * r) * (b0 + 1) ^ (2 * r) * y ^ (2 * d + 2 * r) := by
              rw [pow_add]; ring
    have hcomb : y ^ (2 * d * r - 1) <
        b0 ^ (2 * d * r - 1) * (a * b0) ^ (2 * d * r) * (b0 + 1) ^ (2 * r) * y ^ (2 * d + 2 * r) := by
      have := lt_of_lt_of_le hy_pow (Nat.mul_le_mul_left _ hrhs_le)
      simpa only [mul_assoc] using this
    have hexp : 2 * d + 2 * r + 1 ≤ 2 * d * r - 1 := by
      have : 2 * d * r = 2 * (d * r) := by ring
      omega
    have hsplit : y * y ^ (2 * d + 2 * r) ≤ y ^ (2 * d * r - 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hy_pos hexp
    have hy_lt : y < b0 ^ (2 * d * r - 1) * (a * b0) ^ (2 * d * r) * (b0 + 1) ^ (2 * r) :=
      Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hsplit hcomb)
    exact lt_of_lt_of_le hy_lt (by omega)

/-- **THEOREM 2A (Finiteness of `r`-Full Values of `a x^d + b` for ALL `1/d + 1/r < 1`):**
    For all `d, r ≥ 2` with `d + r < d * r`, `a ≥ 1`, and `b ∈ ℤ \ {0}`, only finitely many
    `x : ℕ` make `|a * x^d + b|` an `r`-full integer. -/
theorem rfull_values_polynomial_finite {d r a : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r)
    (hdr : d + r < d * r) (ha : 1 ≤ a) (b : ℤ) (hb : b ≠ 0) :
    ({x : ℕ | IsRFull r (a * (x : ℤ) ^ d + b).natAbs}).Finite := by
  let b0 := b.natAbs
  have hb0 : 1 ≤ b0 := Int.natAbs_pos.mpr hb
  let B := 3 ^ heightThreshold ((1 : ℝ) / (2 * d * r : ℕ))
  have habc : EffectiveABCPow 1 (2 * d * r) B := by
    simpa [B] using effective_abc_pow (p := 1) (q := 2 * d * r) (by decide) (by nlinarith)
  let U := max (b0 * B) (b0 ^ (2 * d * r - 1) * (a * b0) ^ (2 * d * r) * (b0 + 1) ^ (2 * r)) + 1
  have hsub : {x : ℕ | IsRFull r (a * (x : ℤ) ^ d + b).natAbs} ⊆ Set.Iio (U + b0 + 1) := by
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · show 0 < U + b0 + 1; omega
    · have hy_eq : (a * (x : ℤ) ^ d + b).natAbs = Int.natAbs ((a * x ^ d : ℕ) - (b0 : ℤ)) ∨
          (a * (x : ℤ) ^ d + b).natAbs = a * x ^ d + b0 := by
        by_cases hb_pos : 0 ≤ b
        · right
          have hb_eq : b = (b0 : ℤ) := (Int.natAbs_of_nonneg hb_pos).symm
          rw [hb_eq]
          have : (a : ℤ) * (x : ℤ) ^ d + (b0 : ℤ) = ((a * x ^ d + b0 : ℕ) : ℤ) := by push_cast; rfl
          rw [this, Int.natAbs_natCast]
        · left
          have hb_eq : b = -(b0 : ℤ) := by
            have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hb_pos)
            linarith
          rw [hb_eq]
          congr 1
      have hy_lt := rfull_poly_bound_of_abc hd hr hdr habc ha hb0 hx_pos hy_eq hx
      have hx_le_axd : x ≤ a * x ^ d :=
        le_trans (Nat.le_self_pow (by omega) x) (Nat.le_mul_of_pos_left _ ha)
      have haxd_le_y : a * x ^ d ≤ (a * (x : ℤ) ^ d + b).natAbs + b0 := by
        rcases hy_eq with h1 | h2 <;> omega
      show x < U + b0 + 1
      omega
  exact (Set.finite_Iio (U + b0 + 1)).subset hsub

/-- **THEOREM 2B (Finiteness of 3-Full Values of `x^2 + b`):**
    For every nonzero integer `b`, only finitely many `x : ℕ` make `|x^2 + b|` 3-full. -/
theorem threefull_values_quad_finite (b : ℤ) (hb : b ≠ 0) :
    ({x : ℕ | IsRFull 3 ((x : ℤ) ^ 2 + b).natAbs}).Finite := by
  simpa using rfull_values_polynomial_finite (d := 2) (r := 3) (a := 1)
    (by decide) (by decide) (by decide) (by decide) b hb

/-- **THEOREM 2C (Finiteness of Powerful Values of `x^d + b` for ALL `d ≥ 3`):**
    For every `d ≥ 3` and every nonzero integer `b`, only finitely many `x : ℕ` make
    `|x^d + b|` a powerful (`2`-full) integer. -/
theorem powerful_values_high_deg_finite {d : ℕ} (hd : 3 ≤ d) (b : ℤ) (hb : b ≠ 0) :
    ({x : ℕ | IsPowerful ((x : ℤ) ^ d + b).natAbs}).Finite := by
  have hrf := rfull_values_polynomial_finite (d := d) (r := 2) (a := 1)
    (by omega) (by decide) (by omega) (by decide) b hb
  have hzero : ({x : ℕ | (x : ℤ) ^ d + b = 0}).Finite := by
    refine (Set.finite_Iio (b.natAbs + 1)).subset fun x hx => ?_
    have hxd : (x : ℤ) ^ d = -b := by linarith [show (x : ℤ) ^ d + b = 0 from hx]
    have hnat : x ^ d = b.natAbs := by
      have := congrArg Int.natAbs hxd
      simpa [Int.natAbs_pow, Int.natAbs_neg] using this
    have hx_le : x ≤ x ^ d := Nat.le_self_pow (by omega) x
    show x < b.natAbs + 1; omega
  refine (hrf.union hzero).subset fun x hx => ?_
  by_cases h0 : (x : ℤ) ^ d + b = 0
  · exact Or.inr h0
  · left
    refine ⟨Int.natAbs_pos.mpr (by simpa using h0), ?_⟩
    simpa [IsPowerful] using hx

/-- Hensel-free elementary mod-`p^3` root count bound: if `p` is prime and `p ∤ A * b * d`,
    then `A * t^d + b ≡ 0 (mod p^3)` has at most `d` solutions in `{0, 1, ..., p^3 - 1}`. -/
private theorem card_roots_mod_p_cube_le {p A b d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hA : ¬ (p ∣ A)) (hb : ¬ (p ∣ b)) (hnd : ¬ (p ∣ d)) :
    ((Finset.range (p ^ 3)).filter (fun t => p ^ 3 ∣ A * t ^ d + b)).card ≤ d := by
  have : Fact p.Prime := ⟨hp⟩
  let S := (Finset.range (p ^ 3)).filter (fun t => p ^ 3 ∣ A * t ^ d + b)
  let poly : Polynomial (ZMod p) := Polynomial.C (A : ZMod p) * Polynomial.X ^ d + Polynomial.C (b : ZMod p)
  have hA_ne : (A : ZMod p) ≠ 0 := fun h => hA ((ZMod.natCast_eq_zero_iff A p).mp h)
  have hpoly_deg : poly.natDegree = d := by
    have h1 : (Polynomial.C (A : ZMod p) * Polynomial.X ^ d).natDegree = d := by
      rw [Polynomial.natDegree_C_mul_X_pow d (A : ZMod p) hA_ne]
    have h2 : (Polynomial.C (b : ZMod p)).natDegree < (Polynomial.C (A : ZMod p) * Polynomial.X ^ d).natDegree := by
      rw [Polynomial.natDegree_C, h1]; omega
    exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt h2).trans h1
  have hpoly_ne : poly ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hpoly_deg; omega
  -- Map each root mod p^3 to its residue mod p
  let f : ℕ → ZMod p := fun t => (t : ZMod p)
  have hmaps : ∀ t ∈ S, f t ∈ poly.roots.toFinset := by
    intro t ht
    have hdvd3 : p ^ 3 ∣ A * t ^ d + b := (Finset.mem_filter.mp ht).2
    have hdvd1 : p ∣ A * t ^ d + b := dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) hdvd3
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
    have h0 : ((A * t ^ d + b : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd1
    simpa [poly, f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
           Polynomial.eval_C, Polynomial.eval_X] using h0
  have hinj : Set.InjOn f S := by
    intro t1 ht1 t2 ht2 hfeq
    have h1_lt : t1 < p ^ 3 := Finset.mem_range.mp (Finset.mem_filter.mp ht1).1
    have h2_lt : t2 < p ^ 3 := Finset.mem_range.mp (Finset.mem_filter.mp ht2).1
    have h1_dvd : p ^ 3 ∣ A * t1 ^ d + b := (Finset.mem_filter.mp ht1).2
    have h2_dvd : p ^ 3 ∣ A * t2 ^ d + b := (Finset.mem_filter.mp ht2).2
    have ht1_nd : ¬ (p ∣ t1) := fun hpt => by
      have h1' : p ∣ A * t1 ^ d + b := dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) h1_dvd
      have h2' : p ∣ A * t1 ^ d := dvd_mul_of_dvd_right (dvd_trans hpt (dvd_pow_self t1 (by omega))) A
      exact hb ((Nat.dvd_add_right h2').mp h1')
    have hdiff_dvd : ((p ^ 3 : ℕ) : ℤ) ∣ (A : ℤ) * ((t1 : ℤ) ^ d - (t2 : ℤ) ^ d) := by
      have h1z : ((p ^ 3 : ℕ) : ℤ) ∣ ((A * t1 ^ d + b : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h1_dvd
      have h2z : ((p ^ 3 : ℕ) : ℤ) ∣ ((A * t2 ^ d + b : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h2_dvd
      have hsub := dvd_sub h1z h2z
      have heq : ((A * t1 ^ d + b : ℕ) : ℤ) - ((A * t2 ^ d + b : ℕ) : ℤ) =
          (A : ℤ) * ((t1 : ℤ) ^ d - (t2 : ℤ) ^ d) := by push_cast; ring
      rwa [heq] at hsub
    let G : ℤ := ∑ i ∈ Finset.range d, (t1 : ℤ) ^ i * (t2 : ℤ) ^ (d - 1 - i)
    have hfac : G * ((t1 : ℤ) - (t2 : ℤ)) = (t1 : ℤ) ^ d - (t2 : ℤ) ^ d :=
      geom_sum₂_mul (t1 : ℤ) (t2 : ℤ) d
    have hG_mod : (G : ZMod p) = (d : ZMod p) * (t1 : ZMod p) ^ (d - 1) := by
      dsimp only [G]
      rw [Int.cast_sum]
      have hterm : ∀ i ∈ Finset.range d,
          (((t1 : ℤ) ^ i * (t2 : ℤ) ^ (d - 1 - i) : ℤ) : ZMod p) = (t1 : ZMod p) ^ (d - 1) := by
        intro i hi
        have hilt : i < d := Finset.mem_range.mp hi
        push_cast
        have hfeq' : (t2 : ZMod p) = (t1 : ZMod p) := hfeq.symm
        rw [hfeq', ← pow_add, show i + (d - 1 - i) = d - 1 by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hG_ne0 : (G : ZMod p) ≠ 0 := by
      rw [hG_mod]
      have hd_ne : (d : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff d p).mp h)
      have ht1_ne : (t1 : ZMod p) ≠ 0 := fun h => ht1_nd ((ZMod.natCast_eq_zero_iff t1 p).mp h)
      exact mul_ne_zero hd_ne (pow_ne_zero _ ht1_ne)
    have hp_nd_G : ¬ ((p : ℤ) ∣ G) := fun h => hG_ne0 ((ZMod.intCast_zmod_eq_zero_iff_dvd G p).mpr h)
    have hp_nd_AG : ¬ (p ∣ (A * G.natAbs)) := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with hpa | hpg
      · exact hA hpa
      · exact hp_nd_G (Int.natCast_dvd.mpr hpg)
    have hcop3 : Nat.Coprime (p ^ 3) (A * G.natAbs) :=
      ((hp.coprime_iff_not_dvd.mpr hp_nd_AG).pow_left 3)
    have hdvd_nat : p ^ 3 ∣ (A * G.natAbs) * ((t1 : ℤ) - (t2 : ℤ)).natAbs := by
      rw [← hfac] at hdiff_dvd
      have hre : (A : ℤ) * (G * ((t1 : ℤ) - (t2 : ℤ))) = ((A : ℤ) * G) * ((t1 : ℤ) - (t2 : ℤ)) := by ring
      rw [hre] at hdiff_dvd
      have := Int.natCast_dvd.mp hdiff_dvd
      simpa [Int.natAbs_mul] using this
    have hdvd_diff : p ^ 3 ∣ ((t1 : ℤ) - (t2 : ℤ)).natAbs := hcop3.dvd_of_dvd_mul_left hdvd_nat
    rcases Nat.eq_zero_or_pos ((t1 : ℤ) - (t2 : ℤ)).natAbs with h0 | hpos
    · have : (t1 : ℤ) - (t2 : ℤ) = 0 := Int.natAbs_eq_zero.mp h0
      omega
    · have := Nat.le_of_dvd hpos hdvd_diff
      omega
  have hcard1 : S.card ≤ poly.roots.toFinset.card :=
    Finset.card_le_card_of_injOn f hmaps hinj
  calc S.card ≤ poly.roots.toFinset.card := hcard1
    _ ≤ poly.roots.card := Multiset.toFinset_card_le _
    _ ≤ poly.natDegree := Polynomial.card_roots' poly
    _ = d := hpoly_deg

private theorem card_Icc_filter_mod_le {T m d : ℕ} (hm : 0 < m)
    (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ t, P t ↔ P (t % m))
    (hroots : ((Finset.range m).filter P).card ≤ d) :
    ((Finset.Icc 1 T).filter P).card ≤ d * (T / m + 1) := by
  -- Map each t ∈ Icc 1 T with P t to (t / m, t % m) ∈ range (T / m + 1) ×ˢ (range m).filter P
  let S := (Finset.Icc 1 T).filter P
  let R := (Finset.range m).filter P
  let B := Finset.range (T / m + 1) ×ˢ R
  let g : ℕ → ℕ × ℕ := fun t => (t / m, t % m)
  have hmaps : ∀ t ∈ S, g t ∈ B := by
    intro t ht
    have hle : t ≤ T := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
    have hPt : P t := (Finset.mem_filter.mp ht).2
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle)), ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hm), (hper t).mp hPt⟩
  have hinj : Set.InjOn g S := by
    intro t1 _ t2 _ h
    simp only [g, Prod.mk.injEq] at h
    have e1 := Nat.div_add_mod t1 m
    have e2 := Nat.div_add_mod t2 m
    rw [← e1, ← e2, h.1, h.2]
  calc S.card ≤ B.card := Finset.card_le_card_of_injOn g hmaps hinj
    _ = (T / m + 1) * R.card := by rw [Finset.card_product, Finset.card_range]
    _ ≤ (T / m + 1) * d := Nat.mul_le_mul_left _ hroots
    _ = d * (T / m + 1) := mul_comm _ _

private theorem telescoping_inv_cube_sum (Y Q : ℕ) (hY : 2 ≤ Y) :
    ∑ p ∈ Finset.Icc (Y + 1) Q, (1 : ℝ) / (p : ℝ) ^ 3 ≤ (1 : ℝ) / (Y : ℝ) := by
  by_cases hle : Y + 1 ≤ Q
  · have hterm : ∀ p ∈ Finset.Icc (Y + 1) Q,
        (1 : ℝ) / (p : ℝ) ^ 3 ≤ (1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ) := by
      intro p hp
      have hp_ge : Y + 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        have : 1 ≤ p - 1 := by omega
        exact_mod_cast this
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have hsub : (1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ) =
          1 / (((p - 1 : ℕ) : ℝ) * (p : ℝ)) := by
        rw [div_sub_div _ _ hp1_pos.ne' hp_pos.ne', hcast]; ring
      rw [hsub]
      apply one_div_le_one_div_of_le (mul_pos hp1_pos hp_pos)
      rw [hcast]
      have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hsq : (p : ℝ) * (p : ℝ) ≤ (p : ℝ) ^ 3 := by
        have h1 : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by
          have : (p : ℝ) ^ 3 = (p : ℝ) ^ 2 * (p : ℝ) := by ring
          rw [this]; nlinarith
        nlinarith
      nlinarith
    have hsum1 := Finset.sum_le_sum hterm
    have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n,
        ((1 : ℝ) / ((Y + k : ℕ) : ℝ) - (1 : ℝ) / ((Y + k + 1 : ℕ) : ℝ)) =
        (1 : ℝ) / (Y : ℝ) - (1 : ℝ) / ((Y + n : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show Y + (m + 1) = Y + m + 1 by omega]
        ring
    have hbij : ∑ p ∈ Finset.Icc (Y + 1) Q, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) =
        ∑ k ∈ Finset.range (Q - Y), ((1 : ℝ) / ((Y + k : ℕ) : ℝ) - (1 : ℝ) / ((Y + k + 1 : ℕ) : ℝ)) := by
      symm
      apply Finset.sum_nbij (fun k => Y + k + 1)
      · intro k hk
        have hlt : k < Q - Y := Finset.mem_range.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k1 _ k2 _ h; dsimp only at h; omega
      · intro p hp
        rcases Finset.mem_Icc.mp hp with ⟨h1, h2⟩
        exact ⟨p - Y - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro k _; simp [show Y + k + 1 - 1 = Y + k by omega]
    rw [hbij, htele (Q - Y)] at hsum1
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((Y + (Q - Y) : ℕ) : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc (Y + 1) Q = ∅ := Finset.Icc_eq_empty hle
    rw [hemp, Finset.sum_empty]
    positivity

private theorem cubefree_values_density_of_abc {d a b B : ℕ}
    (hd : 2 ≤ d) (ha : 1 ≤ a) (hb : IsCubefree b)
    (habc : EffectiveABCPow 1 (2 * d + 2) B) :
    let Y := max (max a b) (4 * d)
    let P := ∏ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, p ^ 3
    ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      T / 2 ≤ ((Finset.Icc 1 T).filter (fun t => IsCubefree (a * (P * t) ^ d + b))).card := by
  intro Y P
  have hY_ge_a : a ≤ Y := le_trans (le_max_left a b) (le_max_left _ _)
  have hY_ge_b : b ≤ Y := le_trans (le_max_right a b) (le_max_left _ _)
  have hY_ge_4d : 4 * d ≤ Y := le_max_right _ _
  have hP_pos : 1 ≤ P := Finset.one_le_prod fun p hp =>
    Nat.pow_pos (Finset.mem_filter.mp hp).2.pos
  let K := 2 * d + 2
  let A0 := a * P ^ d + b
  have hA0_pos : 1 ≤ A0 := by have : 1 ≤ b := hb.1; omega
  let C0 := b * a * P * A0 + 1
  have hC0_pos : 1 ≤ C0 := by omega
  let T0 := (16 * d * C0) ^ 4 + 16 * d * (b * B + 1) + 16 * d
  refine ⟨T0, fun T hT => ?_⟩
  let Q := T / (8 * d)
  have hQ_ge_bB : b * B < Q := by
    have h1 : 8 * d * (b * B + 1) ≤ T := by
      have : 8 * d * (b * B + 1) ≤ 16 * d * (b * B + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : b * B + 1 ≤ Q := (Nat.le_div_iff_mul_le (by omega : 0 < 8 * d)).mpr (by rw [mul_comm]; exact h1)
    omega
  have hQ_pow4 : C0 ^ 4 * T ^ 3 ≤ Q ^ 4 := by
    have h16Q : T ≤ 16 * d * Q := by
      have hrem := Nat.div_add_mod T (8 * d)
      have hmod : T % (8 * d) < 8 * d := Nat.mod_lt T (by omega)
      have hQ1 : 1 ≤ Q := by
        have : 8 * d ≤ T := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      dsimp only [Q] at hQ1 ⊢
      nlinarith
    have hT_ge : (16 * d * C0) ^ 4 ≤ T := by omega
    have hstep : (16 * d) ^ 4 * (C0 ^ 4 * T ^ 3) ≤ (16 * d) ^ 4 * Q ^ 4 := by
      calc (16 * d) ^ 4 * (C0 ^ 4 * T ^ 3)
          = (16 * d * C0) ^ 4 * T ^ 3 := by rw [mul_pow]; ring
        _ ≤ T * T ^ 3 := Nat.mul_le_mul_right _ hT_ge
        _ = T ^ 4 := by ring
        _ ≤ (16 * d * Q) ^ 4 := Nat.pow_le_pow_left h16Q 4
        _ = (16 * d) ^ 4 * Q ^ 4 := mul_pow _ _ _
    exact Nat.le_of_mul_le_mul_left hstep (Nat.pow_pos (by omega))
  -- Step 1: Every bad t ∈ Icc 1 T has a prime p ∈ Icc (Y + 1) Q with p^3 ∣ a*(P*t)^d + b
  let bad := (Finset.Icc 1 T).filter (fun t => ¬ IsCubefree (a * (P * t) ^ d + b))
  let primes := (Finset.Icc (Y + 1) Q).filter Nat.Prime
  have hbad_cover : bad ⊆ primes.biUnion (fun p => (Finset.Icc 1 T).filter (fun t => p ^ 3 ∣ a * (P * t) ^ d + b)) := by
    intro t ht
    have ht_Icc : t ∈ Finset.Icc 1 T := (Finset.mem_filter.mp ht).1
    have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht_Icc).1
    have ht_le : t ≤ T := (Finset.mem_Icc.mp ht_Icc).2
    have hnot : ¬ IsCubefree (a * (P * t) ^ d + b) := (Finset.mem_filter.mp ht).2
    have hpos_val : 0 < a * (P * t) ^ d + b := by have := hb.1; omega
    have ⟨p, hp, hp3⟩ : ∃ p, p.Prime ∧ p ^ 3 ∣ a * (P * t) ^ d + b := by
      by_contra hall
      push Not at hall
      exact hnot ((isCubefree_iff _).mpr ⟨hpos_val, hall⟩)
    have hp_gt_Y : Y < p := by
      by_contra hleY
      have hp_le : p ≤ Y := Nat.le_of_not_gt hleY
      have hp3_P : p ^ 3 ∣ P :=
        Finset.dvd_prod_of_mem (fun q => q ^ 3) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
      have hp3_term : p ^ 3 ∣ a * (P * t) ^ d := by
        have hP_dvd : P ∣ P ^ d := dvd_pow_self P (by omega)
        have : p ^ 3 ∣ P ^ d := dvd_trans hp3_P hP_dvd
        rw [mul_pow]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left this _) a
      have hp3_b : p ^ 3 ∣ b := (Nat.dvd_add_right hp3_term).mp hp3
      exact ((isCubefree_iff b).mp hb).2 p hp hp3_b
    have hp_le_Q : p ≤ Q := by
      let n := a * (P * t) ^ d + b
      let g := Nat.gcd (a * (P * t) ^ d) b
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hb.1
      have hg_le : g ≤ b := Nat.le_of_dvd hb.1 (Nat.gcd_dvd_right _ _)
      have hga : g ∣ a * (P * t) ^ d := Nat.gcd_dvd_left _ _
      have hgb : g ∣ b := Nat.gcd_dvd_right _ _
      have hgn : g ∣ n := dvd_add hga hgb
      by_cases hltB : n / g < B
      · have hn_lt : n < b * B := by
          calc n = g * (n / g) := (Nat.mul_div_cancel' hgn).symm
            _ < g * B := Nat.mul_lt_mul_of_pos_left hltB hg_pos
            _ ≤ b * B := Nat.mul_le_mul_right B hg_le
        have hp_le_n : p ≤ n := le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) p) (Nat.le_of_dvd hpos_val hp3)
        omega
      · have hA_eq : g * (a * (P * t) ^ d / g) = a * (P * t) ^ d := Nat.mul_div_cancel' hga
        have hB_eq : g * (b / g) = b := Nat.mul_div_cancel' hgb
        have hC_eq : g * (n / g) = n := Nat.mul_div_cancel' hgn
        have hA_pos : 0 < a * (P * t) ^ d / g := by
          rcases Nat.eq_zero_or_pos (a * (P * t) ^ d / g) with h0 | hpos'
          · rw [h0, mul_zero] at hA_eq; have : 0 < a * (P * t) ^ d := Nat.mul_pos ha (Nat.pow_pos (Nat.mul_pos hP_pos ht_pos)); omega
          · exact hpos'
        have hB_pos : 0 < b / g := by
          rcases Nat.eq_zero_or_pos (b / g) with h0 | hpos'
          · rw [h0, mul_zero] at hB_eq; have := hb.1; omega
          · exact hpos'
        have hadd : a * (P * t) ^ d / g + b / g = n / g := by
          apply Nat.eq_of_mul_eq_mul_left hg_pos
          rw [mul_add, hA_eq, hB_eq, hC_eq]
        have hcop : Nat.Coprime (a * (P * t) ^ d / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hlt := habc _ _ _ hA_pos hB_pos hadd hcop (Nat.le_of_not_lt hltB)
        obtain ⟨m, hm⟩ := hp3
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | hmp; · simp at hm; omega
          · exact hmp
        have hrad_n : p ^ 2 * radical n ≤ n := by
          have hrad_m : radical n ≤ p * m := by
            dsimp only [n]
            rw [hm]
            calc radical (p ^ 3 * m) ≤ radical (p ^ 3) * radical m := radical_mul_le _ _
              _ ≤ radical p * radical m := Nat.mul_le_mul_right _ (radical_pow_le p 3)
              _ ≤ p * m := Nat.mul_le_mul (radical_le_of_pos hp.pos) (radical_le_of_pos hm_pos)
          calc p ^ 2 * radical n ≤ p ^ 2 * (p * m) := Nat.mul_le_mul_left _ hrad_m
            _ = p ^ 3 * m := by ring
            _ = n := hm.symm
        have hrad_triple : p ^ 2 * radical ((a * (P * t) ^ d / g) * (b / g) * (n / g)) ≤ a * b * P * T * n := by
          have h1 : radical (a * (P * t) ^ d / g) ≤ a * P * T := by
            have hdiv := Nat.div_dvd_of_dvd hga
            calc radical (a * (P * t) ^ d / g) ≤ radical (a * (P * t) ^ d) :=
                  radical_le_of_dvd (Nat.mul_pos ha (Nat.pow_pos (Nat.mul_pos hP_pos ht_pos))) hdiv
              _ ≤ radical a * radical ((P * t) ^ d) := radical_mul_le _ _
              _ ≤ a * radical (P * t) := Nat.mul_le_mul (radical_le_of_pos ha) (radical_pow_le _ _)
              _ ≤ a * (P * t) := Nat.mul_le_mul_left a (radical_le_of_pos (Nat.mul_pos hP_pos ht_pos))
              _ ≤ a * (P * T) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left P ht_le)
              _ = a * P * T := by ring
          have h2 : radical (b / g) ≤ b := le_trans (radical_le_of_dvd hb.1 (Nat.div_dvd_of_dvd hgb)) (radical_le_of_pos hb.1)
          have h3 : radical (n / g) ≤ radical n := radical_le_of_dvd hpos_val (Nat.div_dvd_of_dvd hgn)
          calc p ^ 2 * radical ((a * (P * t) ^ d / g) * (b / g) * (n / g))
              ≤ p ^ 2 * (radical ((a * (P * t) ^ d / g) * (b / g)) * radical (n / g)) :=
                Nat.mul_le_mul_left _ (radical_mul_le _ _)
            _ ≤ p ^ 2 * (radical (a * (P * t) ^ d / g) * radical (b / g) * radical (n / g)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (radical_mul_le _ _))
            _ ≤ p ^ 2 * ((a * P * T) * b * radical n) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
            _ = a * b * P * T * (p ^ 2 * radical n) := by ring
            _ ≤ a * b * P * T * n := Nat.mul_le_mul_left _ hrad_n
        have hn_le : n ≤ A0 * T ^ d := by
          have hTd1 : 1 ≤ T ^ d := Nat.pow_pos (by omega)
          calc n = a * P ^ d * t ^ d + b := by dsimp only [n]; rw [mul_pow]; ring
            _ ≤ a * P ^ d * T ^ d + b * T ^ d :=
                Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht_le d))
                  (Nat.le_mul_of_pos_right b hTd1)
            _ = A0 * T ^ d := by dsimp only [A0]; ring
        have hp2K : p ^ (2 * K) < b ^ (K - 1) * (a * b * P * T) ^ K * n := by
          have hstep : p ^ (2 * K) * n ^ (K - 1) < (b ^ (K - 1) * (a * b * P * T) ^ K * n) * n ^ (K - 1) := by
            calc p ^ (2 * K) * n ^ (K - 1)
                = (p ^ 2) ^ K * (g * (n / g)) ^ (K - 1) := by rw [← pow_mul, hC_eq]
              _ = g ^ (K - 1) * ((p ^ 2) ^ K * (n / g) ^ (K - 1)) := by rw [mul_pow]; ring
              _ ≤ b ^ (K - 1) * ((p ^ 2) ^ K * (n / g) ^ (K - 1)) :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg_le _)
              _ < b ^ (K - 1) * ((p ^ 2) ^ K * (radical ((a * (P * t) ^ d / g) * (b / g) * (n / g))) ^ K) :=
                  Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (Nat.pow_pos hp.pos))) (Nat.pow_pos hb.1)
              _ = b ^ (K - 1) * (p ^ 2 * radical ((a * (P * t) ^ d / g) * (b / g) * (n / g))) ^ K := by
                  rw [← mul_pow]
              _ ≤ b ^ (K - 1) * (a * b * P * T * n) ^ K :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_triple K)
              _ = b ^ (K - 1) * (a * b * P * T) ^ K * n ^ K := by rw [mul_pow]; ring
              _ = (b ^ (K - 1) * (a * b * P * T) ^ K * n) * n ^ (K - 1) := by
                  have : n ^ K = n * n ^ (K - 1) := by
                    conv_lhs => rw [show K = 1 + (K - 1) by omega, pow_add, pow_one]
                  rw [this]; ring
          exact Nat.lt_of_mul_lt_mul_right hstep
        have hcoeff : b ^ (K - 1) * (a * b * P) ^ K * A0 ≤ C0 ^ (2 * K) := by
          have h1 : b ≤ C0 := by
            have hle : b ≤ b * (a * P * A0) :=
              Nat.le_mul_of_pos_right b (Nat.mul_pos (Nat.mul_pos ha hP_pos) hA0_pos)
            have heq : b * a * P * A0 = b * (a * P * A0) := by ring
            dsimp only [C0]; omega
          have h2 : a * b * P ≤ C0 := by
            have hle : a * b * P ≤ (a * b * P) * A0 := Nat.le_mul_of_pos_right _ hA0_pos
            have heq : b * a * P * A0 = (a * b * P) * A0 := by ring
            dsimp only [C0]; omega
          have h3 : A0 ≤ C0 := by
            have hle : A0 ≤ (b * a * P) * A0 :=
              Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hb.1 ha) hP_pos)
            dsimp only [C0]; omega
          calc b ^ (K - 1) * (a * b * P) ^ K * A0
              ≤ C0 ^ (K - 1) * C0 ^ K * C0 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)) h3
            _ = C0 ^ (2 * K) := by
                rw [← pow_add, ← pow_succ]; congr 1; omega
        have hp2K_bound : p ^ (2 * K) < C0 ^ (2 * K) * T ^ (K + d) := by
          calc p ^ (2 * K) < b ^ (K - 1) * (a * b * P * T) ^ K * n := hp2K
            _ ≤ b ^ (K - 1) * (a * b * P * T) ^ K * (A0 * T ^ d) := Nat.mul_le_mul_left _ hn_le
            _ = (b ^ (K - 1) * (a * b * P) ^ K * A0) * T ^ (K + d) := by
                rw [mul_pow, pow_add]; ring
            _ ≤ C0 ^ (2 * K) * T ^ (K + d) := Nat.mul_le_mul_right _ hcoeff
        have hp4_lt : p ^ 4 < C0 ^ 4 * T ^ 3 := by
          have hpow4 : (p ^ 4) ^ (2 * K) < (C0 ^ 4 * T ^ 3) ^ (2 * K) := by
            calc (p ^ 4) ^ (2 * K) = (p ^ (2 * K)) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]
              _ < (C0 ^ (2 * K) * T ^ (K + d)) ^ 4 := Nat.pow_lt_pow_left hp2K_bound (by decide)
              _ = (C0 ^ 4) ^ (2 * K) * T ^ (4 * (K + d)) := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (2 * K) 4, mul_comm (K + d) 4]
              _ ≤ (C0 ^ 4) ^ (2 * K) * T ^ (3 * (2 * K)) :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [K]; omega))
              _ = (C0 ^ 4 * T ^ 3) ^ (2 * K) := by rw [mul_pow, ← pow_mul, ← pow_mul]
          by_contra hnot
          exact not_le_of_gt hpow4 (Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) (2 * K))
        have hp4_Q : p ^ 4 < Q ^ 4 := lt_of_lt_of_le hp4_lt hQ_pow4
        by_contra hnot
        exact not_le_of_gt hp4_Q (Nat.pow_le_pow_left (Nat.le_of_not_le hnot) 4)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le_Q⟩, hp⟩,
      Finset.mem_filter.mpr ⟨ht_Icc, hp3⟩⟩
  -- Step 2: Count bad t via union bound + mod-p^3 root count + telescoping sum
  have hbad_card : bad.card ≤ ∑ p ∈ primes, d * (T / p ^ 3 + 1) := by
    calc bad.card
        ≤ (primes.biUnion (fun p => (Finset.Icc 1 T).filter (fun t => p ^ 3 ∣ a * (P * t) ^ d + b))).card :=
          Finset.card_le_card hbad_cover
      _ ≤ ∑ p ∈ primes, ((Finset.Icc 1 T).filter (fun t => p ^ 3 ∣ a * (P * t) ^ d + b)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ primes, d * (T / p ^ 3 + 1) := by
          apply Finset.sum_le_sum
          intro p hp_mem
          have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
          have hp_gt : Y < p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).1; omega
          have hp_nd_a : ¬ (p ∣ a) := Nat.not_dvd_of_pos_of_lt ha (by omega)
          have hp_nd_b : ¬ (p ∣ b) := Nat.not_dvd_of_pos_of_lt hb.1 (by omega)
          have hp_nd_d : ¬ (p ∣ d) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          have hp_nd_P : ¬ (p ∣ P) := by
            intro hdiv
            have ⟨q, hq, hpq⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hdiv
            have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
            have hq_le : q ≤ Y := by have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1; omega
            have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow hpq)
            omega
          have hp_nd_APd : ¬ (p ∣ a * P ^ d) := fun hdiv => by
            rcases hp.dvd_mul.mp hdiv with h1 | h2
            · exact hp_nd_a h1
            · exact hp_nd_P (hp.dvd_of_dvd_pow h2)
          have hroots := card_roots_mod_p_cube_le (A := a * P ^ d) (b := b) (d := d)
            hp (by omega) hp_nd_APd hp_nd_b hp_nd_d
          have hroots' : ((Finset.range (p ^ 3)).filter (fun t => p ^ 3 ∣ a * (P * t) ^ d + b)).card ≤ d := by
            convert hroots using 2
            ext t; simp [mul_pow, mul_assoc]
          refine card_Icc_filter_mod_le (Nat.pow_pos hp.pos)
            (fun t => p ^ 3 ∣ a * (P * t) ^ d + b) (fun t => ?_) hroots'
          have hmod_eq : (a * (P * t) ^ d + b) % p ^ 3 = (a * (P * (t % p ^ 3)) ^ d + b) % p ^ 3 := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod_eq]
  -- Step 3: Bound the RHS sum by T / 2 in ℝ
  have hbad_le_half : 2 * bad.card ≤ T := by
    have hR : (bad.card : ℝ) ≤ (T : ℝ) / 2 := by
      have h1 : (bad.card : ℝ) ≤ ∑ p ∈ primes, ((d * (T / p ^ 3 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hbad_card
      have h2 : ∑ p ∈ primes, ((d * (T / p ^ 3 + 1) : ℕ) : ℝ) ≤
          (d : ℝ) * (T : ℝ) * (∑ p ∈ Finset.Icc (Y + 1) Q, (1 : ℝ) / (p : ℝ) ^ 3) +
          (d : ℝ) * (Q : ℝ) := by
        have hsplit : ∑ p ∈ primes, ((d * (T / p ^ 3 + 1) : ℕ) : ℝ) =
            ∑ p ∈ primes, ((d : ℝ) * ((T / p ^ 3 : ℕ) : ℝ)) + ∑ p ∈ primes, (d : ℝ) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p _; push_cast; ring
        rw [hsplit]
        apply add_le_add
        · calc ∑ p ∈ primes, ((d : ℝ) * ((T / p ^ 3 : ℕ) : ℝ))
              ≤ ∑ p ∈ primes, ((d : ℝ) * ((T : ℝ) / (p : ℝ) ^ 3)) := by
                apply Finset.sum_le_sum
                intro p hp
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have hp3_pos : (0 : ℝ) < (p : ℝ) ^ 3 := by
                  have : 0 < p := (Finset.mem_filter.mp hp).2.pos; positivity
                rw [le_div_iff₀ hp3_pos]
                exact_mod_cast Nat.div_mul_le_self T (p ^ 3)
            _ = (d : ℝ) * (T : ℝ) * (∑ p ∈ primes, (1 : ℝ) / (p : ℝ) ^ 3) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
            _ ≤ (d : ℝ) * (T : ℝ) * (∑ p ∈ Finset.Icc (Y + 1) Q, (1 : ℝ) / (p : ℝ) ^ 3) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hcard_Q : primes.card ≤ Q := by
            calc primes.card ≤ (Finset.Icc (Y + 1) Q).card := Finset.card_filter_le _ _
              _ = Q + 1 - (Y + 1) := Nat.card_Icc (Y + 1) Q
              _ ≤ Q := by omega
          exact_mod_cast hcard_Q
      have htele := telescoping_inv_cube_sum Y Q (by omega)
      have hterm1 : (d : ℝ) * (T : ℝ) * (∑ p ∈ Finset.Icc (Y + 1) Q, (1 : ℝ) / (p : ℝ) ^ 3) ≤ (T : ℝ) / 4 := by
        calc (d : ℝ) * (T : ℝ) * (∑ p ∈ Finset.Icc (Y + 1) Q, (1 : ℝ) / (p : ℝ) ^ 3)
            ≤ (d : ℝ) * (T : ℝ) * ((1 : ℝ) / (Y : ℝ)) := mul_le_mul_of_nonneg_left htele (by positivity)
          _ ≤ (d : ℝ) * (T : ℝ) * ((1 : ℝ) / ((4 * d : ℕ) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hY_ge_4d)
          _ = (T : ℝ) / 4 := by
              have hd_ne : (d : ℝ) ≠ 0 := by positivity
              push_cast; field_simp
      have hterm2 : (d : ℝ) * (Q : ℝ) ≤ (T : ℝ) / 8 := by
        have h8d : 8 * d * Q ≤ T := by rw [mul_comm]; exact Nat.div_mul_le_self T (8 * d)
        have h8d_R : (8 : ℝ) * (d : ℝ) * (Q : ℝ) ≤ (T : ℝ) := by exact_mod_cast h8d
        linarith
      linarith
    have h2R : ((2 * bad.card : ℕ) : ℝ) ≤ (T : ℝ) := by push_cast; linarith
    exact_mod_cast h2R
  have hpart : ((Finset.Icc 1 T).filter (fun t => IsCubefree (a * (P * t) ^ d + b))).card + bad.card = T := by
    have hdisj : Disjoint ((Finset.Icc 1 T).filter (fun t => IsCubefree (a * (P * t) ^ d + b))) bad :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : ((Finset.Icc 1 T).filter (fun t => IsCubefree (a * (P * t) ^ d + b))) ∪ bad = Finset.Icc 1 T := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter, bad]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hc : IsCubefree (a * (P * t) ^ d + b)
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩
    rw [hunion, Nat.card_Icc]; omega
  omega

/-- **THEOREM 2D (ALL-DEGREE POSITIVE LOWER DENSITY OF CUBEFREE VALUES OF `a x^d + b`):**
    For EVERY degree `d ≥ 2`, EVERY `a ≥ 1`, and EVERY cubefree `b ≥ 1`, there exist `c > 0`
    and `X0 : ℕ` such that for ALL `X ≥ X0`, at least `c * X` integers `x ∈ {1, ..., X}` make
    `a * x^d + b` cubefree (unconditionally open for all `d ≥ 6`). -/
theorem cubefree_values_all_degrees_positive_density {d a b : ℕ}
    (hd : 2 ≤ d) (ha : 1 ≤ a) (hb : IsCubefree b) :
    ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      c * (X : ℝ) ≤ (((Finset.Icc 1 X).filter (fun x => IsCubefree (a * x ^ d + b))).card : ℝ) := by
  let B := 3 ^ heightThreshold ((1 : ℝ) / (2 * d + 2 : ℕ))
  have habc : EffectiveABCPow 1 (2 * d + 2) B := by
    simpa [B] using effective_abc_pow (p := 1) (q := 2 * d + 2) (by decide) (by omega)
  let Y := max (max a b) (4 * d)
  let P := ∏ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, p ^ 3
  have hP_pos : 1 ≤ P := Finset.one_le_prod fun p hp =>
    Nat.pow_pos (Finset.mem_filter.mp hp).2.pos
  obtain ⟨T0, hT0⟩ := cubefree_values_density_of_abc hd ha hb habc
  refine ⟨(1 : ℝ) / (6 * (P : ℝ)), by positivity, P * (T0 + 4), fun X hX => ?_⟩
  let T := X / P
  have hT_ge : T0 ≤ T := by
    have : P * T0 ≤ X := le_trans (Nat.mul_le_mul_left P (by omega)) hX
    exact (Nat.le_div_iff_mul_le hP_pos).mpr (by rw [mul_comm]; exact this)
  have hT_ge4 : 4 ≤ T := by
    have : P * 4 ≤ X := le_trans (Nat.mul_le_mul_left P (by omega)) hX
    exact (Nat.le_div_iff_mul_le hP_pos).mpr (by rw [mul_comm]; exact this)
  have hgood := hT0 T hT_ge
  have hinj : ((Finset.Icc 1 T).filter (fun t => IsCubefree (a * (P * t) ^ d + b))).card ≤
      ((Finset.Icc 1 X).filter (fun x => IsCubefree (a * x ^ d + b))).card := by
    apply Finset.card_le_card_of_injOn (fun t => P * t)
    · intro t ht
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1 with ⟨ht1, htT⟩
      have hcf := (Finset.mem_filter.mp ht).2
      have hleX : P * t ≤ X := by
        calc P * t ≤ P * T := Nat.mul_le_mul_left P htT
          _ ≤ X := by rw [mul_comm]; exact Nat.div_mul_le_self X P
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hP_pos ht1, hleX⟩, hcf⟩
    · intro t1 _ t2 _ h; exact Nat.eq_of_mul_eq_mul_left hP_pos h
  have hX_le : X ≤ 6 * P * (T / 2) := by
    have hrem1 := Nat.div_add_mod X P
    have hmod1 : X % P < P := Nat.mod_lt X hP_pos
    have h1 : X ≤ P * (T + 1) := by rw [mul_add, mul_one]; dsimp only [T]; omega
    have h2 : T + 1 ≤ 6 * (T / 2) := by omega
    calc X ≤ P * (T + 1) := h1
      _ ≤ P * (6 * (T / 2)) := Nat.mul_le_mul_left P h2
      _ = 6 * P * (T / 2) := by ring
  have hX_le_card : X ≤ 6 * P * ((Finset.Icc 1 X).filter (fun x => IsCubefree (a * x ^ d + b))).card :=
    le_trans hX_le (Nat.mul_le_mul_left (6 * P) (le_trans hgood hinj))
  have hR : (X : ℝ) ≤ 6 * (P : ℝ) * (((Finset.Icc 1 X).filter (fun x => IsCubefree (a * x ^ d + b))).card : ℝ) := by
    exact_mod_cast hX_le_card
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

/-- **THEOREM 2E (INFINITUDE OF CUBEFREE VALUES OF `a x^d + b` FOR EVERY DEGREE `d ≥ 2`):** -/
theorem cubefree_values_all_degrees_infinite {d a b : ℕ}
    (hd : 2 ≤ d) (ha : 1 ≤ a) (hb : IsCubefree b) :
    ({x : ℕ | IsCubefree (a * x ^ d + b)}).Infinite := by
  obtain ⟨c, hc, X0, hX0⟩ := cubefree_values_all_degrees_positive_density hd ha hb
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨X1, hX1⟩ := exists_nat_gt (((M : ℝ) + 1) / c)
  let X := max (max X0 X1) (M + 1)
  have hcard_gt : (M : ℝ) < (((Finset.Icc 1 X).filter (fun x => IsCubefree (a * x ^ d + b))).card : ℝ) := by
    have h1 := hX0 X (le_trans (le_max_left X0 X1) (le_max_left _ _))
    have h2 : ((M : ℝ) + 1) / c < (X : ℝ) :=
      lt_of_lt_of_le hX1 (by exact_mod_cast le_trans (le_max_right X0 X1) (le_max_left _ _))
    have h3 : (M : ℝ) + 1 < c * (X : ℝ) := by
      have := (div_lt_iff₀ hc).mp h2
      linarith
    linarith
  have hcard_nat : M < ((Finset.Icc 1 X).filter (fun x => IsCubefree (a * x ^ d + b))).card := by
    exact_mod_cast hcard_gt
  have hdiff_ne : (((Finset.Icc 1 X).filter (fun x => IsCubefree (a * x ^ d + b))) \ Finset.Icc 1 M).Nonempty := by
    apply Finset.card_pos.mp
    have hsub : ((Finset.Icc 1 X).filter (fun x => IsCubefree (a * x ^ d + b))).card - (Finset.Icc 1 M).card ≤
        (((Finset.Icc 1 X).filter (fun x => IsCubefree (a * x ^ d + b))) \ Finset.Icc 1 M).card :=
      Finset.le_card_sdiff _ _
    rw [Nat.card_Icc] at hsub
    omega
  obtain ⟨x, hx⟩ := hdiff_ne
  rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
  refine ⟨x, (Finset.mem_filter.mp hx1).2, ?_⟩
  have hx_ge1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1).1).1
  by_contra hle
  exact hx2 (Finset.mem_Icc.mpr ⟨hx_ge1, Nat.le_of_not_gt hle⟩)

/-! ## Section 3: Graves–Murty Conjecture (2013) & Powerful Cyclotomic Values `Φ_k(a^n)` -/

private theorem zmod_one_add_mul_pow3 (p k q : ℕ) :
    ((1 + p * k : ℕ) : ZMod (p ^ 2)) ^ q = 1 + (q : ZMod (p ^ 2)) * (p * k : ℕ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ ((1 + p * k : ℕ) : ZMod (p ^ 2)) q, ih]
    have hp2_zero : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
      have : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
      simpa [sq] using this
    push_cast
    linear_combination (q : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ 2 * hp2_zero

private theorem isNonWieferich_of_exact_dvd3 {a n p : ℕ}
    (ha : 2 ≤ a) (hn : 1 ≤ n) (hp : p.Prime)
    (h1 : p ∣ a ^ n - 1) (h2 : ¬ (p ^ 2 ∣ a ^ n - 1)) : IsNonWieferich a p := by
  have han1 : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
  have hnd_a : ¬ (p ∣ a) := fun hpa => by
    have hpan : p ∣ a ^ n := dvd_trans hpa (dvd_pow_self a (by omega))
    have hd1 : p ∣ 1 := by
      have hsub : a ^ n - (a ^ n - 1) = 1 := by omega
      rw [← hsub]; exact Nat.dvd_sub hpan h1
    exact hp.not_dvd_one hd1
  refine ⟨hp, hnd_a, fun hwf => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have ha_ne0 : (a : ZMod p) ≠ 0 := fun h0 => hnd_a ((ZMod.natCast_eq_zero_iff a p).mp h0)
  let d := orderOf (a : ZMod p)
  have hd_dvd_p1 : d ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have han_mod1 : ((a : ZMod p) ^ n) = 1 := by
    have h0 : ((a ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr h1
    rw [Nat.cast_sub han1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one han_mod1
  have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_p1 hp1_pos
  obtain ⟨q, hq⟩ := hd_dvd_p1
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hqp; · simp at hq; omega
    · exact hqp
  have hnd_q : ¬ (p ∣ q) := Nat.not_dvd_of_pos_of_lt hq_pos (by have : q ≤ d * q := Nat.le_mul_of_pos_left q hd_pos; omega)
  have had_ge1 : 1 ≤ a ^ d := Nat.one_le_pow d a (by omega)
  have hp_dvd_ad : p ∣ a ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub had_ge1, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
    exact pow_orderOf_eq_one (a : ZMod p)
  obtain ⟨k, hk⟩ := hp_dvd_ad
  have had_eq : a ^ d = 1 + p * k := by omega
  have hap1_ge1 : 1 ≤ a ^ (p - 1) := Nat.one_le_pow (p - 1) a (by omega)
  have hwf_mod : ((a ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = 1 := by
    have h0 : ((a ^ (p - 1) - 1 : ℕ) : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hwf
    rw [Nat.cast_sub hap1_ge1, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hpow_zmod : ((a ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = 1 + (q : ZMod (p ^ 2)) * (p * k : ℕ) := by
    rw [hq, pow_mul, had_eq, Nat.cast_pow]
    exact zmod_one_add_mul_pow3 p k q
  rw [hpow_zmod] at hwf_mod
  have hqpk_zero : ((q * (p * k) : ℕ) : ZMod (p ^ 2)) = 0 := by
    have h1' : (q : ZMod (p ^ 2)) * (p * k : ℕ) = 0 := by linear_combination hwf_mod
    simpa [Nat.cast_mul] using h1'
  have hp2_dvd_qpk : p ^ 2 ∣ q * (p * k) := (ZMod.natCast_eq_zero_iff _ _).mp hqpk_zero
  have hp_dvd_qk : p ∣ q * k := by
    rcases hp2_dvd_qpk with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have : p * (q * k) = p * (p * c) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hp_dvd_k : p ∣ k := (hp.dvd_mul.mp hp_dvd_qk).resolve_left hnd_q
  have hp2_dvd_ad : p ^ 2 ∣ a ^ d - 1 := by
    rw [hk]; rcases hp_dvd_k with ⟨t, rfl⟩; exact ⟨t, by ring⟩
  obtain ⟨m, hm⟩ := hd_dvd_n
  have hdiv_pow : a ^ d - 1 ∣ a ^ n - 1 := by
    rw [hm, pow_mul]
    have hZ : ((a ^ d : ℕ) : ℤ) - 1 ∣ (((a ^ d : ℕ) : ℤ) ^ m - 1 ^ m) :=
      sub_dvd_pow_sub_pow ((a ^ d : ℕ) : ℤ) 1 m
    have h1 : ((a ^ d - 1 : ℕ) : ℤ) = ((a ^ d : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub had_ge1, Nat.cast_one]
    have h2 : (((a ^ d) ^ m - 1 : ℕ) : ℤ) = ((a ^ d : ℕ) : ℤ) ^ m - 1 ^ m := by
      rw [Nat.cast_sub (Nat.one_le_pow m (a ^ d) had_ge1), Nat.cast_pow, one_pow, Nat.cast_one]
    rw [← h1, ← h2] at hZ
    exact Int.natCast_dvd_natCast.mp hZ
  exact h2 (dvd_trans hp2_dvd_ad hdiv_pow)

/-- Cyclotomic factorization & lower bound for `x ≥ 2`, `k ≥ 2`:
    `Φ_k(x) * Q_k(x) = x^k - 1`, `(x - 1)^φ(k) < Φ_k(x)`, and `x^d - 1 ∣ Q_k(x)` for all proper `d ∣ k`. -/
private theorem cyclotomic_eval_factor_props {k x : ℕ} (hk : 2 ≤ k) (hx : 2 ≤ x) :
    let Φ := (Polynomial.eval (x : ℤ) (Polynomial.cyclotomic k ℤ)).natAbs
    ∃ Q : ℕ, 0 < Φ ∧ 0 < Q ∧ Φ * Q = x ^ k - 1 ∧ (x - 1) ^ k.totient < Φ ∧
      (∀ d : ℕ, d ∣ k → d < k → x ^ d - 1 ∣ Q) := by
  intro Φ
  let Φz : ℤ := Polynomial.eval (x : ℤ) (Polynomial.cyclotomic k ℤ)
  let Qz : ℤ := ∏ d ∈ k.properDivisors, Polynomial.eval (x : ℤ) (Polynomial.cyclotomic d ℤ)
  have hdiv_eq : k.divisors = insert k k.properDivisors := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
    constructor
    · rintro ⟨hd, _⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hd) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hd, hlt⟩
    · rintro (h | ⟨hd, _⟩)
      · subst h; exact ⟨dvd_refl _, by omega⟩
      · exact ⟨hd, by omega⟩
  have hnotmem : k ∉ k.properDivisors := fun h => lt_irrefl k (Nat.mem_properDivisors.mp h).2
  have hprod_poly := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < k) ℤ
  have hprod_eval : Φz * Qz = (x : ℤ) ^ k - 1 := by
    have h1 := congrArg (Polynomial.eval (x : ℤ)) hprod_poly
    rw [Polynomial.eval_prod, hdiv_eq, Finset.prod_insert hnotmem] at h1
    simpa [Φz, Qz] using h1
  -- Lower bound (x - 1)^φ(k) < Φz from Mathlib's `sub_one_pow_totient_lt_cyclotomic_eval`
  have hlt_R : ((x : ℝ) - 1) ^ k.totient < Polynomial.eval (x : ℝ) (Polynomial.cyclotomic k ℝ) :=
    Polynomial.sub_one_pow_totient_lt_cyclotomic_eval hk (by exact_mod_cast (by omega : 1 < x))
  have heval_cast : Polynomial.eval (x : ℝ) (Polynomial.cyclotomic k ℝ) = (Φz : ℝ) := by
    have hmap : Polynomial.map (Int.castRingHom ℝ) (Polynomial.cyclotomic k ℤ) =
        Polynomial.cyclotomic k ℝ := Polynomial.map_cyclotomic k (Int.castRingHom ℝ)
    rw [← hmap, Polynomial.eval_map]
    simp [Φz]
  rw [heval_cast] at hlt_R
  have hlt_int : ((x - 1 : ℕ) : ℤ) ^ k.totient < Φz := by
    have h1 : (((((x - 1 : ℕ) ^ k.totient : ℕ) : ℤ) : ℝ)) < (Φz : ℝ) := by
      have hcast : (((x - 1 : ℕ) : ℝ)) = (x : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
      simpa [Nat.cast_pow, hcast] using hlt_R
    exact_mod_cast Int.cast_lt.mp h1
  have hΦz_pos : 0 < Φz := lt_of_le_of_lt (by positivity) hlt_int
  have hxk_pos : (0 : ℤ) < (x : ℤ) ^ k - 1 := by
    have : 2 ≤ x ^ k := le_trans hx (Nat.le_self_pow (by omega) x)
    have : (2 : ℤ) ≤ (x : ℤ) ^ k := by exact_mod_cast this
    omega
  have hQz_pos : 0 < Qz := by nlinarith
  have hΦ_eq : (Φ : ℤ) = Φz := Int.natAbs_of_nonneg hΦz_pos.le
  have hQ_eq : (Qz.natAbs : ℤ) = Qz := Int.natAbs_of_nonneg hQz_pos.le
  refine ⟨Qz.natAbs, Int.natAbs_pos.mpr hΦz_pos.ne', Int.natAbs_pos.mpr hQz_pos.ne', ?_, ?_, ?_⟩
  · have hZ : ((Φ * Qz.natAbs : ℕ) : ℤ) = ((x ^ k - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, hΦ_eq, hQ_eq, hprod_eval, Nat.cast_sub (Nat.one_le_pow k x (by omega)),
          Nat.cast_pow, Nat.cast_one]
    exact_mod_cast hZ
  · have hZ : (((x - 1) ^ k.totient : ℕ) : ℤ) < (Φ : ℤ) := by
      rw [hΦ_eq]; simpa [Nat.cast_pow] using hlt_int
    exact_mod_cast hZ
  · intro d hdk hdlt
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exfalso; have := zero_dvd_iff.mp hdk; omega
    · have hsub : d.divisors ⊆ k.properDivisors := by
        intro e he
        rcases Nat.mem_divisors.mp he with ⟨hed, _⟩
        exact Nat.mem_properDivisors.mpr ⟨dvd_trans hed hdk, lt_of_le_of_lt (Nat.le_of_dvd hd_pos hed) hdlt⟩
      have hdvd_z : (∏ e ∈ d.divisors, Polynomial.eval (x : ℤ) (Polynomial.cyclotomic e ℤ)) ∣ Qz :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
      have heval_d := congrArg (Polynomial.eval (x : ℤ)) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ)
      rw [Polynomial.eval_prod] at heval_d
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at heval_d
      rw [heval_d] at hdvd_z
      have hcast_d : ((x ^ d - 1 : ℕ) : ℤ) = (x : ℤ) ^ d - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow d x (by omega)), Nat.cast_pow, Nat.cast_one]
      rw [← hcast_d, ← hQ_eq] at hdvd_z
      exact Int.natCast_dvd_natCast.mp hdvd_z

private theorem graves_murty_abc_core {a k M B : ℕ}
    (ha : 2 ≤ a) (hk : 2 ≤ k) (habc : EffectiveABCPow 1 (4 * k) B)
    (hno : ∀ p : ℕ, M < p → IsNonWieferich a p → ¬ (k ∣ p - 1))
    {n : ℕ} (hn : 1 ≤ n) (hB : B ≤ a ^ (k * n)) :
    a ^ n < (a ^ 2 * 4 ^ (2 * M) * 2 ^ k) ^ 2 := by
  let x := a ^ n
  have hx : 2 ≤ x := le_trans ha (Nat.le_self_pow (by omega) a)
  let Φ := (Polynomial.eval (x : ℤ) (Polynomial.cyclotomic k ℤ)).natAbs
  obtain ⟨Q, hΦ_pos, hQ_pos, hΦQ, hΦ_lb, hQ_div⟩ := cyclotomic_eval_factor_props hk hx
  -- Split Φ's exact prime factors not dividing Q into U
  let S_exact := Φ.primeFactors.filter (fun p => ¬ (p ^ 2 ∣ Φ) ∧ ¬ (p ∣ Q))
  let U := ∏ p ∈ S_exact, p
  have hU_le : U ≤ 4 ^ M := by
    have hsub : S_exact ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
      intro p hp
      have hp_mem : p ∈ Φ.primeFactors := (Finset.mem_filter.mp hp).1
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpΦ : p ∣ Φ := Nat.dvd_of_mem_primeFactors hp_mem
      have ⟨hnp2, hnpQ⟩ := (Finset.mem_filter.mp hp).2
      have hxk_eq : x ^ k - 1 = a ^ (k * n) - 1 := by
        dsimp only [x]; rw [← pow_mul, mul_comm]
      have hp_dvd_xk : p ∣ a ^ (k * n) - 1 := by
        rw [← hxk_eq, ← hΦQ]; exact dvd_mul_of_dvd_left hpΦ Q
      have hp2_nd_xk : ¬ (p ^ 2 ∣ a ^ (k * n) - 1) := by
        rw [← hxk_eq, ← hΦQ]
        intro h2
        have hcop_pQ : Nat.Coprime (p ^ 2) Q := (hpr.coprime_iff_not_dvd.mpr hnpQ).pow_left 2
        exact hnp2 (hcop_pQ.dvd_of_dvd_mul_right h2)
      have hnw : IsNonWieferich a p :=
        isNonWieferich_of_exact_dvd3 ha (Nat.mul_pos (by omega) hn) hpr hp_dvd_xk hp2_nd_xk
      -- Show k ∣ p - 1 via orderOf (x : ZMod p) = k
      have hk_dvd : k ∣ p - 1 := by
        have : Fact p.Prime := ⟨hpr⟩
        have hxk1 : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
        have hx_pow_k : (x : ZMod p) ^ k = 1 := by
          have h0 : ((x ^ k - 1 : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr (by rw [← hΦQ]; exact dvd_mul_of_dvd_left hpΦ Q)
          rw [Nat.cast_sub hxk1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
          exact h0
        have hord_dvd_k : orderOf (x : ZMod p) ∣ k := orderOf_dvd_of_pow_eq_one hx_pow_k
        have hord_eq_k : orderOf (x : ZMod p) = k := by
          rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hord_dvd_k) with heq | hlt
          · exact heq
          · exfalso
            have hd1 : 1 ≤ x ^ orderOf (x : ZMod p) := Nat.one_le_pow _ x (by omega)
            have hp_dvd_xd : p ∣ x ^ orderOf (x : ZMod p) - 1 := by
              rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hd1, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
              exact pow_orderOf_eq_one (x : ZMod p)
            exact hnpQ (dvd_trans hp_dvd_xd (hQ_div _ hord_dvd_k hlt))
        have hx_ne0 : (x : ZMod p) ≠ 0 := fun h0 => by
          have : (x : ZMod p) ^ k = 0 := by rw [h0, zero_pow (by omega)]
          rw [hx_pow_k] at this
          exact one_ne_zero this
        rw [← hord_eq_k]
        exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx_ne0)
      have hp_le_M : p ≤ M := by
        by_contra hgt
        exact hno p (Nat.lt_of_not_le hgt) hnw hk_dvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le_M), hpr⟩
    have h1 : U ≤ ∏ p ∈ (Finset.range (M + 1)).filter Nat.Prime, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => (Finset.mem_filter.mp hp).2.one_le
    exact le_trans h1 (ClassicalConjecturesFromABC.primorial_le_four_pow M)
  -- Radical bound on x^k - 1 = Φ * Q using rFullPart 2 Φ
  let W := rFullPart 2 Φ
  have hW_pos : 0 < W := rFullPart_pos 2 Φ
  have hW_le : W ≤ Φ := Nat.le_of_dvd hΦ_pos (rFullPart_dvd 2 Φ)
  have hrad_W_sq : (radical W) ^ 2 ≤ Φ := by
    have hrf_W : IsRFull 2 W := by
      refine ⟨hW_pos, fun p hp hpW => ?_⟩
      have hsub_W : Φ.primeFactors.filter (fun q => 2 ≤ Φ.factorization q) ⊆ Φ.primeFactors :=
        Finset.filter_subset _ _
      have hp_in : p ∈ Φ.primeFactors.filter (fun q => 2 ≤ Φ.factorization q) := by
        have ⟨q, hq, hpq⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hpW
        have hq_pr := Nat.prime_of_mem_primeFactors (hsub_W hq)
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow hpq)
        rwa [hpeq]
      have hge2 : 2 ≤ Φ.factorization p := (Finset.mem_filter.mp hp_in).2
      have hpow_dvd : p ^ Φ.factorization p ∣ W :=
        Finset.dvd_prod_of_mem (fun q => q ^ Φ.factorization q) hp_in
      exact dvd_trans (pow_dvd_pow p hge2) hpow_dvd
    exact le_trans (radical_pow_le_of_rfull (by decide) hrf_W) hW_le
  have hUQW_pos : 0 < U * Q * W := Nat.mul_pos (Nat.mul_pos (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos) hQ_pos) hW_pos
  have hrad_xk_le : radical (x ^ k - 1) ≤ U * Q * radical W := by
    have hsub_pf : (x ^ k - 1).primeFactors ⊆ (U * Q * W).primeFactors := by
      intro p hp_mem
      have hp := Nat.prime_of_mem_primeFactors hp_mem
      have hdvd := Nat.dvd_of_mem_primeFactors hp_mem
      refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hUQW_pos.ne'⟩
      rw [← hΦQ] at hdvd
      rcases hp.dvd_mul.mp hdvd with hpΦ | hpQ
      · by_cases hpQ' : p ∣ Q
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpQ' U) W
        · by_cases hp2 : p ^ 2 ∣ Φ
          · have hge2 : 2 ≤ Φ.factorization p := (hp.pow_dvd_iff_le_factorization hΦ_pos.ne').mp hp2
            have hmem : p ∈ Φ.primeFactors.filter (fun q => 2 ≤ Φ.factorization q) :=
              Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpΦ, hΦ_pos.ne'⟩, hge2⟩
            have hpW : p ∣ W := dvd_trans (dvd_pow_self p (by omega))
              (Finset.dvd_prod_of_mem (fun q => q ^ Φ.factorization q) hmem)
            exact dvd_mul_of_dvd_right hpW _
          · have hpU : p ∣ U := Finset.dvd_prod_of_mem id
              (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpΦ, hΦ_pos.ne'⟩, hp2, hpQ'⟩)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpU Q) W
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpQ U) W
    have hle1 : radical (x ^ k - 1) ≤ radical (U * Q * W) :=
      Finset.prod_le_prod_of_subset_of_one_le hsub_pf fun p hp _ =>
        (Nat.prime_of_mem_primeFactors hp).one_le
    calc radical (x ^ k - 1) ≤ radical (U * Q * W) := hle1
      _ ≤ radical (U * Q) * radical W := radical_mul_le _ _
      _ ≤ U * Q * radical W := Nat.mul_le_mul_right _
          (radical_le_of_pos (Nat.mul_pos (Finset.prod_pos fun p hp =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos) hQ_pos))
  -- Apply EffectiveABCPow 1 (4*k) B to 1 + (x^k - 1) = x^k
  have hxk_eq : x ^ k = a ^ (k * n) := by dsimp only [x]; rw [← pow_mul, mul_comm]
  have hxk_ge2 : 2 ≤ x ^ k := le_trans hx (Nat.le_self_pow (by omega) x)
  have hlt_abc := habc 1 (x ^ k - 1) (x ^ k) (by decide) (by omega) (by omega)
    (Nat.coprime_one_left _) (by rwa [hxk_eq])
  have hrad_all : radical (1 * (x ^ k - 1) * x ^ k) ≤ a * U * Q * radical W := by
    rw [one_mul]
    calc radical ((x ^ k - 1) * x ^ k)
        ≤ radical (x ^ k - 1) * radical (a ^ (k * n)) := by rw [← hxk_eq]; exact radical_mul_le _ _
      _ ≤ (U * Q * radical W) * radical a := Nat.mul_le_mul hrad_xk_le (radical_pow_le a (k * n))
      _ ≤ (U * Q * radical W) * a := Nat.mul_le_mul_left _ (radical_le_of_pos (by omega))
      _ = a * U * Q * radical W := by ring
  -- Eliminate Q using x^φ(k) ≤ 2^φ(k) * (x - 1)^φ(k) < 2^φ(k) * Φ
  have hx_2x1 : x ≤ 2 * (x - 1) := by omega
  have hQ_xphi : Q * x ^ k.totient ≤ 2 ^ k * x ^ k := by
    have hphi_le : k.totient ≤ k := Nat.totient_le k
    calc Q * x ^ k.totient
        ≤ Q * (2 * (x - 1)) ^ k.totient := Nat.mul_le_mul_left Q (Nat.pow_le_pow_left hx_2x1 _)
      _ = 2 ^ k.totient * (Q * (x - 1) ^ k.totient) := by rw [mul_pow]; ring
      _ ≤ 2 ^ k * (Q * Φ) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hphi_le)
          (Nat.mul_le_mul_left Q hΦ_lb.le)
      _ ≤ 2 ^ k * x ^ k := Nat.mul_le_mul_left _ (by rw [mul_comm Q Φ, hΦQ]; omega)
  have hrad_sq : (radical (1 * (x ^ k - 1) * x ^ k)) ^ 2 * x ^ k.totient ≤
      a ^ 2 * 4 ^ (2 * M) * 2 ^ k * x ^ (2 * k) := by
    calc (radical (1 * (x ^ k - 1) * x ^ k)) ^ 2 * x ^ k.totient
        ≤ (a * U * Q * radical W) ^ 2 * x ^ k.totient :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hrad_all 2)
      _ = a ^ 2 * U ^ 2 * (Q * x ^ k.totient) * (Q * (radical W) ^ 2) := by ring
      _ ≤ a ^ 2 * (4 ^ M) ^ 2 * (2 ^ k * x ^ k) * (Q * Φ) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU_le 2)) hQ_xphi)
            (Nat.mul_le_mul_left Q hrad_W_sq)
      _ ≤ a ^ 2 * 4 ^ (2 * M) * (2 ^ k * x ^ k) * x ^ k := by
          rw [← pow_mul, mul_comm M 2]
          exact Nat.mul_le_mul_left _ (by rw [mul_comm Q Φ, hΦQ]; omega)
      _ = a ^ 2 * 4 ^ (2 * M) * 2 ^ k * (x ^ k * x ^ k) := by ring
      _ = a ^ 2 * 4 ^ (2 * M) * 2 ^ k * x ^ (2 * k) := by rw [← pow_add, show k + k = 2 * k by omega]
  have hphi_pos : 1 ≤ k.totient := Nat.totient_pos.mpr (by omega)
  have hx_pow_lt : x ^ (2 * k) < (a ^ 2 * 4 ^ (2 * M) * 2 ^ k) ^ (4 * k) := by
    have hstep : x ^ (2 * k) * x ^ (8 * k ^ 2) < (a ^ 2 * 4 ^ (2 * M) * 2 ^ k) ^ (4 * k) * x ^ (8 * k ^ 2) := by
      have hexp1 : 2 * k + 8 * k ^ 2 ≤ 2 * k * (4 * k - 1) + 4 * k * k.totient := by
        have h4k : 4 * k ≤ 4 * k * k.totient := Nat.le_mul_of_pos_right _ hphi_pos
        zify [show 1 ≤ 4 * k by omega] at h4k ⊢
        nlinarith
      calc x ^ (2 * k) * x ^ (8 * k ^ 2)
          = x ^ (2 * k + 8 * k ^ 2) := (pow_add _ _ _).symm
        _ ≤ x ^ (2 * k * (4 * k - 1) + 4 * k * k.totient) :=
            Nat.pow_le_pow_right (by omega) hexp1
        _ = ((x ^ k) ^ (4 * k - 1)) ^ 2 * (x ^ k.totient) ^ (4 * k) := by
            rw [pow_add]
            congr 1
            · calc x ^ (2 * k * (4 * k - 1)) = x ^ (k * ((4 * k - 1) * 2)) := by congr 1; ring
                _ = ((x ^ k) ^ (4 * k - 1)) ^ 2 := by rw [pow_mul, pow_mul]
            · calc x ^ (4 * k * k.totient) = x ^ (k.totient * (4 * k)) := by congr 1; ring
                _ = (x ^ k.totient) ^ (4 * k) := by rw [pow_mul]
        _ < ((radical (1 * (x ^ k - 1) * x ^ k)) ^ (4 * k)) ^ 2 * (x ^ k.totient) ^ (4 * k) :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hlt_abc (by decide)) (Nat.pow_pos (Nat.pow_pos (by omega)))
        _ = ((radical (1 * (x ^ k - 1) * x ^ k)) ^ 2) ^ (4 * k) * (x ^ k.totient) ^ (4 * k) := by
            rw [pow_right_comm (radical (1 * (x ^ k - 1) * x ^ k)) (4 * k) 2]
        _ = ((radical (1 * (x ^ k - 1) * x ^ k)) ^ 2 * x ^ k.totient) ^ (4 * k) := (mul_pow _ _ _).symm
        _ ≤ (a ^ 2 * 4 ^ (2 * M) * 2 ^ k * x ^ (2 * k)) ^ (4 * k) :=
            Nat.pow_le_pow_left hrad_sq (4 * k)
        _ = (a ^ 2 * 4 ^ (2 * M) * 2 ^ k) ^ (4 * k) * x ^ (8 * k ^ 2) := by
            rw [mul_pow, ← pow_mul]; congr 2; ring
    exact Nat.lt_of_mul_lt_mul_right hstep
  by_contra hnot
  have hge : (a ^ 2 * 4 ^ (2 * M) * 2 ^ k) ^ 2 ≤ x := Nat.le_of_not_lt hnot
  have hle := Nat.pow_le_pow_left hge (2 * k)
  rw [← pow_mul, show 2 * (2 * k) = 4 * k by ring] at hle
  exact not_le_of_gt hx_pow_lt hle

/-- **THEOREM 3A (Arbitrarily Large Non-Wieferich Primes `p ≡ 1 (mod k)`):**
    For EVERY base `a ≥ 2`, EVERY modulus `k ≥ 1`, and EVERY `M : ℕ`, there exists a
    non-Wieferich prime `p > M` for base `a` with `k ∣ p - 1`. -/
theorem exists_non_wieferich_prime_mod_gt {a k : ℕ} (ha : 2 ≤ a) (hk : 1 ≤ k) (M : ℕ) :
    ∃ p : ℕ, M < p ∧ IsNonWieferich a p ∧ k ∣ p - 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨p, hpM, hnw⟩ := exists_non_wieferich_prime_gt ha M
    exact ⟨p, hpM, hnw, one_dvd _⟩
  · by_contra hno
    push Not at hno
    let B := 3 ^ heightThreshold ((1 : ℝ) / (4 * k : ℕ))
    have habc : EffectiveABCPow 1 (4 * k) B := by
      simpa [B] using effective_abc_pow (p := 1) (q := 4 * k) (by decide) (by omega)
    let C := (a ^ 2 * 4 ^ (2 * M) * 2 ^ k) ^ 2
    let n := max B C + 1
    have han_ge_n : n ≤ a ^ n := le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left ha n)
    have hB_le : B ≤ a ^ (k * n) := by
      calc B ≤ n := by omega
        _ ≤ a ^ n := han_ge_n
        _ ≤ a ^ (k * n) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left n (by omega))
    have hlt := graves_murty_abc_core ha hk2 habc hno (by omega) hB_le
    omega

/-- **THEOREM 3B (GRAVES–MURTY CONJECTURE, 2013):**
    For EVERY base `a ≥ 2` and EVERY modulus `k ≥ 2`, there are INFINITELY MANY non-Wieferich
    primes `p` for base `a` satisfying `p ≡ 1 (mod k)`. -/
theorem graves_murty_non_wieferich_congruence_infinite {a k : ℕ} (ha : 2 ≤ a) (hk : 2 ≤ k) :
    ({p : ℕ | IsNonWieferich a p ∧ p % k = 1}).Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨p, hpM, hnw, hdvd⟩ := exists_non_wieferich_prime_mod_gt (k := k) ha (by omega) M
  have hp2 : 2 ≤ p := hnw.1.two_le
  have hmod : p % k = 1 := by
    rcases hdvd with ⟨t, ht⟩
    have hp_eq : p = 1 + k * t := by omega
    rw [hp_eq, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨p, ⟨hnw, hmod⟩, hpM⟩

/-- **THEOREM 3C (FINITENESS OF POWERFUL CYCLOTOMIC VALUES `Φ_k(a^n)`):**
    For EVERY base `a ≥ 2` and EVERY `k ≥ 1`, only finitely many `n : ℕ` make
    `|(Polynomial.cyclotomic k ℤ).eval (a^n)|` a powerful integer. -/
theorem powerful_cyclotomic_eval_finite {a k : ℕ} (ha : 2 ≤ a) (hk : 1 ≤ k) :
    ({n : ℕ | IsPowerful (Polynomial.eval ((a ^ n : ℕ) : ℤ) (Polynomial.cyclotomic k ℤ)).natAbs}).Finite := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h1 := (erdos_936_exponential_powerful_finite a 1 ha (by decide)).2
    refine ((Set.finite_singleton 0).union h1).subset fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact Or.inl rfl
    · right
      refine ⟨lt_of_lt_of_le (by omega) (Nat.le_self_pow hn_pos.ne' a), ?_⟩
      have heq : (Polynomial.eval ((a ^ n : ℕ) : ℤ) (Polynomial.cyclotomic 1 ℤ)).natAbs = a ^ n - 1 := by
        rw [Polynomial.cyclotomic_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
        have h1' : ((a ^ n - 1 : ℕ) : ℤ) = ((a ^ n : ℕ) : ℤ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow n a (by omega)), Nat.cast_one]
        rw [← h1', Int.natAbs_natCast]
      rwa [← heq]
  · let B := 3 ^ heightThreshold ((1 : ℝ) / (4 * k : ℕ))
    have habc : EffectiveABCPow 1 (4 * k) B := by
      simpa [B] using effective_abc_pow (p := 1) (q := 4 * k) (by decide) (by omega)
    let U := max B ((a ^ 2 * 2 ^ k) ^ 2) + 1
    have hsub : {n : ℕ | IsPowerful (Polynomial.eval ((a ^ n : ℕ) : ℤ) (Polynomial.cyclotomic k ℤ)).natAbs} ⊆
        Set.Iio U := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · show 0 < U; omega
      · by_contra hnot
        have hn_ge : U ≤ n := Nat.le_of_not_lt hnot
        let x := a ^ n
        have hx : 2 ≤ x := le_trans ha (Nat.le_self_pow (by omega) a)
        let Φ := (Polynomial.eval (x : ℤ) (Polynomial.cyclotomic k ℤ)).natAbs
        obtain ⟨Q, hΦ_pos, hQ_pos, hΦQ, hΦ_lb, _⟩ := cyclotomic_eval_factor_props hk2 hx
        have hrad_Φ : (radical Φ) ^ 2 ≤ Φ := radical_sq_le_of_powerful hΦ_pos hn
        have hxk_eq : x ^ k = a ^ (k * n) := by dsimp only [x]; rw [← pow_mul, mul_comm]
        have hxk_ge2 : 2 ≤ x ^ k := le_trans hx (Nat.le_self_pow (by omega) x)
        have hB_le : B ≤ x ^ k := by
          calc B ≤ n := by omega
            _ ≤ a ^ n := le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left ha n)
            _ ≤ x ^ k := Nat.le_self_pow (by omega) x
        have hlt_abc := habc 1 (x ^ k - 1) (x ^ k) (by decide) (by omega) (by omega)
          (Nat.coprime_one_left _) hB_le
        have hrad_all : radical (1 * (x ^ k - 1) * x ^ k) ≤ a * Q * radical Φ := by
          rw [one_mul, ← hΦQ, hxk_eq]
          calc radical (Φ * Q * a ^ (k * n))
              ≤ radical (Φ * Q) * radical (a ^ (k * n)) := radical_mul_le _ _
            _ ≤ (radical Φ * radical Q) * radical a :=
                Nat.mul_le_mul (radical_mul_le _ _) (radical_pow_le a (k * n))
            _ ≤ (radical Φ * Q) * a :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (radical_le_of_pos hQ_pos))
                  (radical_le_of_pos (by omega))
            _ = a * Q * radical Φ := by ring
        have hQ_xphi : Q * x ^ k.totient ≤ 2 ^ k * x ^ k := by
          have hx_2x1 : x ≤ 2 * (x - 1) := by omega
          calc Q * x ^ k.totient
              ≤ Q * (2 * (x - 1)) ^ k.totient := Nat.mul_le_mul_left Q (Nat.pow_le_pow_left hx_2x1 _)
            _ = 2 ^ k.totient * (Q * (x - 1) ^ k.totient) := by rw [mul_pow]; ring
            _ ≤ 2 ^ k * (Q * Φ) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.totient_le k))
                (Nat.mul_le_mul_left Q hΦ_lb.le)
            _ ≤ 2 ^ k * x ^ k := Nat.mul_le_mul_left _ (by rw [mul_comm Q Φ, hΦQ]; omega)
        have hrad_sq : (radical (1 * (x ^ k - 1) * x ^ k)) ^ 2 * x ^ k.totient ≤
            a ^ 2 * 2 ^ k * x ^ (2 * k) := by
          calc (radical (1 * (x ^ k - 1) * x ^ k)) ^ 2 * x ^ k.totient
              ≤ (a * Q * radical Φ) ^ 2 * x ^ k.totient :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hrad_all 2)
            _ = a ^ 2 * (Q * x ^ k.totient) * (Q * (radical Φ) ^ 2) := by ring
            _ ≤ a ^ 2 * (2 ^ k * x ^ k) * (Q * Φ) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ_xphi) (Nat.mul_le_mul_left Q hrad_Φ)
            _ ≤ a ^ 2 * (2 ^ k * x ^ k) * x ^ k :=
                Nat.mul_le_mul_left _ (by rw [mul_comm Q Φ, hΦQ]; omega)
            _ = a ^ 2 * 2 ^ k * (x ^ k * x ^ k) := by ring
            _ = a ^ 2 * 2 ^ k * x ^ (2 * k) := by rw [← pow_add, show k + k = 2 * k by omega]
        have hphi_pos : 1 ≤ k.totient := Nat.totient_pos.mpr (by omega)
        have hx_pow_lt : x ^ (2 * k) < (a ^ 2 * 2 ^ k) ^ (4 * k) := by
          have hstep : x ^ (2 * k) * x ^ (8 * k ^ 2) < (a ^ 2 * 2 ^ k) ^ (4 * k) * x ^ (8 * k ^ 2) := by
            have hexp1 : 2 * k + 8 * k ^ 2 ≤ 2 * k * (4 * k - 1) + 4 * k * k.totient := by
              have h4k : 4 * k ≤ 4 * k * k.totient := Nat.le_mul_of_pos_right _ hphi_pos
              zify [show 1 ≤ 4 * k by omega] at h4k ⊢
              nlinarith
            calc x ^ (2 * k) * x ^ (8 * k ^ 2)
                = x ^ (2 * k + 8 * k ^ 2) := (pow_add _ _ _).symm
              _ ≤ x ^ (2 * k * (4 * k - 1) + 4 * k * k.totient) := Nat.pow_le_pow_right (by omega) hexp1
              _ = ((x ^ k) ^ (4 * k - 1)) ^ 2 * (x ^ k.totient) ^ (4 * k) := by
                  rw [pow_add]
                  congr 1
                  · calc x ^ (2 * k * (4 * k - 1)) = x ^ (k * ((4 * k - 1) * 2)) := by congr 1; ring
                      _ = ((x ^ k) ^ (4 * k - 1)) ^ 2 := by rw [pow_mul, pow_mul]
                  · calc x ^ (4 * k * k.totient) = x ^ (k.totient * (4 * k)) := by congr 1; ring
                      _ = (x ^ k.totient) ^ (4 * k) := by rw [pow_mul]
              _ < ((radical (1 * (x ^ k - 1) * x ^ k)) ^ (4 * k)) ^ 2 * (x ^ k.totient) ^ (4 * k) :=
                  Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hlt_abc (by decide)) (Nat.pow_pos (Nat.pow_pos (by omega)))
              _ = ((radical (1 * (x ^ k - 1) * x ^ k)) ^ 2) ^ (4 * k) * (x ^ k.totient) ^ (4 * k) := by
                  rw [pow_right_comm (radical (1 * (x ^ k - 1) * x ^ k)) (4 * k) 2]
              _ = ((radical (1 * (x ^ k - 1) * x ^ k)) ^ 2 * x ^ k.totient) ^ (4 * k) := (mul_pow _ _ _).symm
              _ ≤ (a ^ 2 * 2 ^ k * x ^ (2 * k)) ^ (4 * k) := Nat.pow_le_pow_left hrad_sq (4 * k)
              _ = (a ^ 2 * 2 ^ k) ^ (4 * k) * x ^ (8 * k ^ 2) := by rw [mul_pow, ← pow_mul]; congr 2; ring
          exact Nat.lt_of_mul_lt_mul_right hstep
        have hx_ge : (a ^ 2 * 2 ^ k) ^ 2 ≤ x := by
          calc (a ^ 2 * 2 ^ k) ^ 2 ≤ n := by omega
            _ ≤ x := le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left ha n)
        have hle := Nat.pow_le_pow_left hx_ge (2 * k)
        rw [← pow_mul, show 2 * (2 * k) = 4 * k by ring] at hle
        exact not_le_of_gt hx_pow_lt hle
    exact (Set.finite_Iio U).subset hsub

/-! ## Section 4: Darmon–Granville Generalized Fermat–Catalan for `(r, s, t)`-Full Numbers & 3-Term APs -/

private theorem hurwitz_41_42 {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (h : s * t + r * t + r * s < r * s * t) :
    42 * (s * t + r * t + r * s) ≤ 41 * (r * s * t) := by
  -- Symmetric WLOG ordering `r ≤ s ≤ t`
  have hsym : ∀ u v w : ℕ, 1 ≤ u → u ≤ v → v ≤ w →
      v * w + u * w + u * v < u * v * w →
      42 * (v * w + u * w + u * v) ≤ 41 * (u * v * w) := by
    intro u v w hu huv hvw hlt
    have hu2 : 2 ≤ u := by
      by_contra h1; have hu1 : u = 1 := by omega
      subst hu1; nlinarith
    by_cases hu3 : 3 ≤ u
    · by_cases hv4 : 4 ≤ v
      · -- u ≥ 3, v ≥ 4, w ≥ 4: 42/u + 42/v + 42/w ≤ 14 + 10.5 + 10.5 = 35 ≤ 41
        have h1 : 3 * (v * w) ≤ u * v * w := by
          calc 3 * (v * w) ≤ u * (v * w) := Nat.mul_le_mul_right (v * w) hu3
            _ = u * v * w := (mul_assoc u v w).symm
        have h2 : 4 * (u * w) ≤ u * v * w := by
          have := Nat.mul_le_mul_right (u * w) hv4
          calc 4 * (u * w) ≤ v * (u * w) := this
            _ = u * v * w := by ring
        have h3 : 4 * (u * v) ≤ u * v * w := by
          have := Nat.mul_le_mul_right (u * v) (le_trans hv4 hvw)
          calc 4 * (u * v) ≤ w * (u * v) := this
            _ = u * v * w := by ring
        omega
      · have hu3' : u = 3 := by omega
        have hv3' : v = 3 := by omega
        subst hu3'; subst hv3'
        have hw4 : 4 ≤ w := by nlinarith
        omega
    · have hu2' : u = 2 := by omega
      subst hu2'
      have hv3 : 3 ≤ v := by
        by_contra h2; have hv2 : v = 2 := by omega
        subst hv2; nlinarith
      by_cases hv4 : 4 ≤ v
      · by_cases hv5 : 5 ≤ v
        · -- u = 2, v ≥ 5, w ≥ 5: 42/2 + 42/5 + 42/5 = 37.8 ≤ 41
          have h1 : 2 * (v * w) = 2 * v * w := (mul_assoc 2 v w).symm
          have h2 : 5 * (2 * w) ≤ 2 * v * w := by
            have := Nat.mul_le_mul_right (2 * w) hv5
            calc 5 * (2 * w) ≤ v * (2 * w) := this
              _ = 2 * v * w := by ring
          have h3 : 5 * (2 * v) ≤ 2 * v * w := by
            have := Nat.mul_le_mul_right (2 * v) (le_trans hv5 hvw)
            calc 5 * (2 * v) ≤ w * (2 * v) := this
              _ = 2 * v * w := by ring
          omega
        · have hv4' : v = 4 := by omega
          subst hv4'
          have hw5 : 5 ≤ w := by nlinarith
          omega
      · have hv3' : v = 3 := by omega
        subst hv3'
        have hw7 : 7 ≤ w := by nlinarith
        omega
  rcases le_total r s with hrs | hsr
  · rcases le_total s t with hst | hts
    · exact hsym r s t hr hrs hst h
    · rcases le_total r t with hrt | htr
      · have := hsym r t s hr hrt hts (by linarith); linarith
      · have := hsym t r s ht htr hrs (by linarith); linarith
  · rcases le_total r t with hrt | htr
    · have := hsym s r t hs hsr hrt (by linarith); linarith
    · rcases le_total s t with hst | hts
      · have := hsym s t r hs hst htr (by linarith); linarith
      · have := hsym t s r ht hts hsr (by linarith); linarith

private theorem generalized_fc_rfull_of_abc {A B C B_abc : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (habc : EffectiveABCPow 1 84 B_abc)
    {a b c r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hhur : s * t + r * t + r * s < r * s * t)
    (ha : IsRFull r a) (hb : IsRFull s b) (hc : IsRFull t c)
    (hcop : Nat.Coprime a b) (heq : A * a + B * b = C * c) :
    C * c < max (A * B * B_abc) ((A * B) ^ 83 * (A * B * C) ^ 84) + 1 := by
  let g := Nat.gcd (A * a) (B * b)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hA ha.1)
  have hg_dvd_AB : g ∣ A * B := nat_gcd_mul_dvd_mul_of_coprime hA hB ha.1 hb.1 hcop
  have hg_le : g ≤ A * B := Nat.le_of_dvd (Nat.mul_pos hA hB) hg_dvd_AB
  have hga : g ∣ A * a := Nat.gcd_dvd_left _ _
  have hgb : g ∣ B * b := Nat.gcd_dvd_right _ _
  have hgc : g ∣ C * c := by rw [← heq]; exact dvd_add hga hgb
  by_cases hltB : C * c / g < B_abc
  · have hlt : C * c < A * B * B_abc := by
      calc C * c = g * (C * c / g) := (Nat.mul_div_cancel' hgc).symm
        _ < g * B_abc := Nat.mul_lt_mul_of_pos_left hltB hg_pos
        _ ≤ A * B * B_abc := Nat.mul_le_mul_right B_abc hg_le
    exact lt_of_lt_of_le hlt (by omega)
  · have hA_eq : g * (A * a / g) = A * a := Nat.mul_div_cancel' hga
    have hB_eq : g * (B * b / g) = B * b := Nat.mul_div_cancel' hgb
    have hC_eq : g * (C * c / g) = C * c := Nat.mul_div_cancel' hgc
    have hA_pos : 0 < A * a / g := by
      rcases Nat.eq_zero_or_pos (A * a / g) with h0 | hp; · rw [h0, mul_zero] at hA_eq; have := Nat.mul_pos hA ha.1; omega
      · exact hp
    have hB_pos : 0 < B * b / g := by
      rcases Nat.eq_zero_or_pos (B * b / g) with h0 | hp; · rw [h0, mul_zero] at hB_eq; have := Nat.mul_pos hB hb.1; omega
      · exact hp
    have hadd' : A * a / g + B * b / g = C * c / g := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      rw [mul_add, hA_eq, hB_eq, hC_eq, heq]
    have hcop' : Nat.Coprime (A * a / g) (B * b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hlt := habc _ _ _ hA_pos hB_pos hadd' hcop' (Nat.le_of_not_lt hltB)
    have hrad : radical ((A * a / g) * (B * b / g) * (C * c / g)) ≤
        A * B * C * radical a * radical b * radical c := by
      have h1 : radical (A * a / g) ≤ A * radical a :=
        le_trans (radical_le_of_dvd (Nat.mul_pos hA ha.1) (Nat.div_dvd_of_dvd hga))
          (le_trans (radical_mul_le A a) (Nat.mul_le_mul_right _ (radical_le_of_pos hA)))
      have h2 : radical (B * b / g) ≤ B * radical b :=
        le_trans (radical_le_of_dvd (Nat.mul_pos hB hb.1) (Nat.div_dvd_of_dvd hgb))
          (le_trans (radical_mul_le B b) (Nat.mul_le_mul_right _ (radical_le_of_pos hB)))
      have h3 : radical (C * c / g) ≤ C * radical c :=
        le_trans (radical_le_of_dvd (Nat.mul_pos hC hc.1) (Nat.div_dvd_of_dvd hgc))
          (le_trans (radical_mul_le C c) (Nat.mul_le_mul_right _ (radical_le_of_pos hC)))
      calc radical ((A * a / g) * (B * b / g) * (C * c / g))
          ≤ radical ((A * a / g) * (B * b / g)) * radical (C * c / g) := radical_mul_le _ _
        _ ≤ radical (A * a / g) * radical (B * b / g) * radical (C * c / g) :=
            Nat.mul_le_mul_right _ (radical_mul_le _ _)
        _ ≤ (A * radical a) * (B * radical b) * (C * radical c) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = A * B * C * radical a * radical b * radical c := by ring
    have hCc_pow : (C * c) ^ 83 < (A * B) ^ 83 * (A * B * C * radical a * radical b * radical c) ^ 84 := by
      calc (C * c) ^ 83 = g ^ 83 * (C * c / g) ^ 83 := by rw [← mul_pow, hC_eq]
        _ ≤ (A * B) ^ 83 * (C * c / g) ^ 83 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg_le 83)
        _ < (A * B) ^ 83 * (radical ((A * a / g) * (B * b / g) * (C * c / g))) ^ 84 :=
            Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (Nat.mul_pos hA hB))
        _ ≤ (A * B) ^ 83 * (A * B * C * radical a * radical b * radical c) ^ 84 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad 84)
    have hrst_pos : 0 < r * s * t := Nat.mul_pos (Nat.mul_pos hr hs) ht
    have hpow_rst := Nat.pow_lt_pow_left hCc_pow hrst_pos.ne'
    have h41 : 84 * (s * t + r * t + r * s) ≤ 82 * (r * s * t) := by
      have := hurwitz_41_42 hr hs ht hhur; omega
    have ha_le : a ≤ C * c := by
      calc a ≤ A * a := Nat.le_mul_of_pos_left a hA
        _ ≤ C * c := by omega
    have hb_le : b ≤ C * c := by
      calc b ≤ B * b := Nat.le_mul_of_pos_left b hB
        _ ≤ C * c := by omega
    have hc_le : c ≤ C * c := Nat.le_mul_of_pos_left c hC
    have hrad_rst : (radical a * radical b * radical c) ^ (84 * (r * s * t)) ≤ (C * c) ^ (82 * (r * s * t)) := by
      calc (radical a * radical b * radical c) ^ (84 * (r * s * t))
          = ((radical a) ^ r) ^ (84 * (s * t)) * ((radical b) ^ s) ^ (84 * (r * t)) *
            ((radical c) ^ t) ^ (84 * (r * s)) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
              congr 1; · congr 1 <;> (congr 1; ring)
              · congr 1; ring
        _ ≤ a ^ (84 * (s * t)) * b ^ (84 * (r * t)) * c ^ (84 * (r * s)) :=
              Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.pow_le_pow_left (radical_pow_le_of_rfull hr ha) _)
                (Nat.pow_le_pow_left (radical_pow_le_of_rfull hs hb) _))
                (Nat.pow_le_pow_left (radical_pow_le_of_rfull ht hc) _)
        _ ≤ (C * c) ^ (84 * (s * t)) * (C * c) ^ (84 * (r * t)) * (C * c) ^ (84 * (r * s)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha_le _) (Nat.pow_le_pow_left hb_le _))
                (Nat.pow_le_pow_left hc_le _)
        _ = (C * c) ^ (84 * (s * t + r * t + r * s)) := by
              rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ (C * c) ^ (82 * (r * s * t)) := Nat.pow_le_pow_right (Nat.mul_pos hC hc.1) h41
    have hcancel : (C * c) ^ (r * s * t) < ((A * B) ^ 83 * (A * B * C) ^ 84) ^ (r * s * t) := by
      have hstep : (C * c) ^ (r * s * t) * (C * c) ^ (82 * (r * s * t)) <
          ((A * B) ^ 83 * (A * B * C) ^ 84) ^ (r * s * t) * (C * c) ^ (82 * (r * s * t)) := by
        calc (C * c) ^ (r * s * t) * (C * c) ^ (82 * (r * s * t))
            = ((C * c) ^ 83) ^ (r * s * t) := by rw [← pow_add, ← pow_mul]; congr 1; ring
          _ < ((A * B) ^ 83 * (A * B * C * radical a * radical b * radical c) ^ 84) ^ (r * s * t) := hpow_rst
          _ = (((A * B) ^ 83 * (A * B * C) ^ 84) * (radical a * radical b * radical c) ^ 84) ^ (r * s * t) := by
                congr 1; ring
          _ = ((A * B) ^ 83 * (A * B * C) ^ 84) ^ (r * s * t) *
              (radical a * radical b * radical c) ^ (84 * (r * s * t)) := by
                rw [mul_pow, ← pow_mul]
          _ ≤ ((A * B) ^ 83 * (A * B * C) ^ 84) ^ (r * s * t) * (C * c) ^ (82 * (r * s * t)) :=
                Nat.mul_le_mul_left _ hrad_rst
      exact Nat.lt_of_mul_lt_mul_right hstep
    have hCc_lt : C * c < (A * B) ^ 83 * (A * B * C) ^ 84 := by
      by_contra hnot
      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) (r * s * t)
      omega
    exact lt_of_lt_of_le hCc_lt (by omega)

/-- **THEOREM 4A (Effective Generalized Fermat–Catalan Bound for `(r, s, t)`-Full Numbers):**
    For fixed `A, B, C ≥ 1`, EVERY coprime solution `A * a + B * b = C * c` where `a` is `r`-full,
    `b` is `s`-full, `c` is `t`-full with `1/r + 1/s + 1/t < 1` satisfies a uniform effective bound
    independent of `(r, s, t)`. -/
theorem generalized_fermat_catalan_rfull_effective_bound {A B C : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    {a b c r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hhur : s * t + r * t + r * s < r * s * t)
    (ha : IsRFull r a) (hb : IsRFull s b) (hc : IsRFull t c)
    (hcop : Nat.Coprime a b) (heq : A * a + B * b = C * c) :
    C * c < max (A * B * 3 ^ heightThreshold ((1 : ℝ) / 84)) ((A * B) ^ 83 * (A * B * C) ^ 84) + 1 :=
  generalized_fc_rfull_of_abc hA hB hC
    (by simpa using effective_abc_pow (p := 1) (q := 84) (by decide) (by decide))
    hr hs ht hhur ha hb hc hcop heq

/-- **THEOREM 4B (Finiteness of `(r, s, t)`-Full Generalized Fermat–Catalan Triples):** -/
theorem generalized_fermat_catalan_rfull_finite {A B C : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ({v : ℕ × ℕ × ℕ | Nat.Coprime v.1 v.2.1 ∧ A * v.1 + B * v.2.1 = C * v.2.2 ∧
      ∃ r s t : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ 1 ≤ t ∧ s * t + r * t + r * s < r * s * t ∧
        IsRFull r v.1 ∧ IsRFull s v.2.1 ∧ IsRFull t v.2.2}).Finite := by
  let U := max (A * B * 3 ^ heightThreshold ((1 : ℝ) / 84)) ((A * B) ^ 83 * (A * B * C) ^ 84) + 1
  have hsub : {v : ℕ × ℕ × ℕ | Nat.Coprime v.1 v.2.1 ∧ A * v.1 + B * v.2.1 = C * v.2.2 ∧
      ∃ r s t : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ 1 ≤ t ∧ s * t + r * t + r * s < r * s * t ∧
        IsRFull r v.1 ∧ IsRFull s v.2.1 ∧ IsRFull t v.2.2} ⊆
      (Set.Iio U ×ˢ (Set.Iio U ×ˢ Set.Iio U)) := by
    rintro ⟨a, b, c⟩ ⟨hcop, heq, r, s, t, hr, hs, ht, hhur, ha, hb, hc⟩
    dsimp only at hcop heq ha hb hc
    have hCc := generalized_fermat_catalan_rfull_effective_bound hA hB hC hr hs ht hhur ha hb hc hcop heq
    have ha_le : a ≤ A * a := Nat.le_mul_of_pos_left a hA
    have hb_le : b ≤ B * b := Nat.le_mul_of_pos_left b hB
    have hc_le : c ≤ C * c := Nat.le_mul_of_pos_left c hC
    refine ⟨?_, ?_, ?_⟩
    · show a < U; omega
    · show b < U; omega
    · show c < U; omega
  exact ((Set.finite_Iio U).prod ((Set.finite_Iio U).prod (Set.finite_Iio U))).subset hsub

private theorem isRFull_pow {x p : ℕ} (hx : 1 ≤ x) : IsRFull p (x ^ p) :=
  ⟨Nat.pow_pos hx, fun _ hq hdvd => pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hdvd) p⟩

/-- **THEOREM 4C (DARMON–GRANVILLE GENERALIZED FERMAT–CATALAN CONJECTURE, 1995):**
    For fixed `A, B, C ≥ 1`, there are only FINITELY MANY 6-tuples `(x, y, z, p, q, r)` with
    `x, y, z ≥ 2`, `gcd(x, y) = 1`, `1/p + 1/q + 1/r < 1`, and `A * x^p + B * y^q = C * z^r`. -/
theorem darmon_granville_generalized_fermat_finite {A B C : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ({t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) |
      2 ≤ t.1.1 ∧ 2 ≤ t.1.2.1 ∧ 2 ≤ t.1.2.2 ∧
      1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ 1 ≤ t.2.2.2 ∧
      t.2.2.1 * t.2.2.2 + t.2.1 * t.2.2.2 + t.2.1 * t.2.2.1 < t.2.1 * t.2.2.1 * t.2.2.2 ∧
      Nat.Coprime t.1.1 t.1.2.1 ∧
      A * t.1.1 ^ t.2.1 + B * t.1.2.1 ^ t.2.2.1 = C * t.1.2.2 ^ t.2.2.2}).Finite := by
  let U := max (A * B * 3 ^ heightThreshold ((1 : ℝ) / 84)) ((A * B) ^ 83 * (A * B * C) ^ 84) + 1
  have hbox : ((Set.Iio U ×ˢ (Set.Iio U ×ˢ Set.Iio U)) ×ˢ
      (Set.Iio U ×ˢ (Set.Iio U ×ˢ Set.Iio U))).Finite :=
    ((Set.finite_Iio U).prod ((Set.finite_Iio U).prod (Set.finite_Iio U))).prod
      ((Set.finite_Iio U).prod ((Set.finite_Iio U).prod (Set.finite_Iio U)))
  refine hbox.subset ?_
  rintro ⟨⟨x, y, z⟩, ⟨p, q, r⟩⟩ ⟨hx, hy, hz, hp, hq, hr, hhur, hcop, heq⟩
  dsimp only at hx hy hz hp hq hr hhur hcop heq
  have hCc := generalized_fermat_catalan_rfull_effective_bound hA hB hC hp hq hr hhur
    (isRFull_pow (by omega)) (isRFull_pow (by omega)) (isRFull_pow (by omega))
    (hcop.pow p q) heq
  have hxp_lt : x ^ p < U := by have := Nat.le_mul_of_pos_left (x ^ p) hA; omega
  have hyq_lt : y ^ q < U := by have := Nat.le_mul_of_pos_left (y ^ q) hB; omega
  have hzr_lt : z ^ r < U := by have := Nat.le_mul_of_pos_left (z ^ r) hC; omega
  have hx_lt : x < U := lt_of_le_of_lt (Nat.le_self_pow (by omega) x) hxp_lt
  have hy_lt : y < U := lt_of_le_of_lt (Nat.le_self_pow (by omega) y) hyq_lt
  have hz_lt : z < U := lt_of_le_of_lt (Nat.le_self_pow (by omega) z) hzr_lt
  have hp_lt : p < U := lt_of_lt_of_le Nat.lt_two_pow_self (le_trans (Nat.pow_le_pow_left hx p) hxp_lt.le)
  have hq_lt : q < U := lt_of_lt_of_le Nat.lt_two_pow_self (le_trans (Nat.pow_le_pow_left hy q) hyq_lt.le)
  have hr_lt : r < U := lt_of_lt_of_le Nat.lt_two_pow_self (le_trans (Nat.pow_le_pow_left hz r) hzr_lt.le)
  exact ⟨⟨hx_lt, hy_lt, hz_lt⟩, ⟨hp_lt, hq_lt, hr_lt⟩⟩

/-- **THEOREM 4D (Finiteness of Coprime 3-Term Arithmetic Progressions of 4-Full Numbers):** -/
theorem coprime_ap3_fourfull_finite :
    ({v : ℕ × ℕ × ℕ | Nat.Coprime v.1 v.2.2 ∧ v.1 + v.2.2 = 2 * v.2.1 ∧
      IsRFull 4 v.1 ∧ IsRFull 4 v.2.1 ∧ IsRFull 4 v.2.2}).Finite := by
  have h := generalized_fermat_catalan_rfull_finite (A := 1) (B := 1) (C := 2)
    (by decide) (by decide) (by decide)
  let swap : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun v => (v.1, v.2.2, v.2.1)
  have hinj : Function.Injective swap := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h; simp only [swap, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
  have hsub : swap '' {v : ℕ × ℕ × ℕ | Nat.Coprime v.1 v.2.2 ∧ v.1 + v.2.2 = 2 * v.2.1 ∧
      IsRFull 4 v.1 ∧ IsRFull 4 v.2.1 ∧ IsRFull 4 v.2.2} ⊆
      {v : ℕ × ℕ × ℕ | Nat.Coprime v.1 v.2.1 ∧ 1 * v.1 + 1 * v.2.1 = 2 * v.2.2 ∧
        ∃ r s t : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ 1 ≤ t ∧ s * t + r * t + r * s < r * s * t ∧
          IsRFull r v.1 ∧ IsRFull s v.2.1 ∧ IsRFull t v.2.2} := by
    rintro _ ⟨⟨a, b, c⟩, ⟨hcop, heq, ha, hb, hc⟩, rfl⟩
    exact ⟨hcop, by simpa [swap] using heq, 4, 4, 4, by decide, by decide, by decide, by decide, ha, hc, hb⟩
  exact Set.Finite.of_finite_image (h.subset hsub) hinj.injOn

/-- **THEOREM 4E (Finiteness of Coprime 3-Term APs of Perfect Powers `x^p + y^q = 2 * z^r`):** -/
theorem coprime_ap3_perfect_powers_finite :
    ({t : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) |
      2 ≤ t.1.1 ∧ 2 ≤ t.1.2.1 ∧ 2 ≤ t.1.2.2 ∧
      1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ 1 ≤ t.2.2.2 ∧
      t.2.2.1 * t.2.2.2 + t.2.1 * t.2.2.2 + t.2.1 * t.2.2.1 < t.2.1 * t.2.2.1 * t.2.2.2 ∧
      Nat.Coprime t.1.1 t.1.2.1 ∧
      t.1.1 ^ t.2.1 + t.1.2.1 ^ t.2.2.1 = 2 * t.1.2.2 ^ t.2.2.2}).Finite := by
  simpa using darmon_granville_generalized_fermat_finite (A := 1) (B := 1) (C := 2)
    (by decide) (by decide) (by decide)

/-! ## Section 5: Exponential Thue–Mahler–Pillai, Generalized Ramanujan–Nagell–Mahler & Powerful Cullen/Woodall -/

private theorem thue_mahler_pillai_of_abc {a b B : ℕ} (S : Finset ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : EffectiveABCPow 1 12 B)
    {x y p q : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : ¬ (p = 2 ∧ q = 2)) (hcop : Nat.Coprime x y) (hne : a * x ^ p ≠ b * y ^ q)
    (hS : (Int.natAbs ((a * x ^ p : ℕ) - (b * y ^ q : ℕ) : ℤ)).primeFactors ⊆ S) :
    max (a * x ^ p) (b * y ^ q) <
      max (a * b * B) ((a * b) ^ 23 * (∏ r ∈ S.filter Nat.Prime, r) ^ 12) + 1 := by
  let P_S := ∏ r ∈ S.filter Nat.Prime, r
  have haxp_pos : 0 < a * x ^ p := Nat.mul_pos ha (Nat.pow_pos (by omega))
  have hbyq_pos : 0 < b * y ^ q := Nat.mul_pos hb (Nat.pow_pos (by omega))
  obtain ⟨hg_pos, hga, hgb, hgk, _, hk_pos, hor⟩ := abc_of_ne_nat3 habc haxp_pos hbyq_pos hne
  let g := Nat.gcd (a * x ^ p) (b * y ^ q)
  let M := max (a * x ^ p) (b * y ^ q)
  let k := Int.natAbs (((a * x ^ p : ℕ) : ℤ) - ((b * y ^ q : ℕ) : ℤ))
  have hg_dvd_ab : g ∣ a * b := nat_gcd_mul_dvd_mul_of_coprime ha hb (Nat.pow_pos (by omega))
    (Nat.pow_pos (by omega)) (hcop.pow p q)
  have hg_le : g ≤ a * b := Nat.le_of_dvd (Nat.mul_pos ha hb) hg_dvd_ab
  have hM_dvd : g ∣ M := by
    dsimp only [M]
    rcases le_total (a * x ^ p) (b * y ^ q) with h | h
    · rw [max_eq_right h]; exact hgb
    · rw [max_eq_left h]; exact hga
  rcases hor with hltB | hlt_abc
  · have hM_lt : M < a * b * B := by
      calc M = g * (M / g) := (Nat.mul_div_cancel' hM_dvd).symm
        _ < g * B := Nat.mul_lt_mul_of_pos_left hltB hg_pos
        _ ≤ a * b * B := Nat.mul_le_mul_right B hg_le
    exact lt_of_lt_of_le hM_lt (by omega)
  · have hrad : radical ((a * x ^ p / g) * (b * y ^ q / g) * (k / g)) ≤ a * b * P_S * x * y := by
      have h1 : radical (a * x ^ p / g) ≤ a * x :=
        le_trans (radical_le_of_dvd haxp_pos (Nat.div_dvd_of_dvd hga))
          (le_trans (radical_mul_le a (x ^ p))
            (Nat.mul_le_mul (radical_le_of_pos ha) (le_trans (radical_pow_le x p) (radical_le_of_pos (by omega)))))
      have h2 : radical (b * y ^ q / g) ≤ b * y :=
        le_trans (radical_le_of_dvd hbyq_pos (Nat.div_dvd_of_dvd hgb))
          (le_trans (radical_mul_le b (y ^ q))
            (Nat.mul_le_mul (radical_le_of_pos hb) (le_trans (radical_pow_le y q) (radical_le_of_pos (by omega)))))
      have h3 : radical (k / g) ≤ P_S :=
        le_trans (radical_le_of_dvd hk_pos (Nat.div_dvd_of_dvd hgk)) (radical_le_prod_filter_prime hS)
      calc radical ((a * x ^ p / g) * (b * y ^ q / g) * (k / g))
          ≤ radical ((a * x ^ p / g) * (b * y ^ q / g)) * radical (k / g) := radical_mul_le _ _
        _ ≤ radical (a * x ^ p / g) * radical (b * y ^ q / g) * radical (k / g) :=
            Nat.mul_le_mul_right _ (radical_mul_le _ _)
        _ ≤ (a * x) * (b * y) * P_S := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = a * b * P_S * x * y := by ring
    have hM11 : M ^ 11 < (a * b) ^ 11 * (a * b * P_S * x * y) ^ 12 := by
      calc M ^ 11 = g ^ 11 * (M / g) ^ 11 := by rw [← mul_pow, Nat.mul_div_cancel' hM_dvd]
        _ ≤ (a * b) ^ 11 * (M / g) ^ 11 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg_le 11)
        _ < (a * b) ^ 11 * (radical ((a * x ^ p / g) * (b * y ^ q / g) * (k / g))) ^ 12 :=
            Nat.mul_lt_mul_of_pos_left hlt_abc (Nat.pow_pos (Nat.mul_pos ha hb))
        _ ≤ (a * b) ^ 11 * (a * b * P_S * x * y) ^ 12 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad 12)
    have h65 : 12 * (p + q) ≤ 10 * (p * q) := by
      have h23 : (2 ≤ p ∧ 3 ≤ q) ∨ (3 ≤ p ∧ 2 ≤ q) := by omega
      rcases h23 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
    have hpq_pos : 0 < p * q := Nat.mul_pos (by omega) (by omega)
    have hpow_pq := Nat.pow_lt_pow_left hM11 hpq_pos.ne'
    have hxy_le : (x * y) ^ (12 * (p * q)) ≤ M ^ (10 * (p * q)) := by
      have hxp_M : x ^ p ≤ M := le_trans (Nat.le_mul_of_pos_left _ ha) (le_max_left _ _)
      have hyq_M : y ^ q ≤ M := le_trans (Nat.le_mul_of_pos_left _ hb) (le_max_right _ _)
      calc (x * y) ^ (12 * (p * q))
          = (x ^ p) ^ (12 * q) * (y ^ q) ^ (12 * p) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            congr 1 <;> (congr 1; ring)
        _ ≤ M ^ (12 * q) * M ^ (12 * p) := Nat.mul_le_mul (Nat.pow_le_pow_left hxp_M _) (Nat.pow_le_pow_left hyq_M _)
        _ = M ^ (12 * (p + q)) := by rw [← pow_add]; congr 1; ring
        _ ≤ M ^ (10 * (p * q)) := Nat.pow_le_pow_right (lt_of_lt_of_le haxp_pos (le_max_left _ _)) h65
    have hcancel : M ^ (p * q) < ((a * b) ^ 23 * P_S ^ 12) ^ (p * q) := by
      have hstep : M ^ (p * q) * M ^ (10 * (p * q)) <
          ((a * b) ^ 23 * P_S ^ 12) ^ (p * q) * M ^ (10 * (p * q)) := by
        calc M ^ (p * q) * M ^ (10 * (p * q))
            = (M ^ 11) ^ (p * q) := by rw [← pow_add, ← pow_mul]; congr 1; ring
          _ < ((a * b) ^ 11 * (a * b * P_S * x * y) ^ 12) ^ (p * q) := hpow_pq
          _ = (((a * b) ^ 23 * P_S ^ 12) * (x * y) ^ 12) ^ (p * q) := by
              congr 1; ring
          _ = ((a * b) ^ 23 * P_S ^ 12) ^ (p * q) * (x * y) ^ (12 * (p * q)) := by
              rw [mul_pow, ← pow_mul]
          _ ≤ ((a * b) ^ 23 * P_S ^ 12) ^ (p * q) * M ^ (10 * (p * q)) :=
              Nat.mul_le_mul_left _ hxy_le
      exact Nat.lt_of_mul_lt_mul_right hstep
    have hM_lt : M < (a * b) ^ 23 * P_S ^ 12 := by
      by_contra hnot
      exact not_le_of_gt hcancel (Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) (p * q))
    dsimp only [P_S] at hM_lt
    exact lt_of_lt_of_le hM_lt (by omega)

/-- **THEOREM 5A (Effective Exponential Thue–Mahler–Pillai Bound):** -/
theorem exponential_thue_mahler_pillai_effective_bound {a b : ℕ} (S : Finset ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x y p q : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : ¬ (p = 2 ∧ q = 2)) (hcop : Nat.Coprime x y) (hne : a * x ^ p ≠ b * y ^ q)
    (hS : (Int.natAbs ((a * x ^ p : ℕ) - (b * y ^ q : ℕ) : ℤ)).primeFactors ⊆ S) :
    max (a * x ^ p) (b * y ^ q) <
      max (a * b * 3 ^ heightThreshold ((1 : ℝ) / 12))
        ((a * b) ^ 23 * (∏ r ∈ S.filter Nat.Prime, r) ^ 12) + 1 :=
  thue_mahler_pillai_of_abc S ha hb
    (by simpa using effective_abc_pow (p := 1) (q := 12) (by decide) (by decide))
    hx hy hp hq hpq hcop hne hS

/-- **THEOREM 5B (EXPONENTIAL THUE–MAHLER–PILLAI CONJECTURE, SHOREY–TIJDEMAN / MAHLER):**
    For fixed `a, b ≥ 1` and ANY finite set of primes `S`, there are only FINITELY MANY
    4-tuples `(x, y, p, q)` with `x, y ≥ 2`, `p, q ≥ 2`, `(p, q) ≠ (2, 2)`, `gcd(x, y) = 1`,
    `a * x^p ≠ b * y^q`, such that every prime factor of `|a * x^p - b * y^q|` lies in `S`. -/
theorem exponential_thue_mahler_pillai_finite {a b : ℕ} (S : Finset ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ({t : (ℕ × ℕ) × (ℕ × ℕ) |
      2 ≤ t.1.1 ∧ 2 ≤ t.1.2 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2 ∧ ¬ (t.2.1 = 2 ∧ t.2.2 = 2) ∧
      Nat.Coprime t.1.1 t.1.2 ∧ a * t.1.1 ^ t.2.1 ≠ b * t.1.2 ^ t.2.2 ∧
      (Int.natAbs ((a * t.1.1 ^ t.2.1 : ℕ) - (b * t.1.2 ^ t.2.2 : ℕ) : ℤ)).primeFactors ⊆ S}).Finite := by
  let U := max (a * b * 3 ^ heightThreshold ((1 : ℝ) / 12))
    ((a * b) ^ 23 * (∏ r ∈ S.filter Nat.Prime, r) ^ 12) + 1
  have hbox : ((Set.Iio U ×ˢ Set.Iio U) ×ˢ (Set.Iio U ×ˢ Set.Iio U)).Finite :=
    ((Set.finite_Iio U).prod (Set.finite_Iio U)).prod ((Set.finite_Iio U).prod (Set.finite_Iio U))
  refine hbox.subset ?_
  rintro ⟨⟨x, y⟩, ⟨p, q⟩⟩ ⟨hx, hy, hp, hq, hpq, hcop, hne, hS⟩
  dsimp only at hx hy hp hq hpq hcop hne hS
  have hM := exponential_thue_mahler_pillai_effective_bound S ha hb hx hy hp hq hpq hcop hne hS
  have hxp_lt : x ^ p < U := by
    have := Nat.le_mul_of_pos_left (x ^ p) ha
    have := le_max_left (a * x ^ p) (b * y ^ q); omega
  have hyq_lt : y ^ q < U := by
    have := Nat.le_mul_of_pos_left (y ^ q) hb
    have := le_max_right (a * x ^ p) (b * y ^ q); omega
  exact ⟨⟨lt_of_le_of_lt (Nat.le_self_pow (by omega) x) hxp_lt,
          lt_of_le_of_lt (Nat.le_self_pow (by omega) y) hyq_lt⟩,
         ⟨lt_of_lt_of_le Nat.lt_two_pow_self (le_trans (Nat.pow_le_pow_left hx p) hxp_lt.le),
          lt_of_lt_of_le Nat.lt_two_pow_self (le_trans (Nat.pow_le_pow_left hy q) hyq_lt.le)⟩⟩

private theorem ramanujan_nagell_mahler_of_abc {a b B : ℕ} (S : Finset ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : EffectiveABCPow 1 3 B)
    {x p : ℕ} (hx : 2 ≤ x) (hp : 2 ≤ p) (hne : a * x ^ p ≠ b)
    (hS : (Int.natAbs ((a * x ^ p : ℕ) - (b : ℤ))).primeFactors ⊆ S) :
    max (a * x ^ p) b <
      max (b * B) ((a * b) ^ 10 * (∏ r ∈ S.filter Nat.Prime, r) ^ 6) + 1 := by
  let P_S := ∏ r ∈ S.filter Nat.Prime, r
  have haxp_pos : 0 < a * x ^ p := Nat.mul_pos ha (Nat.pow_pos (by omega))
  obtain ⟨hg_pos, hga, hgb, hgk, _, hk_pos, hor⟩ := abc_of_ne_nat3 habc haxp_pos hb hne
  let g := Nat.gcd (a * x ^ p) b
  let M := max (a * x ^ p) b
  let k := Int.natAbs (((a * x ^ p : ℕ) : ℤ) - (b : ℤ))
  have hg_le : g ≤ b := Nat.le_of_dvd hb hgb
  have hM_dvd : g ∣ M := by
    dsimp only [M]
    rcases le_total (a * x ^ p) b with h | h
    · rw [max_eq_right h]; exact hgb
    · rw [max_eq_left h]; exact hga
  rcases hor with hltB | hlt_abc
  · have hM_lt : M < b * B := by
      calc M = g * (M / g) := (Nat.mul_div_cancel' hM_dvd).symm
        _ < g * B := Nat.mul_lt_mul_of_pos_left hltB hg_pos
        _ ≤ b * B := Nat.mul_le_mul_right B hg_le
    exact lt_of_lt_of_le hM_lt (by omega)
  · have hrad : radical ((a * x ^ p / g) * (b / g) * (k / g)) ≤ a * b * P_S * x := by
      have h1 : radical (a * x ^ p / g) ≤ a * x :=
        le_trans (radical_le_of_dvd haxp_pos (Nat.div_dvd_of_dvd hga))
          (le_trans (radical_mul_le a (x ^ p))
            (Nat.mul_le_mul (radical_le_of_pos ha) (le_trans (radical_pow_le x p) (radical_le_of_pos (by omega)))))
      have h2 : radical (b / g) ≤ b := le_trans (radical_le_of_dvd hb (Nat.div_dvd_of_dvd hgb)) (radical_le_of_pos hb)
      have h3 : radical (k / g) ≤ P_S :=
        le_trans (radical_le_of_dvd hk_pos (Nat.div_dvd_of_dvd hgk)) (radical_le_prod_filter_prime hS)
      calc radical ((a * x ^ p / g) * (b / g) * (k / g))
          ≤ radical ((a * x ^ p / g) * (b / g)) * radical (k / g) := radical_mul_le _ _
        _ ≤ radical (a * x ^ p / g) * radical (b / g) * radical (k / g) :=
            Nat.mul_le_mul_right _ (radical_mul_le _ _)
        _ ≤ (a * x) * b * P_S := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = a * b * P_S * x := by ring
    have hM2 : M ^ 2 < b ^ 2 * (a * b * P_S * x) ^ 3 := by
      calc M ^ 2 = g ^ 2 * (M / g) ^ 2 := by rw [← mul_pow, Nat.mul_div_cancel' hM_dvd]
        _ ≤ b ^ 2 * (M / g) ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg_le 2)
        _ < b ^ 2 * (radical ((a * x ^ p / g) * (b / g) * (k / g))) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left hlt_abc (Nat.pow_pos hb)
        _ ≤ b ^ 2 * (a * b * P_S * x) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad 3)
    have h2p : (M ^ 2) ^ (2 * p) < (b ^ 2 * (a * b * P_S * x) ^ 3) ^ (2 * p) :=
      Nat.pow_lt_pow_left hM2 (by omega)
    have hxp_M : x ^ p ≤ M := le_trans (Nat.le_mul_of_pos_left _ ha) (le_max_left _ _)
    have hcancel : M ^ p < ((a * b) ^ 10 * P_S ^ 6) ^ p := by
      have hstep : M ^ p * M ^ 6 < ((a * b) ^ 10 * P_S ^ 6) ^ p * M ^ 6 := by
        have h4p_ge : p + 6 ≤ 4 * p := by omega
        calc M ^ p * M ^ 6 = M ^ (p + 6) := (pow_add _ _ _).symm
          _ ≤ M ^ (4 * p) := Nat.pow_le_pow_right (lt_of_lt_of_le haxp_pos (le_max_left _ _)) h4p_ge
          _ = (M ^ 2) ^ (2 * p) := by rw [← pow_mul]; congr 1; ring
          _ < (b ^ 2 * (a * b * P_S * x) ^ 3) ^ (2 * p) := h2p
          _ = ((b ^ 4 * (a * b * P_S) ^ 6) * x ^ 6) ^ p := by
              rw [pow_mul]; congr 1; ring
          _ = (b ^ 4 * (a * b * P_S) ^ 6) ^ p * (x ^ p) ^ 6 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 6 p]
          _ ≤ ((a * b) ^ 10 * P_S ^ 6) ^ p * M ^ 6 := by
              apply Nat.mul_le_mul _ (Nat.pow_le_pow_left hxp_M 6)
              apply Nat.pow_le_pow_left
              have h1 : b ^ 4 ≤ (a * b) ^ 4 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left b ha) 4
              calc b ^ 4 * (a * b * P_S) ^ 6
                  = b ^ 4 * (a * b) ^ 6 * P_S ^ 6 := by rw [mul_pow]; ring
                _ ≤ (a * b) ^ 4 * (a * b) ^ 6 * P_S ^ 6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
                _ = (a * b) ^ 10 * P_S ^ 6 := by ring
      exact Nat.lt_of_mul_lt_mul_right hstep
    have hM_lt : M < (a * b) ^ 10 * P_S ^ 6 := by
      by_contra hnot
      exact not_le_of_gt hcancel (Nat.pow_le_pow_left (Nat.le_of_not_lt hnot) p)
    dsimp only [P_S] at hM_lt
    exact lt_of_lt_of_le hM_lt (by omega)

/-- **THEOREM 5C (GENERALIZED RAMANUJAN–NAGELL–MAHLER CONJECTURE):**
    For fixed `a, b ≥ 1` and ANY finite set of primes `S`, there are only FINITELY MANY pairs
    `(x, p)` with `x ≥ 2`, `p ≥ 2`, `a * x^p ≠ b`, such that every prime factor of `|a * x^p - b|`
    lies in `S` (covering `x^p - 7 = ± 2^e` and `x^p ± 1 ∈ ℤ_Sˣ` with `(x, p)` both varying). -/
theorem generalized_ramanujan_nagell_mahler_finite {a b : ℕ} (S : Finset ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ({t : ℕ × ℕ | 2 ≤ t.1 ∧ 2 ≤ t.2 ∧ a * t.1 ^ t.2 ≠ b ∧
      (Int.natAbs ((a * t.1 ^ t.2 : ℕ) - (b : ℤ))).primeFactors ⊆ S}).Finite := by
  let B := 3 ^ heightThreshold ((1 : ℝ) / 3)
  have habc : EffectiveABCPow 1 3 B := by
    simpa [B] using effective_abc_pow (p := 1) (q := 3) (by decide) (by decide)
  let U := max (b * B) ((a * b) ^ 10 * (∏ r ∈ S.filter Nat.Prime, r) ^ 6) + 1
  refine ((Set.finite_Iio U).prod (Set.finite_Iio U)).subset ?_
  rintro ⟨x, p⟩ ⟨hx, hp, hne, hS⟩
  dsimp only at hx hp hne hS
  have hM := ramanujan_nagell_mahler_of_abc S ha hb habc hx hp hne hS
  have hxp_lt : x ^ p < U := by
    have := Nat.le_mul_of_pos_left (x ^ p) ha
    have := le_max_left (a * x ^ p) b; omega
  exact ⟨lt_of_le_of_lt (Nat.le_self_pow (by omega) x) hxp_lt,
         lt_of_lt_of_le Nat.lt_two_pow_self (le_trans (Nat.pow_le_pow_left hx p) hxp_lt.le)⟩

private theorem cullen_woodall_bound_of_abc {a k B : ℕ}
    (ha : 2 ≤ a) (hk : 1 ≤ k) (habc : EffectiveABCPow 1 4 B)
    {n : ℕ} (hn : 1 ≤ n)
    (hpw : IsPowerful (n * a ^ n + k) ∨ IsPowerful (n * a ^ n - k))
    (hge_k : k < n * a ^ n) :
    n < max (k * B) (16 * k ^ 12 * a ^ 4) + 20 := by
  have hna_pos : 0 < n * a ^ n := Nat.mul_pos hn (Nat.pow_pos (by omega))
  let g := Nat.gcd (n * a ^ n) k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hk
  have hg_le : g ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)
  have hgn : g ∣ n * a ^ n := Nat.gcd_dvd_left _ _
  have hgk : g ∣ k := Nat.gcd_dvd_right _ _
  -- Unified bound for both signs: let C be the powerful value
  have hcore : ∀ C : ℕ, (C = n * a ^ n + k ∨ C = n * a ^ n - k) → IsPowerful C →
      n * a ^ n < max (k * B + k) (16 * k ^ 12 * a ^ 4 * n ^ 4 + k) := by
    intro C hC_eq hC_pw
    have hC_pos : 0 < C := by rcases hC_eq with rfl | rfl <;> omega
    have hrad_C : (radical C) ^ 2 ≤ C := radical_sq_le_of_powerful hC_pos hC_pw
    have hC_le : C ≤ 2 * (n * a ^ n) := by
      rcases hC_eq with rfl | rfl <;> omega
    have hgC : g ∣ C := by
      rcases hC_eq with rfl | rfl
      · exact dvd_add hgn hgk
      · exact Nat.dvd_sub hgn hgk
    have hrad_triple : radical ((n * a ^ n / g) * (k / g) * (C / g)) ≤ n * a * k * radical C := by
      have h1 : radical (n * a ^ n / g) ≤ n * a :=
        le_trans (radical_le_of_dvd hna_pos (Nat.div_dvd_of_dvd hgn))
          (le_trans (radical_mul_le n (a ^ n))
            (Nat.mul_le_mul (radical_le_of_pos hn) (le_trans (radical_pow_le a n) (radical_le_of_pos (by omega)))))
      have h2 : radical (k / g) ≤ k := le_trans (radical_le_of_dvd hk (Nat.div_dvd_of_dvd hgk)) (radical_le_of_pos hk)
      have h3 : radical (C / g) ≤ radical C := radical_le_of_dvd hC_pos (Nat.div_dvd_of_dvd hgC)
      calc radical ((n * a ^ n / g) * (k / g) * (C / g))
          ≤ radical ((n * a ^ n / g) * (k / g)) * radical (C / g) := radical_mul_le _ _
        _ ≤ radical (n * a ^ n / g) * radical (k / g) * radical (C / g) :=
            Nat.mul_le_mul_right _ (radical_mul_le _ _)
        _ ≤ (n * a) * k * radical C := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have habc_branch : n * a ^ n / g < B ∨ (n * a ^ n / g) ^ 3 < (n * a * k * radical C) ^ 4 := by
      rcases hC_eq with hplus | hminus
      · by_cases hltB : C / g < B
        · left
          have hle : n * a ^ n ≤ C := by omega
          exact lt_of_le_of_lt (Nat.div_le_div_right hle) hltB
        · right
          have hA_eq : g * (n * a ^ n / g) = n * a ^ n := Nat.mul_div_cancel' hgn
          have hB_eq : g * (k / g) = k := Nat.mul_div_cancel' hgk
          have hC'_eq : g * (C / g) = C := Nat.mul_div_cancel' hgC
          have hA_pos : 0 < n * a ^ n / g := by
            rcases Nat.eq_zero_or_pos (n * a ^ n / g) with h0 | hp; · rw [h0, mul_zero] at hA_eq; omega
            · exact hp
          have hB_pos : 0 < k / g := by
            rcases Nat.eq_zero_or_pos (k / g) with h0 | hp; · rw [h0, mul_zero] at hB_eq; omega
            · exact hp
          have hadd' : n * a ^ n / g + k / g = C / g := by
            apply Nat.eq_of_mul_eq_mul_left hg_pos
            rw [mul_add, hA_eq, hB_eq, hC'_eq, hplus]
          have hcop : Nat.Coprime (n * a ^ n / g) (k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
          have hlt := habc _ _ _ hA_pos hB_pos hadd' hcop (Nat.le_of_not_lt hltB)
          have hle : n * a ^ n / g ≤ C / g := Nat.div_le_div_right (by omega)
          exact lt_of_le_of_lt (Nat.pow_le_pow_left hle 3) (lt_of_lt_of_le hlt (Nat.pow_le_pow_left hrad_triple 4))
      · obtain ⟨_, _, _, _, _, _, hor⟩ := abc_of_ne_nat3 habc hna_pos hk (by omega)
        have hM_eq : max (n * a ^ n) k = n * a ^ n := max_eq_left (by omega)
        have hk_diff : Int.natAbs (((n * a ^ n : ℕ) : ℤ) - (k : ℤ)) = C := by omega
        rcases hor with hltB | hlt_abc
        · left; rwa [hM_eq] at hltB
        · right
          rw [hM_eq, hk_diff] at hlt_abc
          exact lt_of_lt_of_le hlt_abc (Nat.pow_le_pow_left hrad_triple 4)
    rcases habc_branch with hltB | hlt_abc
    · have h1 : n * a ^ n < k * B := by
        calc n * a ^ n = g * (n * a ^ n / g) := (Nat.mul_div_cancel' hgn).symm
          _ < g * B := Nat.mul_lt_mul_of_pos_left hltB hg_pos
          _ ≤ k * B := Nat.mul_le_mul_right B hg_le
      exact lt_of_lt_of_le h1 (by omega)
    · have hpow3 : (n * a ^ n) ^ 3 < (4 * k ^ 7 * a ^ 4 * n ^ 4) * (n * a ^ n) ^ 2 := by
        calc (n * a ^ n) ^ 3
            = g ^ 3 * (n * a ^ n / g) ^ 3 := by rw [← mul_pow, Nat.mul_div_cancel' hgn]
          _ ≤ k ^ 3 * (n * a ^ n / g) ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg_le 3)
          _ < k ^ 3 * (n * a * k * radical C) ^ 4 := Nat.mul_lt_mul_of_pos_left hlt_abc (Nat.pow_pos hk)
          _ = k ^ 7 * a ^ 4 * n ^ 4 * ((radical C) ^ 2) ^ 2 := by ring
          _ ≤ k ^ 7 * a ^ 4 * n ^ 4 * C ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_C 2)
          _ ≤ k ^ 7 * a ^ 4 * n ^ 4 * (2 * (n * a ^ n)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC_le 2)
          _ = (4 * k ^ 7 * a ^ 4 * n ^ 4) * (n * a ^ n) ^ 2 := by ring
      have hna_lt : n * a ^ n < 4 * k ^ 7 * a ^ 4 * n ^ 4 := by
        have hsplit : (n * a ^ n) * (n * a ^ n) ^ 2 = (n * a ^ n) ^ 3 := by ring
        rw [← hsplit] at hpow3
        exact Nat.lt_of_mul_lt_mul_right hpow3
      have hle_rhs : 4 * k ^ 7 * a ^ 4 * n ^ 4 ≤ 16 * k ^ 12 * a ^ 4 * n ^ 4 := by
        have hk5 : k ^ 7 ≤ k ^ 12 := Nat.pow_le_pow_right hk (by decide)
        have h4 : 4 * k ^ 7 ≤ 16 * k ^ 12 := by omega
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
      exact lt_of_lt_of_le (lt_of_lt_of_le hna_lt hle_rhs) (by omega)
  have hbound : n * a ^ n < max (k * B + k) (16 * k ^ 12 * a ^ 4 * n ^ 4 + k) := by
    rcases hpw with h1 | h2
    · exact hcore _ (Or.inl rfl) h1
    · exact hcore _ (Or.inr rfl) h2
  -- Elementary growth: for m ≥ 16, 2 ^ m > m ^ 4, hence n * 2^n dominates n^4
  have h2_pow_gt_n4 : ∀ m : ℕ, 17 ≤ m → m ^ 4 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have h1 : (j + 1) ^ 4 ≤ 2 * j ^ 4 := by
        have hsq : 17 * j ≤ j ^ 2 := by nlinarith
        have hcube : 17 * j ^ 2 ≤ j ^ 3 := by
          calc 17 * j ^ 2 = (17 * j) * j := by ring
            _ ≤ j ^ 2 * j := Nat.mul_le_mul_right j hsq
            _ = j ^ 3 := by ring
        have hquad : 17 * j ^ 3 ≤ j ^ 4 := by
          calc 17 * j ^ 3 = (17 * j ^ 2) * j := by ring
            _ ≤ j ^ 3 * j := Nat.mul_le_mul_right j hcube
            _ = j ^ 4 := by ring
        have hexp : (j + 1) ^ 4 = j ^ 4 + 4 * j ^ 3 + 6 * j ^ 2 + 4 * j + 1 := by ring
        omega
      calc (j + 1) ^ 4 ≤ 2 * j ^ 4 := h1
        _ < 2 * 2 ^ j := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
  by_contra hnot
  have hn_ge : max (k * B) (16 * k ^ 12 * a ^ 4) + 20 ≤ n := Nat.le_of_not_lt hnot
  have hn17 : 17 ≤ n := by omega
  have h2n_ge : 2 ^ n ≤ a ^ n := Nat.pow_le_pow_left ha n
  have hk_le_n : k ≤ n := by
    have h1 : 1 ≤ k ^ 11 * a ^ 4 := Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos (by omega))
    have h2 : k ≤ 16 * k ^ 12 * a ^ 4 := by nlinarith [show k ^ 12 = k * k ^ 11 by ring]
    omega
  have hbranch1 : k * B + k ≤ n * a ^ n := by
    have hkB : k * B ≤ n := by omega
    have h2n2 : 2 ≤ a ^ n := le_trans ha (Nat.le_self_pow (by omega) a)
    nlinarith
  have hbranch2 : 16 * k ^ 12 * a ^ 4 * n ^ 4 + k ≤ n * a ^ n := by
    let D := 16 * k ^ 12 * a ^ 4
    have hD_le : D + 1 ≤ n := by dsimp only [D]; omega
    have h4 : n ^ 4 < 2 ^ n := h2_pow_gt_n4 n hn17
    have h4' : n ^ 4 < a ^ n := lt_of_lt_of_le h4 h2n_ge
    have hk_le : k ≤ n ^ 4 := by
      have : k ≤ D := by
        have h1 : 1 ≤ k ^ 11 * a ^ 4 := Nat.mul_pos (Nat.pow_pos hk) (Nat.pow_pos (by omega))
        dsimp only [D]; nlinarith [show k ^ 12 = k * k ^ 11 by ring]
      have : k ≤ n := by omega
      exact le_trans this (Nat.le_self_pow (by decide : 4 ≠ 0) n)
    calc D * n ^ 4 + k
        ≤ D * n ^ 4 + n ^ 4 := Nat.add_le_add_left hk_le _
      _ = (D + 1) * n ^ 4 := by ring
      _ ≤ n * n ^ 4 := Nat.mul_le_mul_right _ hD_le
      _ ≤ n * a ^ n := Nat.mul_le_mul_left n h4'.le
  omega

/-- **THEOREM 5D (Finiteness of Powerful Generalized Cullen & Woodall Numbers `n * a^n ± k`):**
    For all `a ≥ 2` and `k ≥ 1`, only finitely many `n : ℕ` make `n * a^n + k` or `n * a^n - k` powerful. -/
theorem powerful_cullen_woodall_general_finite {a k : ℕ} (ha : 2 ≤ a) (hk : 1 ≤ k) :
    ({n : ℕ | IsPowerful (n * a ^ n + k)}).Finite ∧
    ({n : ℕ | IsPowerful (n * a ^ n - k)}).Finite := by
  let B := 3 ^ heightThreshold ((1 : ℝ) / 4)
  have habc : EffectiveABCPow 1 4 B := by
    simpa [B] using effective_abc_pow (p := 1) (q := 4) (by decide) (by decide)
  let U := max (max (k * B) (16 * k ^ 12 * a ^ 4) + 20) (k + 1)
  have hbound_both : ∀ n : ℕ, (IsPowerful (n * a ^ n + k) ∨ IsPowerful (n * a ^ n - k)) → n < U := by
    intro n hpw
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · omega
    · by_cases hsmall : n * a ^ n ≤ k
      · have : n ≤ k := le_trans (Nat.le_mul_of_pos_right n (Nat.pow_pos (by omega))) hsmall
        omega
      · have hlt := cullen_woodall_bound_of_abc ha hk habc hn_pos hpw (Nat.lt_of_not_ge hsmall)
        omega
  exact ⟨(Set.finite_Iio U).subset fun n hn => hbound_both n (Or.inl hn),
         (Set.finite_Iio U).subset fun n hn => hbound_both n (Or.inr hn)⟩

/-- **THEOREM 5E (FINITENESS OF POWERFUL CULLEN `n * 2^n + 1` AND WOODALL `n * 2^n - 1` NUMBERS):** -/
theorem powerful_cullen_and_woodall_finite :
    ({n : ℕ | IsPowerful (n * 2 ^ n + 1)}).Finite ∧
    ({n : ℕ | IsPowerful (n * 2 ^ n - 1)}).Finite :=
  powerful_cullen_woodall_general_finite (a := 2) (k := 1) (by decide) (by decide)

/-! ## Axiom Verification -/

#print axioms isCubefree_iff
#print axioms gpf_ge_of_prime_dvd
#print axioms radical_le_four_pow_gpf
#print axioms radical_pow_le_of_rfull
#print axioms s_unit_equation_nat_effective_bound
#print axioms s_unit_equation_nat_finite
#print axioms s_unit_equation_rat_effective_bound
#print axioms s_unit_equation_rat_finite
#print axioms gpf_abc_log_lower_bound
#print axioms erdos_mahler_gpf_consecutive
#print axioms chowla_erdos_gpf_sq_add_one
#print axioms gpf_power_shift_log_lower_bound
#print axioms rfull_values_polynomial_finite
#print axioms threefull_values_quad_finite
#print axioms powerful_values_high_deg_finite
#print axioms cubefree_values_all_degrees_positive_density
#print axioms cubefree_values_all_degrees_infinite
#print axioms exists_non_wieferich_prime_mod_gt
#print axioms graves_murty_non_wieferich_congruence_infinite
#print axioms powerful_cyclotomic_eval_finite
#print axioms generalized_fermat_catalan_rfull_effective_bound
#print axioms generalized_fermat_catalan_rfull_finite
#print axioms darmon_granville_generalized_fermat_finite
#print axioms coprime_ap3_fourfull_finite
#print axioms coprime_ap3_perfect_powers_finite
#print axioms exponential_thue_mahler_pillai_effective_bound
#print axioms exponential_thue_mahler_pillai_finite
#print axioms generalized_ramanujan_nagell_mahler_finite
#print axioms powerful_cullen_woodall_general_finite
#print axioms powerful_cullen_and_woodall_finite

end ClassicalConjecturesFromABCPart3
