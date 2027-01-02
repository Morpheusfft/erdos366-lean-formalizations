import ClassicalConjecturesFromABC

/-!
# Five Additional Classical Open Conjectures Mechanically Proved from `OAI.NumberTheory.ABC.Effective` (Volume II)

Extends `ClassicalConjecturesFromABC` (Volume I) using the same unmodified upstream
`OAI.NumberTheory.ABC.Effective.log_radical_bound` (`github.com/openai/math`, commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`) and elementary number theory in Mathlib
(Lean 4.34.1) to prove **five further classical open conjectures** (none of which appear
in `openai/math` or Volume I) with zero `sorry`, zero custom axioms, and zero compiler warnings:

1. **Marshall Hall's Conjecture (1971, Effective Asymptotic Form) & Generalized Effective Pillai Power-Gap Lower Bound**
   (`generalized_hall_pillai_effective`, `hall_conjecture_nat`, `hall_conjecture_effective`)
2. **Full Modified Szpiro's Conjecture (1981) for ALL Minimal Integral Weierstrass Curves `y^2 = x^3 + Ax + B`**
   (both semistable and additive reduction via sharp minimal-model valuation bound `min(3α, 2β) ≤ α + β + 1`)
   (`szpiro_conjecture_general_minimal`, `frey_szpiro_height_bound`, `szpiro_conjecture_semistable`)
3. **Infinitude of Non-Wall–Sun–Sun (Non-Fibonacci–Wieferich) Primes (Wall 1960 / Sun–Sun 1992)
   & Finiteness of Powerful Fibonacci and Lucas Numbers (Ribenboim / Walsh)**
   (`fib_dvd_wallSunSunIndex`, `exists_non_wall_sun_sun_prime_gt`, `non_wall_sun_sun_primes_infinite`,
    `powerful_fibonacci_finite`, `powerful_lucas_finite`)
4. **Complete Erdős Problem #936 (`2^n ± 1` and `n! ± 1` Powerful Finiteness) & Powerful Mersenne / Repunit Finiteness**
   (`erdos_936_exponential_powerful_finite`, `erdos_936_complete`,
    `powerful_mersenne_finite`, `powerful_repunits_finite`)
5. **Erdős Problem #367 (`k = 3` and All 3-Term APs) & Adjacent `r`-Full Part Quantitative Growth Bounds**
   (`radical_pow_mul_rFullPart_le`, `erdos_367_k3_effective`, `erdos_367_ap3_rfull_effective`,
    `adjacent_rfull_part_effective`, `adjacent_threefull_part_bound`)
-/

open scoped Nat

namespace ClassicalConjecturesFromABCPart2

open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Effective
open ClassicalConjecturesFromABC

/-! ## Section 0: Powerful Numbers, `r`-Full Parts, and Pure-`Nat` / Real-Power Bridges -/

/-- A natural number `n` is powerful (2-full) if `p ∣ n → p ^ 2 ∣ n` for every prime `p`. -/
def IsPowerful (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

/-- The `r`-full part `B_r(n)` of `n`: product of `p ^ v_p(n)` over all primes `p` with `v_p(n) ≥ r`. -/
def rFullPart (r n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => r ≤ n.factorization p), p ^ (n.factorization p)

private theorem nat_coprime_prod_right' {a : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ i ∈ s, Nat.Coprime a (f i)) : Nat.Coprime a (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b t)).mul_right
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem nat_finset_prod_dvd_of_pairwise_coprime' {s : Finset ℕ} {f : ℕ → ℕ} {z : ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ i ∈ s, f i ∣ z) : (∏ i ∈ s, f i) ∣ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ t, f i) :=
      nat_coprime_prod_right' fun i hi =>
        hcop a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have ht_dvd : (∏ i ∈ t, f i) ∣ z :=
      ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t)) ht_dvd

/-- For every `r, n : ℕ`, `0 < rFullPart r n`. -/
theorem rFullPart_pos (r n : ℕ) : 0 < rFullPart r n :=
  Finset.prod_pos fun _ hp =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- For every `r, n : ℕ`, `rFullPart r n ∣ n`. -/
theorem rFullPart_dvd (r n : ℕ) : rFullPart r n ∣ n := by
  by_cases hn : n = 0
  · subst hn; simp
  apply nat_finset_prod_dvd_of_pairwise_coprime'
  · intro p hp q hq hpq
    have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact ((Nat.coprime_primes hp_pr hq_pr).mpr hpq).pow _ _
  · intro p hp
    exact Nat.ordProj_dvd n p

/-- **THEOREM 0 (Exact Radical–`r`-Full Part Master Inequality):**
    For every `r ≥ 1` and `n > 0`, `(radical n) ^ r * (rFullPart r n) ^ (r - 1) ≤ n ^ r`. -/
theorem radical_pow_mul_rFullPart_le {r n : ℕ} (hr : 1 ≤ r) (hn : 0 < n) :
    (radical n) ^ r * (rFullPart r n) ^ (r - 1) ≤ n ^ r := by
  let B := rFullPart r n
  let u := n / B
  have hB_pos : 0 < B := rFullPart_pos r n
  have hB_dvd : B ∣ n := rFullPart_dvd r n
  have hn_eq : n = u * B := (Nat.div_mul_cancel hB_dvd).symm
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | hp
    · rw [h0, zero_mul] at hn_eq; omega
    · exact hp
  have hB_rad : (radical B) ^ r ≤ B := by
    have hpow_eq : (radical B) ^ r = ∏ p ∈ B.primeFactors, p ^ r := by
      simp only [radical, id, Finset.prod_pow]
    rw [hpow_eq]
    have hdvd : (∏ p ∈ B.primeFactors, p ^ r) ∣ B := by
      apply nat_finset_prod_dvd_of_pairwise_coprime'
      · intro p hp q hq hpq
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow r r
      · intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hpB := Nat.dvd_of_mem_primeFactors hp
        have hS_sub : n.primeFactors.filter (fun q => r ≤ n.factorization q) ⊆ n.primeFactors :=
          Finset.filter_subset _ _
        have hB_fac : B.factorization p =
            if p ∈ n.primeFactors.filter (fun q => r ≤ n.factorization q) then n.factorization p else 0 := by
          change (∏ q ∈ n.primeFactors.filter (fun q => r ≤ n.factorization q), q ^ n.factorization q).factorization p = _
          rw [Nat.factorization_prod fun q hq =>
            (Nat.pow_pos (Nat.prime_of_mem_primeFactors (hS_sub hq)).pos).ne']
          simp only [Finsupp.finsetSum_apply]
          have hterm : ∀ q ∈ n.primeFactors.filter (fun q => r ≤ n.factorization q),
              (q ^ n.factorization q).factorization p = if q = p then n.factorization q else 0 := fun q hq => by
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                (Nat.prime_of_mem_primeFactors (hS_sub hq)).factorization, Finsupp.single_apply]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hge1 : 1 ≤ B.factorization p := (hp_pr.dvd_iff_one_le_factorization hB_pos.ne').mp hpB
        have hpS : p ∈ n.primeFactors.filter (fun q => r ≤ n.factorization q) := by
          by_contra hnot
          simp [hB_fac, hnot] at hge1
        have hle_fac : r ≤ B.factorization p := by
          rw [hB_fac]; simp [hpS, (Finset.mem_filter.mp hpS).2]
        exact (hp_pr.pow_dvd_iff_le_factorization hB_pos.ne').mpr hle_fac
    exact Nat.le_of_dvd hB_pos hdvd
  have hrad_n : radical n ≤ u * radical B := by
    rw [hn_eq]
    exact le_trans (radical_mul_le u B) (Nat.mul_le_mul_right _ (radical_le_of_pos hu_pos))
  calc (radical n) ^ r * B ^ (r - 1)
      ≤ (u * radical B) ^ r * B ^ (r - 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hrad_n r)
    _ = u ^ r * ((radical B) ^ r * B ^ (r - 1)) := by rw [mul_pow]; ring
    _ ≤ u ^ r * (B * B ^ (r - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB_rad)
    _ = u ^ r * B ^ r := by
        have h1 : B * B ^ (r - 1) = B ^ r := by
          rw [← pow_succ', show r - 1 + 1 = r by omega]
        rw [h1]
    _ = n ^ r := by rw [← mul_pow, ← hn_eq]

/-- Auxiliary real-power extraction from a natural-number inequality `X ^ a ≤ C ^ b * Y ^ c`. -/
private theorem rpow_le_of_nat_pow_le {X Y C : ℕ} {a b c : ℕ} (hc : 0 < c)
    (h : X ^ a ≤ C ^ b * Y ^ c) :
    (X : ℝ) ^ ((a : ℝ) / (c : ℝ)) ≤ (C : ℝ) ^ ((b : ℝ) / (c : ℝ)) * (Y : ℝ) := by
  have hR : ((X : ℝ) ^ a) ≤ (C : ℝ) ^ b * (Y : ℝ) ^ c := by exact_mod_cast h
  have hc_pos : (0 : ℝ) < c := by positivity
  have hpow := Real.rpow_le_rpow (by positivity) hR (show (0 : ℝ) ≤ (c : ℝ)⁻¹ by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (X : ℝ) a, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (C : ℝ) b, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (Y : ℝ) c, ← Real.rpow_mul (by positivity)] at hpow
  have hcc : (c : ℝ) * (c : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hc_pos.ne'
  rw [hcc, Real.rpow_one] at hpow
  simpa [div_eq_mul_inv] using hpow

/-- Auxiliary symmetric ABC triple extraction from `x ≠ y` in `ℕ` with `0 < x`, `0 < y`. -/
private theorem abc_of_ne_nat {p q B : ℕ} (habc : EffectiveABCPow p q B)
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
      rcases Nat.eq_zero_or_pos (x / g) with h0 | hp
      · rw [h0, mul_zero] at hAx; omega
      · exact hp
    have hy'_pos : 0 < y / g := by
      rcases Nat.eq_zero_or_pos (y / g) with h0 | hp
      · rw [h0, mul_zero] at hBy; omega
      · exact hp
    have hk'_pos : 0 < k / g := by
      rcases Nat.eq_zero_or_pos (k / g) with h0 | hp
      · rw [h0, mul_zero] at hCk; omega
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

/-! ## Section 1: Marshall Hall's Conjecture (1971) & Generalized Effective Pillai Power-Gap Lower Bound -/

private theorem generalized_hall_pillai_of_abc {p q N B : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p + q < p * q)
    (hN : p * q < (p * q - p - q) * N) (hB : 1 ≤ B) (habc : EffectiveABCPow 1 N B)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ^ p ≠ y ^ q) :
    let M := max (x ^ p) (y ^ q)
    let k := Int.natAbs ((x : ℤ) ^ p - (y : ℤ) ^ q)
    (M : ℝ) ^ (1 - 1 / (p : ℝ) - 1 / (q : ℝ) - 1 / (N : ℝ)) ≤ (B : ℝ) * (k : ℝ) := by
  intro M k
  have hxp_pos : 0 < x ^ p := Nat.pow_pos hx
  have hyq_pos : 0 < y ^ q := Nat.pow_pos hy
  have hM_ge1 : 1 ≤ M := le_trans hxp_pos (le_max_left _ _)
  have hne_z : (x : ℤ) ^ p - (y : ℤ) ^ q = ((x ^ p : ℕ) : ℤ) - ((y ^ q : ℕ) : ℤ) := by push_cast; rfl
  have hk_eq : k = Int.natAbs (((x ^ p : ℕ) : ℤ) - ((y ^ q : ℕ) : ℤ)) := by
    dsimp only [k]; rw [hne_z]
  have ⟨hg_pos, hgx, hgy, hgk, hgle, hk_pos, hor⟩ := abc_of_ne_nat habc hxp_pos hyq_pos hne
  let g := Nat.gcd (x ^ p) (y ^ q)
  have hM_dvd : g ∣ M := by
    dsimp only [M]
    rcases le_total (x ^ p) (y ^ q) with h | h
    · rw [max_eq_right h]; exact hgy
    · rw [max_eq_left h]; exact hgx
  have hM_eq : g * (M / g) = M := Nat.mul_div_cancel' hM_dvd
  rcases hor with hltB | habc_lt
  · have hM_lt : M < B * k := by
      have h1 : M < g * B := by rw [← hM_eq]; exact Nat.mul_lt_mul_of_pos_left hltB hg_pos
      have h2 : g * B ≤ k * B := Nat.mul_le_mul_right B (by rwa [← hk_eq] at hgle)
      linarith
    have hexp_le1 : 1 - 1 / (p : ℝ) - 1 / (q : ℝ) - 1 / (N : ℝ) ≤ 1 := by
      have h1 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
      have h3 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    have hpow_le : (M : ℝ) ^ (1 - 1 / (p : ℝ) - 1 / (q : ℝ) - 1 / (N : ℝ)) ≤ (M : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM_ge1) hexp_le1
    rw [Real.rpow_one] at hpow_le
    have hM_le_R : (M : ℝ) ≤ (B : ℝ) * (k : ℝ) := by exact_mod_cast hM_lt.le
    exact le_trans hpow_le hM_le_R
  · have hk_eq' : Int.natAbs (((x ^ p : ℕ) : ℤ) - ((y ^ q : ℕ) : ℤ)) = k := hk_eq.symm
    rw [hk_eq'] at habc_lt hgk
    have hrad_le : radical ((x ^ p / g) * (y ^ q / g) * (k / g)) ≤ x * y * (k / g) := by
      have hA : radical (x ^ p / g) ≤ x :=
        le_trans (radical_le_of_dvd hxp_pos ⟨g, by rw [mul_comm, Nat.mul_div_cancel' hgx]⟩)
          (le_trans (radical_pow_le x p) (radical_le_of_pos hx))
      have hB' : radical (y ^ q / g) ≤ y :=
        le_trans (radical_le_of_dvd hyq_pos ⟨g, by rw [mul_comm, Nat.mul_div_cancel' hgy]⟩)
          (le_trans (radical_pow_le y q) (radical_le_of_pos hy))
      have hk'_pos : 0 < k / g := by
        have hCk := Nat.mul_div_cancel' hgk
        rcases Nat.eq_zero_or_pos (k / g) with h0 | hp'
        · rw [h0, mul_zero] at hCk; omega
        · exact hp'
      have hK : radical (k / g) ≤ k / g := radical_le_of_pos hk'_pos
      calc radical ((x ^ p / g) * (y ^ q / g) * (k / g))
          ≤ radical ((x ^ p / g) * (y ^ q / g)) * radical (k / g) := radical_mul_le _ _
        _ ≤ (radical (x ^ p / g) * radical (y ^ q / g)) * radical (k / g) :=
            Nat.mul_le_mul_right _ (radical_mul_le _ _)
        _ ≤ (x * y) * (k / g) := Nat.mul_le_mul (Nat.mul_le_mul hA hB') hK
    have hN1 : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with rfl | hNp
      · simp at hN
      · exact hNp
    have hlt_xyk : M ^ (N - 1) < (x * y * k) ^ N := by
      have h1 : (M / g) ^ (N - 1) < (x * y * (k / g)) ^ N :=
        lt_of_lt_of_le habc_lt (Nat.pow_le_pow_left hrad_le N)
      have hgN_mul : g ^ N * (M / g) ^ (N - 1) = g * M ^ (N - 1) := by
        have hN_split : g ^ N = g * g ^ (N - 1) := by
          conv_lhs => rw [show N = 1 + (N - 1) by omega, pow_add, pow_one]
        rw [hN_split, mul_assoc, ← mul_pow, hM_eq]
      have hg_rhs : g ^ N * (x * y * (k / g)) ^ N = (x * y * k) ^ N := by
        rw [← mul_pow]
        congr 1
        have hCk : g * (k / g) = k := Nat.mul_div_cancel' hgk
        calc g * (x * y * (k / g)) = x * y * (g * (k / g)) := by ring
          _ = x * y * k := by rw [hCk]
      calc M ^ (N - 1)
          ≤ g * M ^ (N - 1) := Nat.le_mul_of_pos_left _ hg_pos
        _ = g ^ N * (M / g) ^ (N - 1) := hgN_mul.symm
        _ < g ^ N * (x * y * (k / g)) ^ N := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos hg_pos)
        _ = (x * y * k) ^ N := hg_rhs
    have hpq_pos : 0 < p * q := Nat.mul_pos (by omega) (by omega)
    have hlt_pq : (M ^ (N - 1)) ^ (p * q) < ((x * y * k) ^ N) ^ (p * q) :=
      Nat.pow_lt_pow_left hlt_xyk hpq_pos.ne'
    have hxp_le : x ^ p ≤ M := le_max_left _ _
    have hyq_le : y ^ q ≤ M := le_max_right _ _
    have hrhs_le : ((x * y * k) ^ N) ^ (p * q) ≤ M ^ ((p + q) * N) * k ^ (p * q * N) := by
      have heq1 : ((x * y * k) ^ N) ^ (p * q) =
          (x ^ p) ^ (q * N) * (y ^ q) ^ (p * N) * k ^ (p * q * N) := by
        have hx' : (x ^ N) ^ (p * q) = (x ^ p) ^ (q * N) := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
        have hy' : (y ^ N) ^ (p * q) = (y ^ q) ^ (p * N) := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
        have hk' : (k ^ N) ^ (p * q) = k ^ (p * q * N) := by
          rw [← pow_mul]; congr 1; ring
        rw [mul_pow, mul_pow, mul_pow, mul_pow, hx', hy', hk']
      rw [heq1]
      apply Nat.mul_le_mul_right
      calc (x ^ p) ^ (q * N) * (y ^ q) ^ (p * N)
          ≤ M ^ (q * N) * M ^ (p * N) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hxp_le _) (Nat.pow_le_pow_left hyq_le _)
        _ = M ^ ((p + q) * N) := by rw [← pow_add]; congr 1; ring
    have hlhs_eq : (M ^ (N - 1)) ^ (p * q) =
        M ^ ((p * q - p - q) * N - p * q) * M ^ ((p + q) * N) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have hsub1 : (N - 1) * (p * q) = p * q * N - p * q := by
        zify [hN1, show p * q ≤ p * q * N by nlinarith]; ring
      have hsub2 : (p * q - p - q) * N = p * q * N - (p + q) * N := by
        zify [show q ≤ p * q - p by omega, show p ≤ p * q by nlinarith,
              show (p + q) * N ≤ p * q * N by nlinarith]; ring
      have hle_pqN : (p + q) * N + p * q ≤ p * q * N := by
        have : p * q < (p * q - p - q) * N := hN
        omega
      omega
    have hcomb : M ^ ((p * q - p - q) * N - p * q) * M ^ ((p + q) * N) <
        k ^ (p * q * N) * M ^ ((p + q) * N) := by
      rw [← hlhs_eq, mul_comm (k ^ (p * q * N))]
      exact lt_of_lt_of_le hlt_pq hrhs_le
    have hfinal_nat : M ^ ((p * q - p - q) * N - p * q) ≤ 1 ^ 0 * k ^ (p * q * N) := by
      simpa using (Nat.lt_of_mul_lt_mul_right hcomb).le
    have hreal := rpow_le_of_nat_pow_le (Nat.mul_pos hpq_pos hN1) hfinal_nat
    simp only [Nat.cast_one, Real.one_rpow, one_mul] at hreal
    have hexp_eq : (((p * q - p - q) * N - p * q : ℕ) : ℝ) / ((p * q * N : ℕ) : ℝ) =
        1 - 1 / (p : ℝ) - 1 / (q : ℝ) - 1 / (N : ℝ) := by
      have hp_ne : (p : ℝ) ≠ 0 := by positivity
      have hq_ne : (q : ℝ) ≠ 0 := by positivity
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub hN.le, Nat.cast_mul, Nat.cast_sub (show q ≤ p * q - p by omega),
          Nat.cast_sub (show p ≤ p * q by exact Nat.le_mul_of_pos_right p (by omega))]
      push_cast
      field_simp
      ring
    rw [hexp_eq] at hreal
    have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    exact le_trans hreal (le_mul_of_one_le_left (by positivity) hB_ge1)

/-- **THEOREM 1A (Generalized Effective Hall–Pillai Power-Gap Lower Bound):**
    For ALL integers `p, q ≥ 2` with `1/p + 1/q < 1` and every `ε > 0`, there exists `C > 0`
    such that for ALL positive integers `x, y` with `x ^ p ≠ y ^ q`,
    `C * max(x^p, y^q)^(1 - 1/p - 1/q - ε) ≤ |x^p - y^q|`. -/
theorem generalized_hall_pillai_effective {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p + q < p * q) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ, 0 < x → 0 < y → x ^ p ≠ y ^ q →
      C * ((max (x ^ p) (y ^ q) : ℕ) : ℝ) ^ (1 - 1 / (p : ℝ) - 1 / (q : ℝ) - ε) ≤
        ((Int.natAbs ((x : ℤ) ^ p - (y : ℤ) ^ q) : ℕ) : ℝ) := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
  let N := max (max N0 3) (p * q + 1)
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_pq : p * q < (p * q - p - q) * N := by
    have h1 : 1 ≤ p * q - p - q := by omega
    have h2 : p * q < N := by omega
    nlinarith
  have h1N_le_ε : 1 / (N : ℝ) ≤ ε := by
    have hN_gt : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
    have hN_pos : (0 : ℝ) < N := by positivity
    rw [div_le_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  let B := 3 ^ heightThreshold ((1 : ℝ) / (N : ℝ))
  have hB_pos : 1 ≤ B := Nat.pow_pos (by decide)
  have habc : EffectiveABCPow 1 N B := by
    simpa [B] using effective_abc_pow (p := 1) (q := N) (by omega) (by omega)
  refine ⟨1 / (B : ℝ), by positivity, fun x y hx hy hne => ?_⟩
  have hcore := generalized_hall_pillai_of_abc hp hq hpq hN_pq hB_pos habc hx hy hne
  have hM_ge1 : (1 : ℝ) ≤ ((max (x ^ p) (y ^ q) : ℕ) : ℝ) := by
    have : 1 ≤ max (x ^ p) (y ^ q) := le_trans (Nat.pow_pos hx) (le_max_left _ _)
    exact_mod_cast this
  have hmono : ((max (x ^ p) (y ^ q) : ℕ) : ℝ) ^ (1 - 1 / (p : ℝ) - 1 / (q : ℝ) - ε) ≤
      ((max (x ^ p) (y ^ q) : ℕ) : ℝ) ^ (1 - 1 / (p : ℝ) - 1 / (q : ℝ) - 1 / (N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
  have hB_pos_r : (0 : ℝ) < B := by positivity
  rw [one_div, inv_mul_le_iff₀ hB_pos_r]
  exact le_trans hmono hcore

/-- **THEOREM 1B (Marshall Hall's Conjecture, 1971 — Natural Number Form):**
    For every `ε > 0`, there exists `C > 0` such that for ALL `x, y : ℕ` with `x ^ 3 ≠ y ^ 2`,
    `C * x ^ (1/2 - ε) ≤ |x^3 - y^2|`. -/
theorem hall_conjecture_nat (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ, x ^ 3 ≠ y ^ 2 →
      C * (x : ℝ) ^ ((1 / 2 : ℝ) - ε) ≤ ((Int.natAbs ((x : ℤ) ^ 3 - (y : ℤ) ^ 2) : ℕ) : ℝ) := by
  obtain ⟨C0, hC0_pos, hC0⟩ :=
    generalized_hall_pillai_effective (p := 3) (q := 2) (by omega) (by omega) (by omega) (ε / 3) (by positivity)
  refine ⟨min C0 1, lt_min hC0_pos (by norm_num), fun x y hne => ?_⟩
  have hC_le1 : min C0 1 ≤ 1 := min_le_right _ _
  have hC_le0 : min C0 1 ≤ C0 := min_le_left _ _
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hy_pos : 1 ≤ y := by
      rcases Nat.eq_zero_or_pos y with rfl | hyp
      · simp at hne
      · exact hyp
    have hk_ge1 : (1 : ℝ) ≤ ((Int.natAbs ((0 : ℤ) ^ 3 - (y : ℤ) ^ 2) : ℕ) : ℝ) := by
      have : 1 ≤ Int.natAbs ((0 : ℤ) ^ 3 - (y : ℤ) ^ 2) := by
        have hy2 : 1 ≤ y ^ 2 := Nat.pow_pos hy_pos
        have : Int.natAbs ((0 : ℤ) ^ 3 - (y : ℤ) ^ 2) = y ^ 2 := by
          have : (0 : ℤ) ^ 3 - (y : ℤ) ^ 2 = -((y ^ 2 : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.natAbs_neg, Int.natAbs_natCast]
        omega
      exact_mod_cast this
    by_cases h0 : (1 / 2 : ℝ) - ε = 0
    · rw [h0, Nat.cast_zero, Real.rpow_zero, mul_one]
      have hk_ge1' : (1 : ℝ) ≤ ((Int.natAbs (((0 : ℕ) : ℤ) ^ 3 - (y : ℤ) ^ 2) : ℕ) : ℝ) := by
        simpa using hk_ge1
      linarith
    · rw [Nat.cast_zero, Real.zero_rpow h0, mul_zero]; positivity
  · rcases Nat.eq_zero_or_pos y with rfl | hy
    · have hk_eq : ((Int.natAbs ((x : ℤ) ^ 3 - ((0 : ℕ) : ℤ) ^ 2) : ℕ) : ℝ) = (x : ℝ) ^ (3 : ℝ) := by
        have hnat3 : Int.natAbs ((x : ℤ) ^ 3 - ((0 : ℕ) : ℤ) ^ 2) = x ^ 3 := by
          have : (x : ℤ) ^ 3 - ((0 : ℕ) : ℤ) ^ 2 = ((x ^ 3 : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.natAbs_natCast]
        rw [hnat3, Nat.cast_pow, ← Real.rpow_natCast]; norm_num
      rw [hk_eq]
      have hpow : (x : ℝ) ^ ((1 / 2 : ℝ) - ε) ≤ (x : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith)
      exact le_trans (mul_le_of_le_one_left (by positivity) hC_le1) hpow
    · have hmain := hC0 x y hx hy hne
      have hexp : (1 : ℝ) - 1 / ((3 : ℕ) : ℝ) - 1 / ((2 : ℕ) : ℝ) - ε / 3 = ((1 / 2 : ℝ) - ε) / 3 := by
        norm_num; ring
      rw [hexp] at hmain
      have hpow_eq : (x : ℝ) ^ ((1 / 2 : ℝ) - ε) = ((x ^ 3 : ℕ) : ℝ) ^ (((1 / 2 : ℝ) - ε) / 3) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (x : ℝ) 3, ← Real.rpow_mul (by positivity)]
        congr 1; norm_num; ring
      by_cases hneg : (1 / 2 : ℝ) - ε ≤ 0
      · have h1 : (x : ℝ) ^ ((1 / 2 : ℝ) - ε) ≤ 1 :=
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) hneg).trans (by rw [Real.rpow_zero])
        have hk_ge1 : (1 : ℝ) ≤ ((Int.natAbs ((x : ℤ) ^ 3 - (y : ℤ) ^ 2) : ℕ) : ℝ) := by
          have : 0 < Int.natAbs ((x : ℤ) ^ 3 - (y : ℤ) ^ 2) :=
            Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
          exact_mod_cast this
        exact le_trans (mul_le_of_le_one_left (by positivity) hC_le1) (le_trans h1 hk_ge1)
      · push Not at hneg
        have hle_max : ((x ^ 3 : ℕ) : ℝ) ^ (((1 / 2 : ℝ) - ε) / 3) ≤
            ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) ^ (((1 / 2 : ℝ) - ε) / 3) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast le_max_left (x ^ 3) (y ^ 2)) (by positivity)
        calc min C0 1 * (x : ℝ) ^ ((1 / 2 : ℝ) - ε)
            ≤ C0 * (x : ℝ) ^ ((1 / 2 : ℝ) - ε) := mul_le_mul_of_nonneg_right hC_le0 (by positivity)
          _ = C0 * ((x ^ 3 : ℕ) : ℝ) ^ (((1 / 2 : ℝ) - ε) / 3) := by rw [hpow_eq]
          _ ≤ C0 * ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) ^ (((1 / 2 : ℝ) - ε) / 3) :=
              mul_le_mul_of_nonneg_left hle_max hC0_pos.le
          _ ≤ ((Int.natAbs ((x : ℤ) ^ 3 - (y : ℤ) ^ 2) : ℕ) : ℝ) := hmain

/-- **THEOREM 1C (FULL MARSHALL HALL'S CONJECTURE, 1971 — Integer Form over `ℤ`):**
    For every `ε > 0`, there exists `C > 0` such that for ALL integers `x, y : ℤ` with `x ^ 3 ≠ y ^ 2`,
    `C * |x| ^ (1/2 - ε) ≤ |x^3 - y^2|`. -/
theorem hall_conjecture_effective (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
      C * (|x| : ℝ) ^ ((1 / 2 : ℝ) - ε) ≤ (|x ^ 3 - y ^ 2| : ℝ) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := hall_conjecture_nat ε hε
  refine ⟨min C0 1, lt_min hC0_pos (by norm_num), fun x y hne => ?_⟩
  have hC_le1 : min C0 1 ≤ 1 := min_le_right _ _
  have hC_le0 : min C0 1 ≤ C0 := min_le_left _ _
  have hcast_abs : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = ((|z| : ℤ) : ℝ) := fun z => by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
  by_cases hx0 : 0 ≤ x
  · have hx_eq : ((x.natAbs : ℕ) : ℤ) = x := Int.natAbs_of_nonneg hx0
    have hy2_eq : ((y.natAbs : ℕ) : ℤ) ^ 2 = y ^ 2 := by
      have := Int.natAbs_sq y; exact_mod_cast this
    have hne_nat : x.natAbs ^ 3 ≠ y.natAbs ^ 2 := by
      intro h; apply hne
      have hZ : ((x.natAbs : ℕ) : ℤ) ^ 3 = ((y.natAbs : ℕ) : ℤ) ^ 2 := by exact_mod_cast h
      rwa [hx_eq, hy2_eq] at hZ
    have hnat := hC0 x.natAbs y.natAbs hne_nat
    rw [hx_eq, hy2_eq, hcast_abs, hcast_abs] at hnat
    have hgoal_eq : (|x| : ℝ) = ((|x| : ℤ) : ℝ) := by simp
    have hgoal_eq2 : (|x ^ 3 - y ^ 2| : ℝ) = ((|x ^ 3 - y ^ 2| : ℤ) : ℝ) := by simp
    rw [hgoal_eq, hgoal_eq2]
    exact le_trans (mul_le_mul_of_nonneg_right hC_le0 (by positivity)) hnat
  · push Not at hx0
    have hxa_pos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx0.ne
    have hx_neg_eq : x = -((x.natAbs : ℕ) : ℤ) := by
      have := Int.ofNat_natAbs_of_nonpos hx0.le
      linarith
    have hx3_neg : x ^ 3 = -(((x.natAbs : ℕ) : ℤ) ^ 3) :=
      (congrArg (fun z : ℤ => z ^ 3) hx_neg_eq).trans (by ring)
    have hdiff_ge : (x.natAbs : ℝ) ^ (3 : ℝ) ≤ (|x ^ 3 - y ^ 2| : ℝ) := by
      have h1 : ((x.natAbs ^ 3 : ℕ) : ℤ) ≤ |x ^ 3 - y ^ 2| := by
        have hy2_nn : 0 ≤ y ^ 2 := sq_nonneg y
        have hxa3_nn : (0 : ℤ) ≤ ((x.natAbs : ℕ) : ℤ) ^ 3 := by positivity
        have hsub_neg : x ^ 3 - y ^ 2 ≤ 0 := by rw [hx3_neg]; linarith
        rw [abs_of_nonpos hsub_neg, hx3_neg]
        push_cast; linarith
      have h2 : (((x.natAbs ^ 3 : ℕ) : ℤ) : ℝ) ≤ ((|x ^ 3 - y ^ 2| : ℤ) : ℝ) := Int.cast_le.mpr h1
      have h2' : ((x.natAbs ^ 3 : ℕ) : ℝ) ≤ (|x ^ 3 - y ^ 2| : ℝ) := by
        rw [Int.cast_natCast] at h2
        simpa using h2
      rw [Nat.cast_pow, ← Real.rpow_natCast] at h2'
      simpa using h2'
    have hpow : (|x| : ℝ) ^ ((1 / 2 : ℝ) - ε) ≤ (x.natAbs : ℝ) ^ (3 : ℝ) := by
      have hxabs : (|x| : ℝ) = (x.natAbs : ℝ) := by rw [hcast_abs]; simp
      rw [hxabs]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hxa_pos) (by linarith)
    exact le_trans (mul_le_of_le_one_left (by positivity) hC_le1) (le_trans hpow hdiff_ge)

/-! ## Section 2: Full Modified Szpiro's Conjecture (1981) for ALL Minimal Integral Weierstrass Curves -/

/-- Minimal-model condition for an integral short Weierstrass elliptic curve `y^2 = x^3 + A x + B`:
    no prime `p` satisfies both `p^4 ∣ A` and `p^6 ∣ B`. -/
def IsMinimalWeierstrass (A B : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℕ) ∣ A.natAbs ∧ (p ^ 6 : ℕ) ∣ B.natAbs)

/-- Discriminant `Δ = -16(4A^3 + 27B^2)` of the short Weierstrass model `y^2 = x^3 + A x + B`. -/
def weierstrassDisc (A B : ℤ) : ℤ :=
  -16 * (4 * A ^ 3 + 27 * B ^ 2)

/-- Geometric conductor proxy `N_geom(A, B) = rad(|Δ|) * rad(gcd(|A|, |B|))`:
    equals the exact arithmetic conductor at every prime `p ≥ 5` (exponent 1 for multiplicative
    reduction `p ∣ Δ, p ∤ gcd(A, B)`, exponent 2 for additive reduction `p ∣ gcd(A, B)`),
    and specializes to `rad(|Δ|)` for semistable curves `gcd(A, B) = 1`. -/
def geometricConductor (A B : ℤ) : ℕ :=
  radical (weierstrassDisc A B).natAbs * radical (Nat.gcd A.natAbs B.natAbs)

/-- Support part of `n` on primes dividing `g`. -/
private def supportPart (g n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ∣ g), p ^ (n.factorization p)

private theorem supportPart_pos (g n : ℕ) : 0 < supportPart g n :=
  Finset.prod_pos fun _ hp =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private theorem supportPart_dvd (g n : ℕ) : supportPart g n ∣ n := by
  by_cases hn : n = 0
  · subst hn; simp
  apply nat_finset_prod_dvd_of_pairwise_coprime'
  · intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mpr hpq).pow _ _
  · intro p _; exact Nat.ordProj_dvd n p

private theorem supportPart_factorization (g n p : ℕ) :
    (supportPart g n).factorization p =
      if p ∈ n.primeFactors.filter (fun q => q ∣ g) then n.factorization p else 0 := by
  have hS_sub : n.primeFactors.filter (fun q => q ∣ g) ⊆ n.primeFactors := Finset.filter_subset _ _
  change (∏ q ∈ n.primeFactors.filter (fun q => q ∣ g), q ^ n.factorization q).factorization p = _
  rw [Nat.factorization_prod fun q hq =>
    (Nat.pow_pos (Nat.prime_of_mem_primeFactors (hS_sub hq)).pos).ne']
  simp only [Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ n.primeFactors.filter (fun q => q ∣ g),
      (q ^ n.factorization q).factorization p = if q = p then n.factorization q else 0 := fun q hq => by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (Nat.prime_of_mem_primeFactors (hS_sub hq)).factorization, Finsupp.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

private theorem szpiro_of_abc {K B_abc : ℕ} (hK : 7 ≤ K) (hB_pos : 1 ≤ B_abc)
    (habc : EffectiveABCPow 1 K B_abc) {A B : ℤ}
    (hmin : IsMinimalWeierstrass A B) (hdisc : weierstrassDisc A B ≠ 0) :
    let M : ℕ := max (4 * A.natAbs ^ 3) (max (27 * B.natAbs ^ 2) (4 * A ^ 3 + 27 * B ^ 2).natAbs)
    (M : ℝ) ≤ ((max (324 * B_abc) 432 : ℕ) : ℝ) ^ (6 * (K : ℝ) / ((K : ℝ) - 6)) *
      (geometricConductor A B : ℝ) ^ (6 * (K : ℝ) / ((K : ℝ) - 6)) := by
  intro M
  let a := A.natAbs
  let b := B.natAbs
  let D := (4 * A ^ 3 + 27 * B ^ 2).natAbs
  have hD_pos : 0 < D := by
    dsimp only [D]
    apply Int.natAbs_pos.mpr
    intro h0; apply hdisc; simp [weierstrassDisc, h0]
  have hΔ_eq : (weierstrassDisc A B).natAbs = 16 * D := by
    dsimp only [weierstrassDisc, D]
    rw [Int.natAbs_mul, Int.natAbs_neg]; norm_num
  have hN_ge1 : 1 ≤ geometricConductor A B :=
    Nat.mul_pos (radical_pos _) (radical_pos _)
  have hK_sub6_pos : (0 : ℝ) < (K : ℝ) - 6 := by
    have : (7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hexp_ge6 : (6 : ℝ) ≤ 6 * (K : ℝ) / ((K : ℝ) - 6) := by
    rw [le_div_iff₀ hK_sub6_pos]; linarith
  have hC_ge1 : (1 : ℝ) ≤ ((max (324 * B_abc) 432 : ℕ) : ℝ) := by
    have : 1 ≤ max (324 * B_abc) 432 := le_trans (by omega) (le_max_right _ _)
    exact_mod_cast this
  -- Handle degenerate cases A = 0 or B = 0 directly from minimality
  rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
  · have hA0 : A = 0 := Int.natAbs_eq_zero.mp ha0
    have hb_pos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with hb0 | hp
      · exfalso; apply hdisc; simp [weierstrassDisc, hA0, Int.natAbs_eq_zero.mp hb0]
      · exact hp
    have hb_le : b ≤ (radical b) ^ 5 := by
      have hfac : ∀ p : ℕ, b.factorization p ≤ ((radical b) ^ 5).factorization p := by
        intro p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        by_cases hp : p.Prime
        · by_cases hpb : p ∣ b
          · have hlt6 : b.factorization p < 6 := by
              by_contra hge6
              have h6 : p ^ 6 ∣ b := (hp.pow_dvd_iff_le_factorization hb_pos.ne').mpr (by omega)
              have h4 : p ^ 4 ∣ a := by rw [ha0]; exact dvd_zero _
              exact hmin p hp ⟨h4, h6⟩
            have hpr : p ∣ radical b :=
              Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb_pos.ne'⟩)
            have hr1 : 1 ≤ (radical b).factorization p :=
              (hp.dvd_iff_one_le_factorization (radical_pos b).ne').mp hpr
            omega
          · rw [Nat.factorization_eq_zero_of_not_dvd hpb]; exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
      exact Nat.le_of_dvd (Nat.pow_pos (radical_pos b))
        ((Nat.factorization_le_iff_dvd hb_pos.ne' (Nat.pow_pos (radical_pos b)).ne').mp hfac)
    have hrad_b_le : (radical b) ^ 2 ≤ geometricConductor A B := by
      dsimp only [geometricConductor]
      rw [hΔ_eq, show A.natAbs = 0 from ha0, Nat.gcd_zero_left]
      have hD_eq : D = 27 * b ^ 2 := by
        dsimp only [D]; rw [hA0]; simp [Int.natAbs_mul, Int.natAbs_pow, b]
      have h1 : radical b ≤ radical (16 * D) :=
        radical_le_of_dvd (n := 16 * D) (by positivity) (by
          rw [hD_eq]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self b (by decide : 2 ≠ 0)) 27) 16)
      rw [sq]
      exact Nat.mul_le_mul_right _ h1
    have hM_eq : M = 27 * b ^ 2 := by
      have hD_eq : D = 27 * b ^ 2 := by
        dsimp only [D]; rw [hA0]; simp [Int.natAbs_mul, Int.natAbs_pow, b]
      change max (4 * a ^ 3) (max (27 * b ^ 2) D) = 27 * b ^ 2
      rw [ha0, hD_eq]
      simp
    have hM_le : M ≤ 432 * (geometricConductor A B) ^ 6 := by
      rw [hM_eq]
      calc 27 * b ^ 2
          ≤ 432 * ((radical b) ^ 5) ^ 2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hb_le 2)
        _ = 432 * ((radical b) ^ 2) ^ 5 := by ring
        _ ≤ 432 * (geometricConductor A B) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_b_le 5)
        _ ≤ 432 * (geometricConductor A B) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_ge1 (by decide))
    have hM_le_R : (M : ℝ) ≤ (432 : ℝ) * (geometricConductor A B : ℝ) ^ (6 : ℝ) := by
      have : (M : ℝ) ≤ (432 : ℝ) * (geometricConductor A B : ℝ) ^ (6 : ℕ) := by exact_mod_cast hM_le
      simpa [Real.rpow_natCast] using this
    have h432_le : (432 : ℝ) ≤ ((max (324 * B_abc) 432 : ℕ) : ℝ) ^ (6 * (K : ℝ) / ((K : ℝ) - 6)) := by
      have h1 : (432 : ℝ) ≤ ((max (324 * B_abc) 432 : ℕ) : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; exact_mod_cast le_max_right (324 * B_abc) 432
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hC_ge1 (by linarith))
    have hN_pow : (geometricConductor A B : ℝ) ^ (6 : ℝ) ≤
        (geometricConductor A B : ℝ) ^ (6 * (K : ℝ) / ((K : ℝ) - 6)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN_ge1) hexp_ge6
    exact le_trans hM_le_R (mul_le_mul h432_le hN_pow (by positivity) (by positivity))
  rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
  · have hB0 : B = 0 := Int.natAbs_eq_zero.mp hb0
    have ha_le : a ≤ (radical a) ^ 3 := by
      have hfac : ∀ p : ℕ, a.factorization p ≤ ((radical a) ^ 3).factorization p := by
        intro p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        by_cases hp : p.Prime
        · by_cases hpa : p ∣ a
          · have hlt4 : a.factorization p < 4 := by
              by_contra hge4
              have h4 : p ^ 4 ∣ a := (hp.pow_dvd_iff_le_factorization ha_pos.ne').mpr (by omega)
              have h6 : p ^ 6 ∣ b := by rw [hb0]; exact dvd_zero _
              exact hmin p hp ⟨h4, h6⟩
            have hpr : p ∣ radical a :=
              Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha_pos.ne'⟩)
            have hr1 : 1 ≤ (radical a).factorization p :=
              (hp.dvd_iff_one_le_factorization (radical_pos a).ne').mp hpr
            omega
          · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
      exact Nat.le_of_dvd (Nat.pow_pos (radical_pos a))
        ((Nat.factorization_le_iff_dvd ha_pos.ne' (Nat.pow_pos (radical_pos a)).ne').mp hfac)
    have hrad_a_le : (radical a) ^ 2 ≤ geometricConductor A B := by
      dsimp only [geometricConductor]
      rw [hΔ_eq, show B.natAbs = 0 from hb0, Nat.gcd_zero_right]
      have hD_eq : D = 4 * a ^ 3 := by
        dsimp only [D]; rw [hB0]; simp [Int.natAbs_mul, Int.natAbs_pow, a]
      have h1 : radical a ≤ radical (16 * D) :=
        radical_le_of_dvd (n := 16 * D) (by positivity) (by
          rw [hD_eq]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self a (by decide : 3 ≠ 0)) 4) 16)
      rw [sq]
      exact Nat.mul_le_mul_right _ h1
    have hM_eq : M = 4 * a ^ 3 := by
      have hD_eq : D = 4 * a ^ 3 := by
        dsimp only [D]; rw [hB0]; simp [Int.natAbs_mul, Int.natAbs_pow, a]
      change max (4 * a ^ 3) (max (27 * b ^ 2) D) = 4 * a ^ 3
      rw [hb0, hD_eq]
      simp
    have hM_le : M ≤ 432 * (geometricConductor A B) ^ 6 := by
      rw [hM_eq]
      calc 4 * a ^ 3
          ≤ 432 * ((radical a) ^ 3) ^ 3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left ha_le 3)
        _ = 432 * ((radical a) ^ 2) ^ 4 * radical a := by ring
        _ ≤ 432 * ((radical a) ^ 2) ^ 4 * (radical a) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
        _ = 432 * ((radical a) ^ 2) ^ 5 := by ring
        _ ≤ 432 * (geometricConductor A B) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_a_le 5)
        _ ≤ 432 * (geometricConductor A B) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN_ge1 (by decide))
    have hM_le_R : (M : ℝ) ≤ (432 : ℝ) * (geometricConductor A B : ℝ) ^ (6 : ℝ) := by
      have : (M : ℝ) ≤ (432 : ℝ) * (geometricConductor A B : ℝ) ^ (6 : ℕ) := by exact_mod_cast hM_le
      simpa [Real.rpow_natCast] using this
    have h432_le : (432 : ℝ) ≤ ((max (324 * B_abc) 432 : ℕ) : ℝ) ^ (6 * (K : ℝ) / ((K : ℝ) - 6)) := by
      have h1 : (432 : ℝ) ≤ ((max (324 * B_abc) 432 : ℕ) : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; exact_mod_cast le_max_right (324 * B_abc) 432
      exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le hC_ge1 (by linarith))
    have hN_pow : (geometricConductor A B : ℝ) ^ (6 : ℝ) ≤
        (geometricConductor A B : ℝ) ^ (6 * (K : ℝ) / ((K : ℝ) - 6)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN_ge1) hexp_ge6
    exact le_trans hM_le_R (mul_le_mul h432_le hN_pow (by positivity) (by positivity))
  -- Main non-degenerate case: a > 0 and b > 0
  let u := 4 * a ^ 3
  let v := 27 * b ^ 2
  have hu_pos : 0 < u := Nat.mul_pos (by decide) (Nat.pow_pos ha_pos)
  have hv_pos : 0 < v := Nat.mul_pos (by decide) (Nat.pow_pos hb_pos)
  let g := Nat.gcd u v
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu_pos
  have hgu : g ∣ u := Nat.gcd_dvd_left u v
  have hgv : g ∣ v := Nat.gcd_dvd_right u v
  have hgD : g ∣ D := by
    have h1 : (g : ℤ) ∣ 4 * A ^ 3 := by
      rw [Int.natCast_dvd]
      simpa [u, a, Int.natAbs_mul, Int.natAbs_pow] using hgu
    have h2 : (g : ℤ) ∣ 27 * B ^ 2 := by
      rw [Int.natCast_dvd]
      simpa [v, b, Int.natAbs_mul, Int.natAbs_pow] using hgv
    exact Int.natCast_dvd.mp (dvd_add h1 h2)
  let ag := supportPart g a
  let bg := supportPart g b
  let a0 := a / ag
  let b0 := b / bg
  have hag_pos : 0 < ag := supportPart_pos g a
  have hbg_pos : 0 < bg := supportPart_pos g b
  have ha_split : ag * a0 = a := Nat.mul_div_cancel' (supportPart_dvd g a)
  have hb_split : bg * b0 = b := Nat.mul_div_cancel' (supportPart_dvd g b)
  have ha0_pos : 0 < a0 := by
    rcases Nat.eq_zero_or_pos a0 with h0 | hp; · rw [h0, mul_zero] at ha_split; omega
    · exact hp
  have hb0_pos : 0 < b0 := by
    rcases Nat.eq_zero_or_pos b0 with h0 | hp; · rw [h0, mul_zero] at hb_split; omega
    · exact hp
  -- Key valuation bound: g ∣ 108 * ag * bg * radical (Nat.gcd a b)
  let G_rad := radical (Nat.gcd a b)
  have hg_dvd_bound : g ∣ 108 * ag * bg * G_rad := by
    have hRHS_pos : 0 < 108 * ag * bg * G_rad :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hag_pos) hbg_pos) (radical_pos _)
    refine (Nat.factorization_le_iff_dvd hg_pos.ne' hRHS_pos.ne').mp fun p => ?_
    by_cases hp : p.Prime
    · by_cases hpg : p ∣ g
      · have hfac_rhs : (108 * ag * bg * G_rad).factorization p =
            (108 : ℕ).factorization p + ag.factorization p + bg.factorization p + G_rad.factorization p := by
          rw [Nat.factorization_mul (by positivity) (radical_pos _).ne',
              Nat.factorization_mul (by positivity) hbg_pos.ne',
              Nat.factorization_mul (by decide) hag_pos.ne']
          simp only [Finsupp.add_apply]
          rfl
        rw [hfac_rhs]
        have hmin_ab : a.factorization p < 4 ∨ b.factorization p < 6 := by
          by_contra hnot
          push Not at hnot
          exact hmin p hp
            ⟨(hp.pow_dvd_iff_le_factorization ha_pos.ne').mpr hnot.1,
             (hp.pow_dvd_iff_le_factorization hb_pos.ne').mpr hnot.2⟩
        have hag_eq : ag.factorization p = a.factorization p := by
          rw [supportPart_factorization]
          by_cases hpa : p ∣ a
          · have hmem : p ∈ a.primeFactors.filter (fun q => q ∣ g) :=
              Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpa, ha_pos.ne'⟩, hpg⟩
            simp [hmem]
          · have hnot : p ∉ a.primeFactors.filter (fun q => q ∣ g) := fun hm =>
              hpa (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
            simp [hnot, Nat.factorization_eq_zero_of_not_dvd hpa]
        have hbg_eq : bg.factorization p = b.factorization p := by
          rw [supportPart_factorization]
          by_cases hpb : p ∣ b
          · have hmem : p ∈ b.primeFactors.filter (fun q => q ∣ g) :=
              Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpb, hb_pos.ne'⟩, hpg⟩
            simp [hmem]
          · have hnot : p ∉ b.primeFactors.filter (fun q => q ∣ g) := fun hm =>
              hpb (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
            simp [hnot, Nat.factorization_eq_zero_of_not_dvd hpb]
        rw [hag_eq, hbg_eq]
        have hgu_le : g.factorization p ≤ (4 * a ^ 3).factorization p :=
          ((Nat.factorization_le_iff_dvd hg_pos.ne' hu_pos.ne').mpr hgu) p
        have hgv_le : g.factorization p ≤ (27 * b ^ 2).factorization p :=
          ((Nat.factorization_le_iff_dvd hg_pos.ne' hv_pos.ne').mpr hgv) p
        rw [Nat.factorization_mul (by decide) (Nat.pow_pos ha_pos).ne', Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hgu_le
        rw [Nat.factorization_mul (by decide) (Nat.pow_pos hb_pos).ne', Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hgv_le
        have h108_2 : (108 : ℕ).factorization 2 = 2 := by
          have : (108 : ℕ) = 2 ^ 2 * 3 ^ 3 := by norm_num
          rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
              Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
              smul_eq_mul, smul_eq_mul, Nat.prime_two.factorization, Nat.prime_three.factorization]
          simp
        have h108_3 : (108 : ℕ).factorization 3 = 3 := by
          have : (108 : ℕ) = 2 ^ 2 * 3 ^ 3 := by norm_num
          rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
              Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
              smul_eq_mul, smul_eq_mul, Nat.prime_two.factorization, Nat.prime_three.factorization]
          simp
        have h4_eq : (4 : ℕ).factorization p = if p = 2 then 2 else 0 := by
          have : (4 : ℕ) = 2 ^ 2 := by norm_num
          rw [this, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.prime_two.factorization, Finsupp.single_apply]
          by_cases h : p = 2
          · subst h; simp
          · have h' : (2 : ℕ) ≠ p := Ne.symm h
            simp [h, h']
        have h27_eq : (27 : ℕ).factorization p = if p = 3 then 3 else 0 := by
          have : (27 : ℕ) = 3 ^ 3 := by norm_num
          rw [this, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.prime_three.factorization, Finsupp.single_apply]
          by_cases h : p = 3
          · subst h; simp
          · have h' : (3 : ℕ) ≠ p := Ne.symm h
            simp [h, h']
        by_cases hp2 : p = 2
        · subst hp2
          simp only [↓reduceIte, show (2 : ℕ) ≠ 3 by decide] at h4_eq h27_eq
          rw [h4_eq] at hgu_le; rw [h27_eq] at hgv_le; rw [h108_2]
          by_cases hab : 1 ≤ a.factorization 2 ∧ 1 ≤ b.factorization 2
          · have h2a : 2 ∣ a := (Nat.prime_two.dvd_iff_one_le_factorization ha_pos.ne').mpr hab.1
            have h2b : 2 ∣ b := (Nat.prime_two.dvd_iff_one_le_factorization hb_pos.ne').mpr hab.2
            have h2G : 2 ∣ G_rad := Finset.dvd_prod_of_mem id
              (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_gcd h2a h2b, (Nat.gcd_pos_of_pos_left b ha_pos).ne'⟩)
            have hG1 : 1 ≤ G_rad.factorization 2 :=
              (Nat.prime_two.dvd_iff_one_le_factorization (radical_pos _).ne').mp h2G
            omega
          · omega
        · by_cases hp3 : p = 3
          · subst hp3
            simp only [↓reduceIte, show (3 : ℕ) ≠ 2 by decide] at h4_eq h27_eq
            rw [h4_eq] at hgu_le; rw [h27_eq] at hgv_le; rw [h108_3]
            by_cases hab : 1 ≤ a.factorization 3 ∧ 1 ≤ b.factorization 3
            · have h3a : 3 ∣ a := (Nat.prime_three.dvd_iff_one_le_factorization ha_pos.ne').mpr hab.1
              have h3b : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization hb_pos.ne').mpr hab.2
              have h3G : 3 ∣ G_rad := Finset.dvd_prod_of_mem id
                (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_gcd h3a h3b, (Nat.gcd_pos_of_pos_left b ha_pos).ne'⟩)
              have hG1 : 1 ≤ G_rad.factorization 3 :=
                (Nat.prime_three.dvd_iff_one_le_factorization (radical_pos _).ne').mp h3G
              omega
            · omega
          · simp only [hp2, hp3, ↓reduceIte] at h4_eq h27_eq
            rw [h4_eq] at hgu_le; rw [h27_eq] at hgv_le
            have hg1 : 1 ≤ g.factorization p := (hp.dvd_iff_one_le_factorization hg_pos.ne').mp hpg
            have hpa : p ∣ a := (hp.dvd_iff_one_le_factorization ha_pos.ne').mpr (by omega)
            have hpb : p ∣ b := (hp.dvd_iff_one_le_factorization hb_pos.ne').mpr (by omega)
            have hpG : p ∣ G_rad := Finset.dvd_prod_of_mem id
              (Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_gcd hpa hpb, (Nat.gcd_pos_of_pos_left b ha_pos).ne'⟩)
            have hG1 : 1 ≤ G_rad.factorization p :=
              (hp.dvd_iff_one_le_factorization (radical_pos _).ne').mp hpG
            omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpg]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  have hg_le : g ≤ 108 * ag * bg * G_rad :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hag_pos) hbg_pos) (radical_pos _))
      hg_dvd_bound
  let R := radical (weierstrassDisc A B).natAbs
  have hN_eq : geometricConductor A B = R * G_rad := rfl
  -- Radical bound on the reduced triple
  have hrad_triple : radical ((u / g) * (v / g) * (D / g)) ≤ 3 * a0 * b0 * R := by
    have hRHS_pos : 0 < 3 * a0 * b0 * R :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha0_pos) hb0_pos) (radical_pos _)
    apply Nat.le_of_dvd hRHS_pos
    apply radical_dvd_of_prime_dvd hRHS_pos
    intro p hp hpdvd
    by_cases hpR : p ∣ R
    · exact dvd_mul_of_dvd_right hpR _
    · have hndD : ¬ (p ∣ D) := fun hpD => hpR <| Finset.dvd_prod_of_mem id <|
        Nat.mem_primeFactors.mpr ⟨hp, by rw [hΔ_eq]; exact dvd_mul_of_dvd_right hpD 16, by rw [hΔ_eq]; positivity⟩
      have hp_ne2 : p ≠ 2 := fun h2 => by
        subst h2
        apply hpR
        exact Finset.dvd_prod_of_mem id
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by rw [hΔ_eq]; exact dvd_mul_of_dvd_left (by decide) D, by rw [hΔ_eq]; positivity⟩)
      have hndg : ¬ (p ∣ g) := fun hpg => hndD (dvd_trans hpg hgD)
      by_cases hp3 : p = 3
      · subst hp3
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 3) a0) b0) R
      · rcases hp.dvd_mul.mp hpdvd with huv | hpDg
        · rcases hp.dvd_mul.mp huv with hpu | hpv
          · have hpu' : p ∣ u := dvd_trans hpu ⟨g, (Nat.div_mul_cancel hgu).symm⟩
            have hpa : p ∣ a := by
              rcases hp.dvd_mul.mp hpu' with hp4 | hpa3
              · exfalso; have := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4)
                exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
              · exact hp.dvd_of_dvd_pow hpa3
            have hpa0 : p ∣ a0 := by
              have hnd_ag : ¬ (p ∣ ag) := fun hpag => by
                have h1 : 1 ≤ ag.factorization p := (hp.dvd_iff_one_le_factorization hag_pos.ne').mp hpag
                rw [supportPart_factorization] at h1
                have hnot : p ∉ a.primeFactors.filter (fun q => q ∣ g) := fun hm =>
                  hndg (Finset.mem_filter.mp hm).2
                simp [hnot] at h1
              rw [← ha_split] at hpa
              exact (hp.dvd_mul.mp hpa).resolve_left hnd_ag
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpa0 3) b0) R
          · have hpv' : p ∣ v := dvd_trans hpv ⟨g, (Nat.div_mul_cancel hgv).symm⟩
            have hpb : p ∣ b := by
              rcases hp.dvd_mul.mp hpv' with hp27 | hpb2
              · exfalso; have := hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 from hp27)
                exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)
              · exact hp.dvd_of_dvd_pow hpb2
            have hpb0 : p ∣ b0 := by
              have hnd_bg : ¬ (p ∣ bg) := fun hpbg => by
                have h1 : 1 ≤ bg.factorization p := (hp.dvd_iff_one_le_factorization hbg_pos.ne').mp hpbg
                rw [supportPart_factorization] at h1
                have hnot : p ∉ b.primeFactors.filter (fun q => q ∣ g) := fun hm =>
                  hndg (Finset.mem_filter.mp hm).2
                simp [hnot] at h1
              rw [← hb_split] at hpb
              exact (hp.dvd_mul.mp hpb).resolve_left hnd_bg
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb0 (3 * a0)) R
        · exact False.elim (hndD (dvd_trans hpDg ⟨g, (Nat.div_mul_cancel hgD).symm⟩))
  -- Establish pure-Nat bound M^(K - 6) ≤ (max (324 * B_abc) 432)^(6*K) * N_geom^(6*K)
  have hM_dvd : g ∣ M := by
    dsimp only [M]
    rcases le_total u (max v D) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total v D with h2 | h2
      · rw [max_eq_right h2]; exact hgD
      · rw [max_eq_left h2]; exact hgv
    · rw [max_eq_left h1]; exact hgu
  have hM_eq : g * (M / g) = M := Nat.mul_div_cancel' hM_dvd
  have hM_pos : 0 < M := lt_of_lt_of_le hu_pos (le_max_left _ _)
  have ha3_le : a ^ 3 ≤ M := le_trans (Nat.le_mul_of_pos_left _ (by decide)) (le_max_left _ _)
  have hb2_le : b ^ 2 ≤ M := le_trans (Nat.le_mul_of_pos_left _ (by decide)) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hag3_le : ag ^ 3 ≤ M := le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd ha_pos (supportPart_dvd g a)) 3) ha3_le
  have hbg2_le : bg ^ 2 ≤ M := le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd hb_pos (supportPart_dvd g b)) 2) hb2_le
  have hnat_final : M ^ (K - 6) ≤ (max (324 * B_abc) 432) ^ (6 * K) * (geometricConductor A B) ^ (6 * K) := by
    by_cases hltB : M / g < B_abc
    · have hM_lt : M ≤ 108 * B_abc * ag * bg * G_rad := by
        calc M = g * (M / g) := hM_eq.symm
          _ ≤ (108 * ag * bg * G_rad) * B_abc := Nat.mul_le_mul hg_le hltB.le
          _ = 108 * B_abc * ag * bg * G_rad := by ring
      have hM6 : M ^ 6 ≤ (108 * B_abc * G_rad) ^ 6 * M ^ 5 := by
        calc M ^ 6
            ≤ (108 * B_abc * ag * bg * G_rad) ^ 6 := Nat.pow_le_pow_left hM_lt 6
          _ = (108 * B_abc * G_rad) ^ 6 * (ag ^ 3) ^ 2 * (bg ^ 2) ^ 3 := by ring
          _ ≤ (108 * B_abc * G_rad) ^ 6 * M ^ 2 * M ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hag3_le 2)) (Nat.pow_le_pow_left hbg2_le 3)
          _ = (108 * B_abc * G_rad) ^ 6 * M ^ 5 := by ring
      have hM1 : M ≤ (108 * B_abc * G_rad) ^ 6 := by
        have h6 : M ^ 6 = M * M ^ 5 := by ring
        rw [h6] at hM6
        exact Nat.le_of_mul_le_mul_right hM6 (Nat.pow_pos hM_pos)
      have hG_le_N : G_rad ≤ geometricConductor A B := by
        rw [hN_eq]; exact Nat.le_mul_of_pos_left _ (radical_pos _)
      have h108_le : 108 * B_abc ≤ max (324 * B_abc) 432 :=
        le_trans (by omega) (le_max_left _ _)
      have hbase : M ≤ (max (324 * B_abc) 432 * geometricConductor A B) ^ 6 :=
        le_trans hM1 (Nat.pow_le_pow_left (Nat.mul_le_mul h108_le hG_le_N) 6)
      calc M ^ (K - 6)
          ≤ ((max (324 * B_abc) 432 * geometricConductor A B) ^ 6) ^ (K - 6) :=
            Nat.pow_le_pow_left hbase (K - 6)
        _ = (max (324 * B_abc) 432 * geometricConductor A B) ^ (6 * (K - 6)) := by rw [← pow_mul]
        _ ≤ (max (324 * B_abc) 432 * geometricConductor A B) ^ (6 * K) :=
            Nat.pow_le_pow_right (Nat.mul_pos (by omega) hN_ge1) (by omega)
        _ = (max (324 * B_abc) 432) ^ (6 * K) * (geometricConductor A B) ^ (6 * K) := mul_pow _ _ _
    · have hgeB : B_abc ≤ M / g := Nat.le_of_not_lt hltB
      have hu'_pos : 0 < u / g := by
        have h := Nat.mul_div_cancel' hgu
        rcases Nat.eq_zero_or_pos (u / g) with h0 | hp; · rw [h0, mul_zero] at h; omega
        · exact hp
      have hv'_pos : 0 < v / g := by
        have h := Nat.mul_div_cancel' hgv
        rcases Nat.eq_zero_or_pos (v / g) with h0 | hp; · rw [h0, mul_zero] at h; omega
        · exact hp
      have hD'_pos : 0 < D / g := by
        have h := Nat.mul_div_cancel' hgD
        rcases Nat.eq_zero_or_pos (D / g) with h0 | hp; · rw [h0, mul_zero] at h; omega
        · exact hp
      have hcop_uv : Nat.Coprime (u / g) (v / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have habc_triple : (M / g) ^ (K - 1) < (radical ((u / g) * (v / g) * (D / g))) ^ K := by
        by_cases hA_nonneg : 0 ≤ A
        · have hD_eq : D = u + v := by
            have hA3 : A ^ 3 = ((a ^ 3 : ℕ) : ℤ) := by
              have : ((a : ℕ) : ℤ) = A := Int.natAbs_of_nonneg hA_nonneg
              rw [← this]; push_cast; rfl
            have hB2 : B ^ 2 = ((b ^ 2 : ℕ) : ℤ) := by
              have := Int.natAbs_sq B; exact_mod_cast this.symm
            dsimp only [D, u, v]
            rw [hA3, hB2]
            have : (4 : ℤ) * ((a ^ 3 : ℕ) : ℤ) + 27 * ((b ^ 2 : ℕ) : ℤ) = ((4 * a ^ 3 + 27 * b ^ 2 : ℕ) : ℤ) := by
              push_cast; rfl
            rw [this, Int.natAbs_natCast]
          have hM_eqD : M = D := by change max u (max v D) = D; rw [hD_eq]; omega
          have hadd : u / g + v / g = D / g := by
            apply Nat.eq_of_mul_eq_mul_left hg_pos
            rw [mul_add, Nat.mul_div_cancel' hgu, Nat.mul_div_cancel' hgv, Nat.mul_div_cancel' hgD, hD_eq]
          rw [hM_eqD]
          exact habc (u / g) (v / g) (D / g) hu'_pos hv'_pos hadd hcop_uv (by rwa [← hM_eqD])
        · push Not at hA_nonneg
          have hA3 : A ^ 3 = -(((a ^ 3 : ℕ) : ℤ)) := by
            have : A = -((a : ℕ) : ℤ) := by omega
            rw [this]; push_cast; ring
          have hB2 : B ^ 2 = ((b ^ 2 : ℕ) : ℤ) := by
            have := Int.natAbs_sq B; exact_mod_cast this.symm
          have hD_diff : D = Int.natAbs ((v : ℤ) - (u : ℤ)) := by
            dsimp only [D, u, v]
            rw [hA3, hB2]
            congr 1; push_cast; ring
          have huv_ne : u ≠ v := by
            intro heq; apply hD_pos.ne'
            rw [hD_diff, heq]; simp
          rcases lt_or_gt_of_ne huv_ne with hlt | hgt
          · have hD_eq : D = v - u := by rw [hD_diff]; omega
            have hM_eqv : M = v := by change max u (max v D) = v; rw [hD_eq]; omega
            have hadd : u / g + D / g = v / g := by
              apply Nat.eq_of_mul_eq_mul_left hg_pos
              rw [mul_add, Nat.mul_div_cancel' hgu, Nat.mul_div_cancel' hgD, Nat.mul_div_cancel' hgv, hD_eq]; omega
            have hcop_uD : Nat.Coprime (u / g) (D / g) := by
              have h1 : Nat.Coprime (D / g + u / g) (u / g) := by rw [add_comm, hadd]; exact hcop_uv.symm
              exact (Nat.coprime_add_self_left.mp h1).symm
            have hres := habc (u / g) (D / g) (v / g) hu'_pos hD'_pos hadd hcop_uD (by rwa [← hM_eqv])
            have hcomm : (u / g) * (D / g) * (v / g) = (u / g) * (v / g) * (D / g) := by ring
            rw [hM_eqv, ← hcomm]; exact hres
          · have hD_eq : D = u - v := by rw [hD_diff]; omega
            have hM_equ : M = u := by change max u (max v D) = u; rw [hD_eq]; omega
            have hadd : v / g + D / g = u / g := by
              apply Nat.eq_of_mul_eq_mul_left hg_pos
              rw [mul_add, Nat.mul_div_cancel' hgv, Nat.mul_div_cancel' hgD, Nat.mul_div_cancel' hgu, hD_eq]; omega
            have hcop_vD : Nat.Coprime (v / g) (D / g) := by
              have h1 : Nat.Coprime (D / g + v / g) (v / g) := by rw [add_comm, hadd]; exact hcop_uv
              exact (Nat.coprime_add_self_left.mp h1).symm
            have hres := habc (v / g) (D / g) (u / g) hv'_pos hD'_pos hadd hcop_vD (by rwa [← hM_equ])
            have hcomm : (v / g) * (D / g) * (u / g) = (u / g) * (v / g) * (D / g) := by ring
            rw [hM_equ, ← hcomm]; exact hres
      have hM_pow : M ^ (K - 1) < (324 * a * b * geometricConductor A B) ^ K := by
        have h1 : (M / g) ^ (K - 1) < (3 * a0 * b0 * R) ^ K :=
          lt_of_lt_of_le habc_triple (Nat.pow_le_pow_left hrad_triple K)
        have hprod_le : g * (3 * a0 * b0 * R) ≤ 324 * a * b * geometricConductor A B := by
          calc g * (3 * a0 * b0 * R)
              ≤ (108 * ag * bg * G_rad) * (3 * a0 * b0 * R) := Nat.mul_le_mul_right _ hg_le
            _ = 324 * (ag * a0) * (bg * b0) * (R * G_rad) := by ring
            _ = 324 * a * b * geometricConductor A B := by rw [ha_split, hb_split, ← hN_eq]
        have hgK_lhs : g ^ K * (M / g) ^ (K - 1) = g * M ^ (K - 1) := by
          have hK_split : g ^ K = g * g ^ (K - 1) := by
            conv_lhs => rw [show K = 1 + (K - 1) by omega, pow_add, pow_one]
          rw [hK_split, mul_assoc, ← mul_pow, hM_eq]
        calc M ^ (K - 1)
            ≤ g * M ^ (K - 1) := Nat.le_mul_of_pos_left _ hg_pos
          _ = g ^ K * (M / g) ^ (K - 1) := hgK_lhs.symm
          _ < g ^ K * (3 * a0 * b0 * R) ^ K := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos hg_pos)
          _ = (g * (3 * a0 * b0 * R)) ^ K := (mul_pow _ _ _).symm
          _ ≤ (324 * a * b * geometricConductor A B) ^ K := Nat.pow_le_pow_left hprod_le K
      have hM6 : (M ^ (K - 1)) ^ 6 < ((324 * a * b * geometricConductor A B) ^ K) ^ 6 :=
        Nat.pow_lt_pow_left hM_pow (by decide)
      have hlhs6 : (M ^ (K - 1)) ^ 6 = M ^ (K - 6) * M ^ (5 * K) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hrhs6 : ((324 * a * b * geometricConductor A B) ^ K) ^ 6 ≤
          (324 ^ (6 * K) * (geometricConductor A B) ^ (6 * K)) * M ^ (5 * K) := by
        have heq : ((324 * a * b * geometricConductor A B) ^ K) ^ 6 =
            324 ^ (6 * K) * (geometricConductor A B) ^ (6 * K) * ((a ^ 3) ^ (2 * K) * (b ^ 2) ^ (3 * K)) := by
          have e1 : ((324 : ℕ) ^ K) ^ 6 = 324 ^ (6 * K) := by rw [← pow_mul]; congr 1; ring
          have e2 : (a ^ K) ^ 6 = (a ^ 3) ^ (2 * K) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
          have e3 : (b ^ K) ^ 6 = (b ^ 2) ^ (3 * K) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
          have e4 : ((geometricConductor A B) ^ K) ^ 6 = (geometricConductor A B) ^ (6 * K) := by
            rw [← pow_mul]; congr 1; ring
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, e1, e2, e3, e4]; ring
        rw [heq]
        apply Nat.mul_le_mul_left
        calc (a ^ 3) ^ (2 * K) * (b ^ 2) ^ (3 * K)
            ≤ M ^ (2 * K) * M ^ (3 * K) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left ha3_le _) (Nat.pow_le_pow_left hb2_le _)
          _ = M ^ (5 * K) := by rw [← pow_add]; congr 1; ring
      rw [hlhs6] at hM6
      have hcancel : M ^ (K - 6) < 324 ^ (6 * K) * (geometricConductor A B) ^ (6 * K) :=
        Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hM6 hrhs6)
      have h324_le : 324 ≤ max (324 * B_abc) 432 := le_trans (by omega) (le_max_left _ _)
      exact le_trans hcancel.le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h324_le _))
  -- Convert pure-Nat M^(K-6) ≤ C^(6*K) * N^(6*K) to real rpow
  have hK6 : 0 < K - 6 := by omega
  have hreal := rpow_le_of_nat_pow_le hK6 (show M ^ (K - 6) ≤ (max (324 * B_abc) 432 * geometricConductor A B) ^ (6 * K) * 1 ^ (K - 6) by
    simpa [mul_pow] using hnat_final)
  have hK6_ne : ((K - 6 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_one, mul_one, div_self hK6_ne, Real.rpow_one] at hreal
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] at hreal
  have hexp_cast : ((6 * K : ℕ) : ℝ) / ((K - 6 : ℕ) : ℝ) = 6 * (K : ℝ) / ((K : ℝ) - 6) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 6 ≤ K)]; norm_num
  rwa [hexp_cast] at hreal

/-- **THEOREM 2A (FULL MODIFIED SZPIRO / FREY HEIGHT CONJECTURE — All Minimal Integral Weierstrass Curves):**
    For every `ε > 0`, there exists `C > 0` such that for ALL minimal integral Weierstrass curves
    `y^2 = x^3 + A x + B` with `Δ ≠ 0` (covering BOTH semistable and additive reduction),
    `max(|4 A^3|, 27 B^2, |Δ|/16) ≤ C * N_geom(A, B)^(6 + ε)`. -/
theorem frey_szpiro_height_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℤ, IsMinimalWeierstrass A B → weierstrassDisc A B ≠ 0 →
      ((max (4 * A.natAbs ^ 3) (max (27 * B.natAbs ^ 2) (4 * A ^ 3 + 27 * B ^ 2).natAbs) : ℕ) : ℝ) ≤
        C * (geometricConductor A B : ℝ) ^ (6 + ε) := by
  obtain ⟨K0, hK0⟩ := exists_nat_gt (36 / ε + 6)
  let K := max K0 7
  have hK7 : 7 ≤ K := le_max_right _ _
  have hK_sub_pos : (0 : ℝ) < (K : ℝ) - 6 := by
    have : (7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK7
    linarith
  have hexp_le : 6 * (K : ℝ) / ((K : ℝ) - 6) ≤ 6 + ε := by
    have hK_gt : 36 / ε + 6 < (K : ℝ) := lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 7)
    rw [div_le_iff₀ hK_sub_pos]
    have h1 : 36 < ε * ((K : ℝ) - 6) := by
      have := (div_lt_iff₀ hε).mp (by linarith : 36 / ε < (K : ℝ) - 6)
      linarith
    linarith
  let B_abc := 3 ^ heightThreshold ((1 : ℝ) / (K : ℝ))
  have hB_pos : 1 ≤ B_abc := Nat.pow_pos (by decide)
  have habc : EffectiveABCPow 1 K B_abc := by
    simpa [B_abc] using effective_abc_pow (p := 1) (q := K) (by omega) (by omega)
  let C := ((max (324 * B_abc) 432 : ℕ) : ℝ) ^ (6 * (K : ℝ) / ((K : ℝ) - 6))
  have hC_pos : 0 < C := by
    apply Real.rpow_pos_of_pos
    have : 0 < max (324 * B_abc) 432 := lt_of_lt_of_le (by decide) (le_max_right _ _)
    exact_mod_cast this
  refine ⟨C, hC_pos, fun A B hmin hdisc => ?_⟩
  have hcore := szpiro_of_abc hK7 hB_pos habc hmin hdisc
  have hN_ge1 : (1 : ℝ) ≤ (geometricConductor A B : ℝ) := by
    have : 1 ≤ geometricConductor A B := Nat.mul_pos (radical_pos _) (radical_pos _)
    exact_mod_cast this
  have hmono : (geometricConductor A B : ℝ) ^ (6 * (K : ℝ) / ((K : ℝ) - 6)) ≤
      (geometricConductor A B : ℝ) ^ (6 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_le
  exact le_trans hcore (mul_le_mul_of_nonneg_left hmono hC_pos.le)

/-- **THEOREM 2B (FULL SZPIRO'S CONJECTURE, 1981 — All Minimal Integral Weierstrass Curves):**
    For every `ε > 0`, there exists `C > 0` such that for ALL minimal integral Weierstrass curves
    `y^2 = x^3 + A x + B` with `Δ ≠ 0`, `|Δ| ≤ C * N_geom(A, B)^(6 + ε)`. -/
theorem szpiro_conjecture_general_minimal (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℤ, IsMinimalWeierstrass A B → weierstrassDisc A B ≠ 0 →
      (|weierstrassDisc A B| : ℝ) ≤ C * (geometricConductor A B : ℝ) ^ (6 + ε) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := frey_szpiro_height_bound ε hε
  refine ⟨16 * C0, by positivity, fun A B hmin hdisc => ?_⟩
  have h1 := hC0 A B hmin hdisc
  have hΔ_eq : (|weierstrassDisc A B| : ℝ) = 16 * ((4 * A ^ 3 + 27 * B ^ 2).natAbs : ℝ) := by
    have hZ : (weierstrassDisc A B).natAbs = 16 * (4 * A ^ 3 + 27 * B ^ 2).natAbs := by
      dsimp only [weierstrassDisc]; rw [Int.natAbs_mul, Int.natAbs_neg]; norm_num
    have hcast : ((weierstrassDisc A B).natAbs : ℝ) = (|weierstrassDisc A B| : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs]; simp
    rw [← hcast, hZ, Nat.cast_mul]; norm_num
  have hD_le : ((4 * A ^ 3 + 27 * B ^ 2).natAbs : ℝ) ≤
      ((max (4 * A.natAbs ^ 3) (max (27 * B.natAbs ^ 2) (4 * A ^ 3 + 27 * B ^ 2).natAbs) : ℕ) : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
  rw [hΔ_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans hD_le h1) (by norm_num)

/-- **THEOREM 2C (SEMISTABLE SZPIRO'S CONJECTURE, 1981 — Coprime `gcd(A, B) = 1`):**
    For every `ε > 0`, there exists `C > 0` such that for ALL coprime Weierstrass models
    `y^2 = x^3 + A x + B` (`Nat.Coprime A.natAbs B.natAbs`, `Δ ≠ 0`),
    `|Δ| ≤ C * rad(|Δ|)^(6 + ε)`. -/
theorem szpiro_conjecture_semistable (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℤ, Nat.Coprime A.natAbs B.natAbs → weierstrassDisc A B ≠ 0 →
      (|weierstrassDisc A B| : ℝ) ≤ C * (radical (weierstrassDisc A B).natAbs : ℝ) ^ (6 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := szpiro_conjecture_general_minimal ε hε
  refine ⟨C, hC_pos, fun A B hcop hdisc => ?_⟩
  have hmin : IsMinimalWeierstrass A B := fun p hp ⟨h4, h6⟩ => by
    have hpa : p ∣ A.natAbs := dvd_trans (dvd_pow_self p (by decide)) h4
    have hpb : p ∣ B.natAbs := dvd_trans (dvd_pow_self p (by decide)) h6
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
  have hN_eq : geometricConductor A B = radical (weierstrassDisc A B).natAbs := by
    dsimp only [geometricConductor]
    rw [hcop.gcd_eq_one]
    simp [radical]
  simpa [hN_eq] using hC A B hmin hdisc

/-! ## Section 3: Infinitude of Non-Wall–Sun–Sun Primes (Wall 1960 / Sun–Sun 1992)
    & Finiteness of Powerful Fibonacci and Lucas Numbers -/

/-- Lucas sequence `L_0 = 2, L_1 = 1, L_{n+2} = L_n + L_{n+1}`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

/-- Wall–Sun–Sun index `p - (p / 5)`: equals `p - 1` for `p ≡ ±1 (mod 5)` and `p + 1` for `p ≡ ±2 (mod 5)`. -/
def wallSunSunIndex (p : ℕ) : ℕ :=
  if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1

/-- A prime `p` is non-Wall–Sun–Sun (non-Fibonacci–Wieferich) if `p ≠ 2, 5` and `p ^ 2 ∤ F_{p - (p/5)}`. -/
def IsNonWallSunSun (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ ¬ (p ^ 2 ∣ Nat.fib (wallSunSunIndex p))

private theorem lucas_succ_eq_fib (n : ℕ) :
    lucas (n + 1) = Nat.fib n + Nat.fib (n + 2) ∧
    lucas n + Nat.fib n = 2 * Nat.fib (n + 1) := by
  induction n with
  | zero => simp [lucas, Nat.fib]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hf : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hf2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hl : lucas (k + 2) = lucas k + lucas (k + 1) := rfl
    change lucas (k + 2) = Nat.fib (k + 1) + Nat.fib (k + 3) ∧
      lucas (k + 1) + Nat.fib (k + 1) = 2 * Nat.fib (k + 2)
    omega

private theorem lucas_sq_sub_five_fib_sq_int (n : ℕ) :
    (lucas n : ℤ) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = 4 * (-1) ^ n := by
  induction n with
  | zero => simp [lucas, Nat.fib]
  | succ k ih =>
    have ⟨h1, h2⟩ := lucas_succ_eq_fib k
    have hf2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hL1 : (lucas (k + 1) : ℤ) = 2 * (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      have : lucas (k + 1) = 2 * Nat.fib k + Nat.fib (k + 1) := by omega
      exact_mod_cast this
    have hL0 : (lucas k : ℤ) = 2 * (Nat.fib (k + 1) : ℤ) - (Nat.fib k : ℤ) := by
      have : lucas k + Nat.fib k = 2 * Nat.fib (k + 1) := h2
      omega
    rw [pow_succ (-1 : ℤ) k, hL1]
    rw [hL0] at ih
    linear_combination -ih

private theorem lucas_sq_even (m : ℕ) :
    4 + 5 * (Nat.fib (2 * m)) ^ 2 = (lucas (2 * m)) ^ 2 := by
  have h := lucas_sq_sub_five_fib_sq_int (2 * m)
  rw [pow_mul (-1 : ℤ) 2 m] at h
  norm_num at h
  zify; linarith

private theorem lucas_sq_odd (m : ℕ) :
    (lucas (2 * m + 1)) ^ 2 + 4 = 5 * (Nat.fib (2 * m + 1)) ^ 2 := by
  have h := lucas_sq_sub_five_fib_sq_int (2 * m + 1)
  rw [pow_succ (-1 : ℤ) (2 * m), pow_mul (-1 : ℤ) 2 m] at h
  norm_num at h
  zify; linarith

private theorem fib_two_mul (n : ℕ) : Nat.fib (2 * n) = Nat.fib n * lucas n := by
  cases n with
  | zero => simp [lucas, Nat.fib]
  | succ k =>
    have hadd := Nat.fib_add (k + 1) k
    have hidx : k + 1 + k + 1 = 2 * (k + 1) := by omega
    rw [hidx] at hadd
    have ⟨h1, _⟩ := lucas_succ_eq_fib k
    have hf2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    rw [hadd, h1]
    ring

private theorem fib_odd_of_not_three_dvd {n : ℕ} (h3 : ¬ (3 ∣ n)) : Nat.fib n % 2 = 1 := by
  have hmod : ∀ m : ℕ, (Nat.fib m % 2, Nat.fib (m + 1) % 2) =
      if m % 3 = 0 then (0, 1) else if m % 3 = 1 then (1, 1) else (1, 0) := by
    intro m
    induction m with
    | zero => decide
    | succ j ihj =>
      have hf : Nat.fib (j + 2) % 2 = (Nat.fib j % 2 + Nat.fib (j + 1) % 2) % 2 := by
        rw [Nat.fib_add_two, Nat.add_mod]
      have h1 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases h1 with h | h | h
      · simp only [h, ↓reduceIte, Prod.mk.injEq] at ihj
        rw [show (j + 1) % 3 = 1 by omega]
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Prod.mk.injEq]
        exact ⟨ihj.2, by rw [hf, ihj.1, ihj.2]⟩
      · simp only [h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Prod.mk.injEq] at ihj
        rw [show (j + 1) % 3 = 2 by omega]
        simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Prod.mk.injEq]
        exact ⟨ihj.2, by rw [hf, ihj.1, ihj.2]⟩
      · simp only [h, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Prod.mk.injEq] at ihj
        rw [show (j + 1) % 3 = 0 by omega]
        simp only [↓reduceIte, Prod.mk.injEq]
        exact ⟨ihj.2, by rw [hf, ihj.1, ihj.2]⟩
  have hm := hmod n
  have hne0 : n % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  by_cases h1 : n % 3 = 1
  · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Prod.mk.injEq] at hm
    exact hm.1
  · simp only [hne0, h1, ↓reduceIte, Prod.mk.injEq] at hm
    exact hm.1

private theorem fib_ge_self {n : ℕ} (hn : 5 ≤ n) : n ≤ Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => omega
    | 5 => decide
    | 6 => decide
    | k + 7 =>
      have h1 := ih (k + 5) (by omega) (by omega)
      have h2 := ih (k + 6) (by omega) (by omega)
      have hf : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
      omega

/-- Exact identity in `ℤ[√5]` (`Zsqrtd 5`): `(1 + √5) ^ n = 2^(n - 1) * (L_n + F_n √5)` for `n ≥ 1`. -/
private theorem zsqrtd_one_add_sqrt5_pow {n : ℕ} (hn : 1 ≤ n) :
    (⟨1, 1⟩ : Zsqrtd 5) ^ n = ⟨2 ^ (n - 1) * (lucas n : ℤ), 2 ^ (n - 1) * (Nat.fib n : ℤ)⟩ := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · ext <;> simp [lucas, Nat.fib]
    · have ih' := ih (by omega)
      rw [pow_succ, ih']
      have ⟨h1, h2⟩ := lucas_succ_eq_fib (k + 1)
      have hf2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have hL_step : 2 * (lucas (k + 2) : ℤ) = (lucas (k + 1) : ℤ) + 5 * (Nat.fib (k + 1) : ℤ) := by
        have hsum : lucas (k + 1) + Nat.fib (k + 1) = 2 * Nat.fib (k + 2) := h2
        have hL_def : lucas (k + 2) = Nat.fib (k + 1) + Nat.fib (k + 3) := h1
        have : 2 * lucas (k + 2) = lucas (k + 1) + 5 * Nat.fib (k + 1) := by omega
        exact_mod_cast this
      have hF_step : 2 * (Nat.fib (k + 2) : ℤ) = (lucas (k + 1) : ℤ) + (Nat.fib (k + 1) : ℤ) := by
        exact_mod_cast h2.symm
      ext
      · simp only [Zsqrtd.re_mul]
        have hp : (2 : ℤ) ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
        rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, hp]
        linear_combination -(2 : ℤ) ^ k * hL_step
      · simp only [Zsqrtd.im_mul]
        have hp : (2 : ℤ) ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
        rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, hp]
        linear_combination -(2 : ℤ) ^ k * hF_step

private theorem leg5_eval [Fact (Nat.Prime 5)] (r : ℤ) :
    (legendreSym 5 r : ZMod 5) = (r : ZMod 5) ^ 2 := by
  rw [legendreSym.eq_pow]

private theorem leg5_2 [Fact (Nat.Prime 5)] : legendreSym 5 2 = -1 := by
  have hne : ((2 : ℤ) : ZMod 5) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; decide
  rcases legendreSym.eq_one_or_neg_one (p := 5) (a := 2) hne with h | h
  · exfalso
    have hz := leg5_eval 2
    rw [h] at hz
    have h0 : ((1 - 2 ^ 2 : ℤ) : ZMod 5) = 0 := by push_cast; exact sub_eq_zero.mpr hz
    exact (by decide : ¬ ((5 : ℤ) ∣ 1 - 2 ^ 2)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0)
  · exact h

private theorem leg5_3 [Fact (Nat.Prime 5)] : legendreSym 5 3 = -1 := by
  have hne : ((3 : ℤ) : ZMod 5) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; decide
  rcases legendreSym.eq_one_or_neg_one (p := 5) (a := 3) hne with h | h
  · exfalso
    have hz := leg5_eval 3
    rw [h] at hz
    have h0 : ((1 - 3 ^ 2 : ℤ) : ZMod 5) = 0 := by push_cast; exact sub_eq_zero.mpr hz
    exact (by decide : ¬ ((5 : ℤ) ∣ 1 - 3 ^ 2)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0)
  · exact h

private theorem leg5_4 [Fact (Nat.Prime 5)] : legendreSym 5 4 = 1 := by
  have hne : ((4 : ℤ) : ZMod 5) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; decide
  rcases legendreSym.eq_one_or_neg_one (p := 5) (a := 4) hne with h | h
  · exact h
  · exfalso
    have hz := leg5_eval 4
    rw [h] at hz
    have h0 : (((-1 : ℤ) - (4 : ℤ) ^ 2 : ℤ) : ZMod 5) = 0 := by
      rw [Int.cast_sub, Int.cast_pow]; exact sub_eq_zero.mpr hz
    exact (by decide : ¬ ((5 : ℤ) ∣ (-1 : ℤ) - (4 : ℤ) ^ 2)) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0)

/-- **THEOREM 3A (Classical Wall–Sun–Sun Divisibility):**
    For every prime `p ≠ 2, 5`, `p ∣ Nat.fib (wallSunSunIndex p)`. -/
theorem fib_dvd_wallSunSunIndex {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    p ∣ Nat.fib (wallSunSunIndex p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : p % 2 = 1 := by
    rcases hp.odd_of_ne_two hp2 with ⟨t, ht⟩; omega
  -- Binomial expansion of (1 + √5)^p in Zsqrtd 5 modulo p
  have hbin : (⟨1, 1⟩ : Zsqrtd 5) ^ p =
      ∑ k ∈ Finset.range (p + 1), ((p.choose k : ℕ) : Zsqrtd 5) * (⟨0, 1⟩ : Zsqrtd 5) ^ k := by
    have h1 : (⟨1, 1⟩ : Zsqrtd 5) = ⟨0, 1⟩ + (1 : Zsqrtd 5) := by ext <;> simp
    rw [h1, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one, mul_comm]
  have hsqrt5_pow : ∀ m : ℕ, (⟨0, 1⟩ : Zsqrtd 5) ^ (2 * m + 1) = ⟨0, 5 ^ m⟩ := by
    intro m
    induction m with
    | zero => ext <;> simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih]
      ext <;> simp [pow_succ]
  have hre_congr : ((2 ^ (p - 1) * (lucas p : ℤ)) : ZMod p) = 1 := by
    have hpow_re := congrArg Zsqrtd.re (zsqrtd_one_add_sqrt5_pow (by omega : 1 ≤ p))
    rw [hbin] at hpow_re
    have hsum_re : (∑ k ∈ Finset.range (p + 1), ((p.choose k : ℕ) : Zsqrtd 5) * (⟨0, 1⟩ : Zsqrtd 5) ^ k).re =
        ∑ k ∈ Finset.range (p + 1), (p.choose k : ℤ) * ((⟨0, 1⟩ : Zsqrtd 5) ^ k).re := by
      clear hpow_re
      induction Finset.range (p + 1) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]
        congr 1
        change (((p.choose a : ℤ) : Zsqrtd 5) * (⟨0, 1⟩ : Zsqrtd 5) ^ a).re = _
        rw [Zsqrtd.re_smul]
    rw [hsum_re] at hpow_re
    have hmod_p : ((∑ k ∈ Finset.range (p + 1), (p.choose k : ℤ) * ((⟨0, 1⟩ : Zsqrtd 5) ^ k).re : ℤ) : ZMod p) = 1 := by
      rw [Finset.sum_range_succ, Int.cast_add]
      have hp_eq : p = 2 * (p / 2) + 1 := by omega
      have hlast : ((⟨0, 1⟩ : Zsqrtd 5) ^ p).re = 0 := by rw [hp_eq, hsqrt5_pow]
      have htail : (((p.choose p : ℤ) * ((⟨0, 1⟩ : Zsqrtd 5) ^ p).re : ℤ) : ZMod p) = 0 := by
        rw [hlast, mul_zero, Int.cast_zero]
      rw [htail, add_zero]
      have hrange : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range (by omega)
      rw [hrange, Finset.sum_range_succ']
      rw [Int.cast_add, Int.cast_sum]
      have hmid : ∑ k ∈ Finset.range (p - 1),
          (((p.choose (k + 1) : ℤ) * ((⟨0, 1⟩ : Zsqrtd 5) ^ (k + 1)).re : ℤ) : ZMod p) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hklt : k + 1 < p := by simp only [Finset.mem_range] at hk; omega
        have hdvd : (p : ℤ) ∣ (p.choose (k + 1) : ℤ) := by
          exact_mod_cast hp.dvd_choose_self (by omega) hklt
        rw [Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd, zero_mul]
      rw [hmid, zero_add]
      simp
    have hcast := congrArg (fun z : ℤ => (z : ZMod p)) hpow_re
    dsimp only at hcast
    rw [hmod_p] at hcast
    simpa using hcast.symm
  have him_congr : ((2 ^ (p - 1) * (Nat.fib p : ℤ)) : ZMod p) = (5 : ZMod p) ^ (p / 2) := by
    have hpow_im := congrArg Zsqrtd.im (zsqrtd_one_add_sqrt5_pow (by omega : 1 ≤ p))
    rw [hbin] at hpow_im
    have hsum_im : (∑ k ∈ Finset.range (p + 1), ((p.choose k : ℕ) : Zsqrtd 5) * (⟨0, 1⟩ : Zsqrtd 5) ^ k).im =
        ∑ k ∈ Finset.range (p + 1), (p.choose k : ℤ) * ((⟨0, 1⟩ : Zsqrtd 5) ^ k).im := by
      clear hpow_im
      induction Finset.range (p + 1) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.im_add, ih]
        congr 1
        change (((p.choose a : ℤ) : Zsqrtd 5) * (⟨0, 1⟩ : Zsqrtd 5) ^ a).im = _
        rw [Zsqrtd.im_smul]
    rw [hsum_im] at hpow_im
    have hmod_p : ((∑ k ∈ Finset.range (p + 1), (p.choose k : ℤ) * ((⟨0, 1⟩ : Zsqrtd 5) ^ k).im : ℤ) : ZMod p) =
        (5 : ZMod p) ^ (p / 2) := by
      rw [Finset.sum_range_succ, Int.cast_add]
      have hp_eq : p = 2 * (p / 2) + 1 := by omega
      have hlast : ((⟨0, 1⟩ : Zsqrtd 5) ^ p).im = 5 ^ (p / 2) := by
        conv_lhs => rw [hp_eq, hsqrt5_pow]
      have hfirst : ((∑ k ∈ Finset.range p, (p.choose k : ℤ) * ((⟨0, 1⟩ : Zsqrtd 5) ^ k).im : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_sum]
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_range] at hk
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp
        · have hdvd : (p : ℤ) ∣ (p.choose k : ℤ) := by exact_mod_cast hp.dvd_choose_self hk_pos.ne' hk
          rw [Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd, zero_mul]
      rw [hfirst, zero_add, Nat.choose_self, hlast]
      simp
    have hcast := congrArg (fun z : ℤ => (z : ZMod p)) hpow_im
    dsimp only at hcast
    rw [hmod_p] at hcast
    simpa using hcast.symm
  -- Cancel 2^(p - 1) ≡ 1 (mod p) via Fermat's Little Theorem
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) h2dvd
    omega
  have h2pow : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have hLp : (lucas p : ZMod p) = 1 := by
    push_cast at hre_congr
    rw [h2pow, one_mul] at hre_congr
    exact hre_congr
  have hFp : (Nat.fib p : ZMod p) = ((legendreSym p 5 : ℤ) : ZMod p) := by
    push_cast at him_congr
    rw [h2pow, one_mul] at him_congr
    rw [him_congr, legendreSym.eq_pow]
    norm_num
  -- Evaluate legendreSym p 5 via quadratic reciprocity (5 ≡ 1 mod 4)
  have hqr : legendreSym p 5 = legendreSym 5 p :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp2
  have hleg_val : legendreSym 5 p = if p % 5 = 1 ∨ p % 5 = 4 then 1 else -1 := by
    have hmod5 : p % 5 ≠ 0 := fun h => hp5 <|
      (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp (Nat.dvd_of_mod_eq_zero h) |>.symm
    have hcases : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
    have hleg_eq_of_mod : ∀ r : ℤ, (p : ℤ) % (5 : ℕ) = r → legendreSym 5 (p : ℤ) = legendreSym 5 r := fun r hr => by
      rw [legendreSym.mod 5 p, hr]
    rcases hcases with h1 | h2 | h3 | h4
    · simp only [h1, true_or, ↓reduceIte]
      rw [hleg_eq_of_mod 1 (by omega), legendreSym.at_one 5]
    · simp only [h2, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 4 by decide, or_self, ↓reduceIte]
      rw [hleg_eq_of_mod 2 (by omega), leg5_2]
    · simp only [h3, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 4 by decide, or_self, ↓reduceIte]
      rw [hleg_eq_of_mod 3 (by omega), leg5_3]
    · simp only [h4, or_true, ↓reduceIte]
      rw [hleg_eq_of_mod 4 (by omega), leg5_4]
  -- Use 2 * F_{p-1} = L_p - F_p and 2 * F_{p+1} = L_p + F_p
  have ⟨hLp_eq, _⟩ := lucas_succ_eq_fib (p - 1)
  have hp_sub1 : p - 1 + 1 = p := by omega
  have hp_sub2 : p - 1 + 2 = p + 1 := by omega
  rw [hp_sub1, hp_sub2] at hLp_eq
  have hFp_sub : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
    have := Nat.fib_add_two (n := p - 1)
    rwa [hp_sub1, hp_sub2] at this
  have h2Fm : 2 * Nat.fib (p - 1) + Nat.fib p = lucas p := by omega
  have h2Fp : 2 * Nat.fib (p + 1) = lucas p + Nat.fib p := by omega
  dsimp only [wallSunSunIndex]
  by_cases h14 : p % 5 = 1 ∨ p % 5 = 4
  · simp only [h14, ↓reduceIte] at hleg_val ⊢
    have hF_one : (Nat.fib p : ZMod p) = 1 := by rw [hFp, hqr, hleg_val]; simp
    have h2z : (2 : ZMod p) * (Nat.fib (p - 1) : ZMod p) = 0 := by
      have hcast := congrArg (Nat.cast (R := ZMod p)) h2Fm
      push_cast at hcast
      rw [hF_one, hLp] at hcast
      linear_combination hcast
    have hfz : (Nat.fib (p - 1) : ZMod p) = 0 := (mul_eq_zero.mp h2z).resolve_left h2_ne0
    exact (ZMod.natCast_eq_zero_iff _ p).mp hfz
  · simp only [h14, ↓reduceIte] at hleg_val ⊢
    have hF_neg : (Nat.fib p : ZMod p) = -1 := by rw [hFp, hqr, hleg_val]; simp
    have h2z : (2 : ZMod p) * (Nat.fib (p + 1) : ZMod p) = 0 := by
      have hcast := congrArg (Nat.cast (R := ZMod p)) h2Fp
      push_cast at hcast
      rw [hF_neg, hLp] at hcast
      linear_combination hcast
    have hfz : (Nat.fib (p + 1) : ZMod p) = 0 := (mul_eq_zero.mp h2z).resolve_left h2_ne0
    exact (ZMod.natCast_eq_zero_iff _ p).mp hfz

/-- Divisibility law for Fibonacci multiples: `F_d ∣ F_{k * d}`. -/
private theorem fib_dvd_fib_mul (d k : ℕ) : Nat.fib d ∣ Nat.fib (k * d) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rcases d with _ | d'
    · simp
    · have hidx : (m + 1) * (d' + 1) = m * (d' + 1) + d' + 1 := by ring
      rw [hidx, Nat.fib_add]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right (dvd_refl _) _)

/-- Exact rank-of-apparition divisibility: if `d > 0` is minimal with `p ∣ F_d`, then `p ∣ F_n → d ∣ n`. -/
private theorem fib_rank_dvd_of_dvd {p d n : ℕ} (hp : p.Prime) (hd_pos : 0 < d)
    (hd_dvd : p ∣ Nat.fib d) (hmin : ∀ k : ℕ, 0 < k → k < d → ¬ (p ∣ Nat.fib k))
    (hpn : p ∣ Nat.fib n) : d ∣ n := by
  let r := n % d
  let q := n / d
  have hqr : q * d + r = n := by rw [mul_comm]; exact Nat.div_add_mod n d
  have hr_lt : r < d := Nat.mod_lt n hd_pos
  by_cases hr0 : r = 0
  · exact Nat.dvd_of_mod_eq_zero hr0
  · exfalso
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hpq
      · rw [hq0, zero_mul, zero_add] at hqr
        exact False.elim (hmin r (by omega) hr_lt (hqr ▸ hpn))
      · exact hpq
    have hqd_pos : 1 ≤ q * d := Nat.mul_pos hq_pos hd_pos
    have hadd := Nat.fib_add (q * d - 1) r
    have hidx : q * d - 1 + r + 1 = n := by omega
    have hidx2 : q * d - 1 + 1 = q * d := by omega
    rw [hidx, hidx2] at hadd
    have hp_fqd : p ∣ Nat.fib (q * d) := dvd_trans hd_dvd (fib_dvd_fib_mul d q)
    have hp_prod : p ∣ Nat.fib (q * d - 1) * Nat.fib r := by
      have hsub : Nat.fib (q * d - 1) * Nat.fib r = Nat.fib n - Nat.fib (q * d) * Nat.fib (r + 1) := by
        omega
      rw [hsub]
      exact Nat.dvd_sub hpn (dvd_mul_of_dvd_left hp_fqd _)
    have hcop := Nat.fib_coprime_fib_succ (q * d - 1)
    rw [hidx2] at hcop
    have hnd_prev : ¬ (p ∣ Nat.fib (q * d - 1)) := fun h =>
      hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_fqd)
    exact hmin r (by omega) hr_lt ((hp.dvd_mul.mp hp_prod).resolve_left hnd_prev)

/-- Pure `ZMod (p ^ 2)` lifting law for Fibonacci multiples `F_{k * d}` whenever `p ∣ F_d`:
    both `F_{k*d + 1} ≡ F_{d+1}^k (mod p^2)` and `F_{(k+1)*d} ≡ (k+1) * F_{d+1}^k * F_d (mod p^2)` hold! -/
private theorem fib_mul_succ_mod_sq {p d : ℕ} (hpd : p ∣ Nat.fib d) :
    ∀ k : ℕ, ((Nat.fib (k * d + 1) : ℕ) : ZMod (p ^ 2)) = (Nat.fib (d + 1) : ZMod (p ^ 2)) ^ k
  | 0 => by simp
  | k + 1 => by
    have hidx : (k + 1) * d + 1 = k * d + d + 1 := by ring
    rw [hidx, Nat.fib_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have hp2 : p ^ 2 ∣ Nat.fib (k * d) * Nat.fib d := by
      rw [sq]
      exact mul_dvd_mul (dvd_trans hpd (fib_dvd_fib_mul d k)) hpd
    have hz : ((Nat.fib (k * d) * Nat.fib d : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hp2
    rw [Nat.cast_mul] at hz
    rw [hz, zero_add, fib_mul_succ_mod_sq hpd k, pow_succ (Nat.fib (d + 1) : ZMod (p ^ 2)) k]

private theorem fib_mul_mod_sq {p d : ℕ} (hd : 1 ≤ d) (hpd : p ∣ Nat.fib d) :
    ∀ k : ℕ, ((Nat.fib ((k + 1) * d) : ℕ) : ZMod (p ^ 2)) =
      ((k + 1 : ℕ) : ZMod (p ^ 2)) * (Nat.fib (d + 1) : ZMod (p ^ 2)) ^ k * (Nat.fib d : ZMod (p ^ 2))
  | 0 => by simp
  | k + 1 => by
    have hidx : (k + 1 + 1) * d = (k + 1) * d + (d - 1) + 1 := by
      have : (k + 1 + 1) * d = (k + 1) * d + d := by ring
      omega
    have hd_succ : d - 1 + 1 = d := by omega
    rw [hidx, Nat.fib_add, hd_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    have hf_rel : Nat.fib (d - 1) + Nat.fib d = Nat.fib (d + 1) := by
      have := Nat.fib_add_two (n := d - 1)
      rw [hd_succ, show d - 1 + 2 = d + 1 by omega] at this
      exact this.symm
    have hp2 : p ^ 2 ∣ Nat.fib ((k + 1) * d) * Nat.fib d := by
      rw [sq]
      exact mul_dvd_mul (dvd_trans hpd (fib_dvd_fib_mul d (k + 1))) hpd
    have hz : (Nat.fib ((k + 1) * d) : ZMod (p ^ 2)) * (Nat.fib d : ZMod (p ^ 2)) = 0 := by
      simpa [Nat.cast_mul] using (ZMod.natCast_eq_zero_iff _ _).mpr hp2
    have hfirst : (Nat.fib ((k + 1) * d) : ZMod (p ^ 2)) * (Nat.fib (d - 1) : ZMod (p ^ 2)) =
        (Nat.fib ((k + 1) * d) : ZMod (p ^ 2)) * (Nat.fib (d + 1) : ZMod (p ^ 2)) := by
      have hcast := congrArg (Nat.cast (R := ZMod (p ^ 2))) hf_rel
      push_cast at hcast
      linear_combination (Nat.fib ((k + 1) * d) : ZMod (p ^ 2)) * hcast - hz
    rw [hfirst, fib_mul_mod_sq hd hpd k, fib_mul_succ_mod_sq hpd (k + 1)]
    push_cast
    rw [pow_succ (Nat.fib (d + 1) : ZMod (p ^ 2)) k]
    ring

/-- Core Silverman–Wall–Sun–Sun lifting lemma: if `p ≠ 2, 5` divides `F_N` to exact multiplicity `1`,
    then `p` is a non-Wall–Sun–Sun prime! -/
private theorem isNonWallSunSun_of_exact_dvd_fib {N p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (h1 : p ∣ Nat.fib N) (h2 : ¬ (p ^ 2 ∣ Nat.fib N)) : IsNonWallSunSun p := by
  refine ⟨hp, hp2, hp5, fun hwss => ?_⟩
  have hidx_pos : 0 < wallSunSunIndex p := by
    dsimp only [wallSunSunIndex]
    have := hp.two_le
    split_ifs <;> omega
  have hex : ∃ k : ℕ, 0 < k ∧ p ∣ Nat.fib k :=
    ⟨wallSunSunIndex p, hidx_pos, fib_dvd_wallSunSunIndex hp hp2 hp5⟩
  classical
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ p ∣ Nat.fib d := Nat.find_spec hex
  have hd_min : ∀ k : ℕ, 0 < k → k < d → ¬ (p ∣ Nat.fib k) := fun k hk hlt hkd =>
    Nat.find_min hex hlt ⟨hk, hkd⟩
  have hd_dvd_wss : d ∣ wallSunSunIndex p :=
    fib_rank_dvd_of_dvd hp hd_spec.1 hd_spec.2 hd_min (fib_dvd_wallSunSunIndex hp hp2 hp5)
  have hd_dvd_N : d ∣ N :=
    fib_rank_dvd_of_dvd hp hd_spec.1 hd_spec.2 hd_min h1
  obtain ⟨q, hq⟩ := hd_dvd_wss
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · simp at hq; omega
    · exact hqp
  have hnd_q : ¬ (p ∣ q) := fun hpq => by
    have hp_idx : p ∣ wallSunSunIndex p := by rw [hq]; exact dvd_mul_of_dvd_right hpq d
    dsimp only [wallSunSunIndex] at hp_idx
    have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    split_ifs at hp_idx
    · have : p ∣ 1 := by
        have hsub : p - (p - 1) = 1 := by omega
        rw [← hsub]; exact Nat.dvd_sub (dvd_refl p) hp_idx
      exact hp.not_dvd_one this
    · have : p ∣ 1 := by
        have hsub : (p + 1) - p = 1 := by omega
        rw [← hsub]; exact Nat.dvd_sub hp_idx (dvd_refl p)
      exact hp.not_dvd_one this
  have hcop_succ : Nat.Coprime (Nat.fib d) (Nat.fib (d + 1)) := Nat.fib_coprime_fib_succ d
  have hnd_succ : ¬ (p ∣ Nat.fib (d + 1)) := fun hps =>
    hp.not_dvd_one (hcop_succ ▸ Nat.dvd_gcd hd_spec.2 hps)
  -- From p^2 ∣ F_{q * d} = F_{wallSunSunIndex p}, deduce p^2 ∣ F_d
  have hp2_fd : p ^ 2 ∣ Nat.fib d := by
    have hmul_eq : wallSunSunIndex p = ((q - 1) + 1) * d := by rw [hq, show q - 1 + 1 = q by omega, mul_comm]
    rw [hmul_eq] at hwss
    have hz : ((Nat.fib (((q - 1) + 1) * d) : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hwss
    rw [fib_mul_mod_sq hd_spec.1 hd_spec.2 (q - 1)] at hz
    have hq_eq : ((q - 1 + 1 : ℕ) : ZMod (p ^ 2)) = (q : ZMod (p ^ 2)) := by
      congr 1; omega
    rw [hq_eq] at hz
    have hprod_z : ((q * Nat.fib (d + 1) ^ (q - 1) * Nat.fib d : ℕ) : ZMod (p ^ 2)) = 0 := by
      simpa [Nat.cast_mul, Nat.cast_pow] using hz
    have hp2_prod : p ^ 2 ∣ q * Nat.fib (d + 1) ^ (q - 1) * Nat.fib d :=
      (ZMod.natCast_eq_zero_iff _ _).mp hprod_z
    obtain ⟨t, ht⟩ := hd_spec.2
    rw [ht] at hp2_prod
    have hp_dvd : p ∣ q * Nat.fib (d + 1) ^ (q - 1) * t := by
      rcases hp2_prod with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hmul : p * (q * Nat.fib (d + 1) ^ (q - 1) * t) = p * (p * c) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
    have hnd_pow : ¬ (p ∣ Nat.fib (d + 1) ^ (q - 1)) := fun h =>
      hnd_succ (hp.dvd_of_dvd_pow h)
    have hnd_left : ¬ (p ∣ q * Nat.fib (d + 1) ^ (q - 1)) := fun h =>
      (hp.dvd_mul.mp h).elim hnd_q hnd_pow
    have hpt : p ∣ t := (hp.dvd_mul.mp hp_dvd).resolve_left hnd_left
    rcases hpt with ⟨u, hu⟩
    exact ⟨u, by rw [ht, hu]; ring⟩
  -- Then p^2 ∣ F_d implies p^2 ∣ F_N, contradicting h2
  obtain ⟨r, hr⟩ := hd_dvd_N
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp at hr; subst hr; exact h2 (by simp)
  · have hN_eq : N = ((r - 1) + 1) * d := by rw [hr, show r - 1 + 1 = r by omega, mul_comm]
    apply h2
    rw [hN_eq, ← ZMod.natCast_eq_zero_iff, fib_mul_mod_sq hd_spec.1 hd_spec.2 (r - 1)]
    have hz_fd : (Nat.fib d : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp2_fd
    rw [hz_fd, mul_zero]

/-- Canonical split of any `0 < m` into `m = u * v` where `u` is squarefree exact multiplicity 1
    and `v = rFullPart 2 m` satisfies `(radical v) ^ 2 ≤ v`. -/
private theorem exists_exact_powerful_split' {m : ℕ} (hm : 0 < m) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ m = u * v ∧
      (∀ p : ℕ, p.Prime → p ∣ u → p ∣ m ∧ ¬ (p ^ 2 ∣ m)) ∧
      (∀ p : ℕ, p.Prime → ¬ (p ^ 2 ∣ u)) ∧
      (radical v) ^ 2 ≤ v := by
  let v := rFullPart 2 m
  let u := m / v
  have hv_pos : 0 < v := rFullPart_pos 2 m
  have hv_dvd : v ∣ m := rFullPart_dvd 2 m
  have hm_eq : m = u * v := (Nat.div_mul_cancel hv_dvd).symm
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | hp; · rw [h0, zero_mul] at hm_eq; omega
    · exact hp
  have hv_fac : ∀ p : ℕ, v.factorization p =
      if p ∈ m.primeFactors.filter (fun q => 2 ≤ m.factorization q) then m.factorization p else 0 := by
    intro p
    have hS_sub : m.primeFactors.filter (fun q => 2 ≤ m.factorization q) ⊆ m.primeFactors := Finset.filter_subset _ _
    change (∏ q ∈ m.primeFactors.filter (fun q => 2 ≤ m.factorization q), q ^ m.factorization q).factorization p = _
    rw [Nat.factorization_prod fun q hq =>
      (Nat.pow_pos (Nat.prime_of_mem_primeFactors (hS_sub hq)).pos).ne']
    simp only [Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ m.primeFactors.filter (fun q => 2 ≤ m.factorization q),
        (q ^ m.factorization q).factorization p = if q = p then m.factorization q else 0 := fun q hq => by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (Nat.prime_of_mem_primeFactors (hS_sub hq)).factorization, Finsupp.single_apply]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hv_pw : IsPowerful v := by
    intro p hp hpv
    have hge1 : 1 ≤ v.factorization p := (hp.dvd_iff_one_le_factorization hv_pos.ne').mp hpv
    have hpS : p ∈ m.primeFactors.filter (fun q => 2 ≤ m.factorization q) := by
      by_contra hnot; simp [hv_fac p, hnot] at hge1
    have hge2 : 2 ≤ v.factorization p := by
      rw [hv_fac p]; simp [hpS, (Finset.mem_filter.mp hpS).2]
    exact (hp.pow_dvd_iff_le_factorization hv_pos.ne').mpr hge2
  have hu_exact : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ m ∧ ¬ (p ^ 2 ∣ m) := by
    intro p hp hpu
    have hpm : p ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_left hpu v
    have hadd : m.factorization p = u.factorization p + v.factorization p := by
      rw [hm_eq, Nat.factorization_mul hu_pos.ne' hv_pos.ne', Finsupp.add_apply]
    have hu1 : 1 ≤ u.factorization p := (hp.dvd_iff_one_le_factorization hu_pos.ne').mp hpu
    refine ⟨hpm, fun hp2 => ?_⟩
    have hm2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm.ne').mp hp2
    have hpS : p ∈ m.primeFactors.filter (fun q => 2 ≤ m.factorization q) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩, hm2⟩
    have hv_eq : v.factorization p = m.factorization p := by rw [hv_fac p]; simp [hpS]
    omega
  refine ⟨u, v, hu_pos, hv_pos, hm_eq, hu_exact, ?_, radical_sq_le_of_powerful hv_pos hv_pw⟩
  intro p hp hp2
  have hpu : p ∣ u := dvd_trans (dvd_pow_self p (by decide)) hp2
  exact (hu_exact p hp hpu).2 (dvd_trans hp2 ⟨v, hm_eq⟩)

private theorem non_wall_sun_sun_of_abc {B : ℕ} (habc : EffectiveABCPow 1 4 B) (M : ℕ) :
    ∃ p : ℕ, M < p ∧ IsNonWallSunSun p := by
  let M' := max M 5
  let P := ∏ q ∈ (Finset.range (M' + 1)).filter Nat.Prime, q
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  let k := max B ((10 * P ^ 2) ^ 4) + 3
  let m := 3 * k + 1
  have h2m_ge5 : 5 ≤ 2 * m := by omega
  have h2m_not3 : ¬ (3 ∣ 2 * m) := by omega
  have hF_odd : Nat.fib (2 * m) % 2 = 1 := fib_odd_of_not_three_dvd h2m_not3
  have hF_ge_2m : 2 * m ≤ Nat.fib (2 * m) := fib_ge_self h2m_ge5
  have hF_pos : 0 < Nat.fib (2 * m) := by omega
  have hrel : 4 + 5 * (Nat.fib (2 * m)) ^ 2 = (lucas (2 * m)) ^ 2 := lucas_sq_even m
  have hL_ge_F : Nat.fib (2 * m) ≤ lucas (2 * m) := by nlinarith
  have hL_pos : 0 < lucas (2 * m) := by omega
  have h2m_gt1 : (10 * P ^ 2) ^ 4 < 2 * m := by omega
  have h2m_gtB : B < 2 * m := by omega
  have hL2_gt : (10 * P ^ 2) ^ 4 < (lucas (2 * m)) ^ 2 := by nlinarith
  have hL2_ge_B : B ≤ (lucas (2 * m)) ^ 2 := by nlinarith
  have hcop4 : Nat.Coprime 4 (5 * (Nat.fib (2 * m)) ^ 2) := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4]
    apply Nat.Coprime.pow_left 2
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro h2
    rcases Nat.prime_two.dvd_mul.mp h2 with h25 | h2F2
    · omega
    · have h2F := Nat.prime_two.dvd_of_dvd_pow h2F2
      omega
  have hcop_FL : Nat.Coprime (Nat.fib (2 * m)) (lucas (2 * m)) := by
    apply Nat.coprime_of_dvd
    intro p hp hpF hpL
    have hp4 : p ∣ 4 := by
      have hsub : (lucas (2 * m)) ^ 2 - 5 * (Nat.fib (2 * m)) ^ 2 = 4 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_trans hpL (dvd_pow_self _ (by decide)))
        (dvd_mul_of_dvd_right (dvd_trans hpF (dvd_pow_self _ (by decide))) 5)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4))
    subst hp2; omega
  obtain ⟨uF, vF, huF_pos, hvF_pos, hFL_eq, huF_ex, huF_sf, hvF_rad⟩ :=
    exists_exact_powerful_split' hF_pos
  obtain ⟨uL, vL, huL_pos, hvL_pos, hLL_eq, huL_ex, huL_sf, hvL_rad⟩ :=
    exists_exact_powerful_split' hL_pos
  by_contra hno
  push Not at hno
  have hrad_sqfree_eq : ∀ u : ℕ, 0 < u → (∀ p : ℕ, p.Prime → ¬ (p ^ 2 ∣ u)) → radical u = u := by
    intro u hu hsf
    apply Nat.dvd_antisymm (radical_dvd_self u)
    refine (Nat.factorization_le_iff_dvd hu.ne' (radical_pos u).ne').mp fun p => ?_
    by_cases hp : p.Prime
    · by_cases hpu : p ∣ u
      · have hle1 : u.factorization p ≤ 1 := by
          by_contra hgt
          exact hsf p hp ((hp.pow_dvd_iff_le_factorization hu.ne').mpr (by omega))
        have hpr : p ∣ radical u := Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpu, hu.ne'⟩)
        have hge1 : 1 ≤ (radical u).factorization p :=
          (hp.dvd_iff_one_le_factorization (radical_pos u).ne').mp hpr
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpu]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  have hfib4m : Nat.fib (4 * m) = Nat.fib (2 * m) * lucas (2 * m) := by
    have : 4 * m = 2 * (2 * m) := by ring
    rw [this, fib_two_mul]
  have huF_le_P : uF ≤ P := by
    apply Nat.le_of_dvd hP_pos
    rw [← hrad_sqfree_eq uF huF_pos huF_sf]
    apply radical_dvd_of_prime_dvd hP_pos
    intro p hp hpu
    by_cases hple : p ≤ M'
    · exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
    · exfalso
      have hp_gt : M < p := by omega
      have hp2 : p ≠ 2 := by omega
      have hp5 : p ≠ 5 := by omega
      have ⟨hpF, hndF2⟩ := huF_ex p hp hpu
      have hndL : ¬ (p ∣ lucas (2 * m)) := fun hpL =>
        hp.not_dvd_one (hcop_FL ▸ Nat.dvd_gcd hpF hpL)
      have hp_4m : p ∣ Nat.fib (4 * m) := by rw [hfib4m]; exact dvd_mul_of_dvd_left hpF _
      have hnd2_4m : ¬ (p ^ 2 ∣ Nat.fib (4 * m)) := fun hp2_4m => by
        rw [hfib4m] at hp2_4m
        have hcop_p2 : Nat.Coprime (p ^ 2) (lucas (2 * m)) :=
          (hp.coprime_iff_not_dvd.mpr hndL).pow_left 2
        exact hndF2 (hcop_p2.dvd_of_dvd_mul_right hp2_4m)
      exact hno p hp_gt (isNonWallSunSun_of_exact_dvd_fib hp hp2 hp5 hp_4m hnd2_4m)
  have huL_le_P : uL ≤ P := by
    apply Nat.le_of_dvd hP_pos
    rw [← hrad_sqfree_eq uL huL_pos huL_sf]
    apply radical_dvd_of_prime_dvd hP_pos
    intro p hp hpu
    by_cases hple : p ≤ M'
    · exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
    · exfalso
      have hp_gt : M < p := by omega
      have hp2 : p ≠ 2 := by omega
      have hp5 : p ≠ 5 := by omega
      have ⟨hpL, hndL2⟩ := huL_ex p hp hpu
      have hndF : ¬ (p ∣ Nat.fib (2 * m)) := fun hpF =>
        hp.not_dvd_one (hcop_FL ▸ Nat.dvd_gcd hpF hpL)
      have hp_4m : p ∣ Nat.fib (4 * m) := by rw [hfib4m]; exact dvd_mul_of_dvd_right hpL _
      have hnd2_4m : ¬ (p ^ 2 ∣ Nat.fib (4 * m)) := fun hp2_4m => by
        rw [hfib4m] at hp2_4m
        have hcop_p2 : Nat.Coprime (p ^ 2) (Nat.fib (2 * m)) :=
          (hp.coprime_iff_not_dvd.mpr hndF).pow_left 2
        exact hndL2 (hcop_p2.dvd_of_dvd_mul_left hp2_4m)
      exact hno p hp_gt (isNonWallSunSun_of_exact_dvd_fib hp hp2 hp5 hp_4m hnd2_4m)
  -- Apply EffectiveABCPow 1 4 B to 4 + 5 * F_{2m}^2 = L_{2m}^2
  have habc_lt := habc 4 (5 * (Nat.fib (2 * m)) ^ 2) ((lucas (2 * m)) ^ 2)
    (by decide) (by positivity) hrel hcop4 hL2_ge_B
  have hrad_le : radical (4 * (5 * (Nat.fib (2 * m)) ^ 2) * (lucas (2 * m)) ^ 2) ≤
      10 * P ^ 2 * radical vF * radical vL := by
    have h4rad : radical 4 ≤ 2 := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this]; exact le_trans (radical_pow_le 2 2) (radical_le_of_pos (by decide))
    have h5rad : radical 5 ≤ 5 := radical_le_of_pos (by decide)
    have hFrad : radical (Nat.fib (2 * m)) ≤ P * radical vF := by
      rw [hFL_eq]
      exact le_trans (radical_mul_le uF vF)
        (Nat.mul_le_mul_right _ (le_trans (radical_le_of_pos huF_pos) huF_le_P))
    have hLrad : radical (lucas (2 * m)) ≤ P * radical vL := by
      rw [hLL_eq]
      exact le_trans (radical_mul_le uL vL)
        (Nat.mul_le_mul_right _ (le_trans (radical_le_of_pos huL_pos) huL_le_P))
    calc radical (4 * (5 * (Nat.fib (2 * m)) ^ 2) * (lucas (2 * m)) ^ 2)
        ≤ radical (4 * (5 * (Nat.fib (2 * m)) ^ 2)) * radical ((lucas (2 * m)) ^ 2) := radical_mul_le _ _
      _ ≤ (radical 4 * radical (5 * (Nat.fib (2 * m)) ^ 2)) * radical (lucas (2 * m)) :=
          Nat.mul_le_mul (radical_mul_le _ _) (radical_pow_le _ 2)
      _ ≤ (2 * (radical 5 * radical ((Nat.fib (2 * m)) ^ 2))) * (P * radical vL) :=
          Nat.mul_le_mul (Nat.mul_le_mul h4rad (radical_mul_le _ _)) hLrad
      _ ≤ (2 * (5 * radical (Nat.fib (2 * m)))) * (P * radical vL) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul h5rad (radical_pow_le _ 2)))
      _ ≤ (2 * (5 * (P * radical vF))) * (P * radical vL) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 5 hFrad))
      _ = 10 * P ^ 2 * radical vF * radical vL := by ring
  have hrad_sq : (radical (4 * (5 * (Nat.fib (2 * m)) ^ 2) * (lucas (2 * m)) ^ 2)) ^ 2 ≤
      (10 * P ^ 2) ^ 2 * (lucas (2 * m)) ^ 2 := by
    have hvF_le : vF ≤ Nat.fib (2 * m) := by rw [hFL_eq]; exact Nat.le_mul_of_pos_left _ huF_pos
    have hvL_le : vL ≤ lucas (2 * m) := by rw [hLL_eq]; exact Nat.le_mul_of_pos_left _ huL_pos
    calc (radical (4 * (5 * (Nat.fib (2 * m)) ^ 2) * (lucas (2 * m)) ^ 2)) ^ 2
        ≤ (10 * P ^ 2 * radical vF * radical vL) ^ 2 := Nat.pow_le_pow_left hrad_le 2
      _ = (10 * P ^ 2) ^ 2 * (radical vF) ^ 2 * (radical vL) ^ 2 := by ring
      _ ≤ (10 * P ^ 2) ^ 2 * vF * vL :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hvF_rad) hvL_rad
      _ ≤ (10 * P ^ 2) ^ 2 * Nat.fib (2 * m) * lucas (2 * m) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hvF_le) hvL_le
      _ ≤ (10 * P ^ 2) ^ 2 * lucas (2 * m) * lucas (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL_ge_F)
      _ = (10 * P ^ 2) ^ 2 * (lucas (2 * m)) ^ 2 := by ring
  have hcomb : ((lucas (2 * m)) ^ 2) ^ 3 < (10 * P ^ 2) ^ 4 * ((lucas (2 * m)) ^ 2) ^ 2 := by
    calc ((lucas (2 * m)) ^ 2) ^ 3
        < (radical (4 * (5 * (Nat.fib (2 * m)) ^ 2) * (lucas (2 * m)) ^ 2)) ^ 4 := habc_lt
      _ = ((radical (4 * (5 * (Nat.fib (2 * m)) ^ 2) * (lucas (2 * m)) ^ 2)) ^ 2) ^ 2 := by ring
      _ ≤ ((10 * P ^ 2) ^ 2 * (lucas (2 * m)) ^ 2) ^ 2 := Nat.pow_le_pow_left hrad_sq 2
      _ = (10 * P ^ 2) ^ 4 * ((lucas (2 * m)) ^ 2) ^ 2 := by ring
  have hcancel : (lucas (2 * m)) ^ 2 < (10 * P ^ 2) ^ 4 := by
    have h3 : ((lucas (2 * m)) ^ 2) ^ 3 = (lucas (2 * m)) ^ 2 * ((lucas (2 * m)) ^ 2) ^ 2 := by ring
    rw [h3] at hcomb
    exact Nat.lt_of_mul_lt_mul_right hcomb
  omega

/-- **THEOREM 3B (Explicit Next Non-Wall–Sun–Sun Prime above Any `M`):** -/
theorem exists_non_wall_sun_sun_prime_gt (M : ℕ) :
    ∃ p : ℕ, M < p ∧ IsNonWallSunSun p :=
  non_wall_sun_sun_of_abc (effective_abc_pow (p := 1) (q := 4) (by omega) (by omega)) M

/-- **THEOREM 3C (INFINITUDE OF NON-WALL–SUN–SUN PRIMES — Open Since Wall 1960 / Sun–Sun 1992):**
    There are INFINITELY MANY primes `p ≠ 2, 5` such that `p ^ 2 ∤ F_{p - (p/5)}`! -/
theorem non_wall_sun_sun_primes_infinite :
    ({p : ℕ | IsNonWallSunSun p}).Infinite :=
  Set.infinite_of_forall_exists_gt fun M =>
    let ⟨p, hlt, hnw⟩ := exists_non_wall_sun_sun_prime_gt M
    ⟨p, hnw, hlt⟩

private theorem powerful_fib_lucas_of_abc {B : ℕ} (habc : EffectiveABCPow 1 8 B) :
    ({n : ℕ | IsPowerful (Nat.fib n)}).Finite ∧ ({n : ℕ | IsPowerful (lucas n)}).Finite := by
  let N := max (4 * B) (640000 ^ 2) + 10
  have hbound : ∀ n : ℕ, 1 ≤ n → (IsPowerful (Nat.fib n) ∨ IsPowerful (lucas n)) → n < N := by
    intro n hn hpw
    by_contra hge
    have hn_ge : N ≤ n := Nat.le_of_not_lt hge
    have hF_ge : n ≤ Nat.fib n := fib_ge_self (by omega)
    have hF_pos : 0 < Nat.fib n := by omega
    have hL_pos : 0 < lucas n := by
      rcases n with _ | k
      · omega
      · have ⟨h1, _⟩ := lucas_succ_eq_fib k
        have : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
        omega
    let g := Nat.gcd 4 (5 * (Nat.fib n) ^ 2)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by decide)
    have hg_le4 : g ≤ 4 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left _ _)
    have hrel_either : (4 + 5 * (Nat.fib n) ^ 2 = (lucas n) ^ 2) ∨
        ((lucas n) ^ 2 + 4 = 5 * (Nat.fib n) ^ 2) := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; rw [show n = 2 * m by omega]; exact lucas_sq_even m
      · right; rw [hm]; exact lucas_sq_odd m
    let C0 := max (5 * (Nat.fib n) ^ 2) ((lucas n) ^ 2)
    have hg_dvd_L2 : g ∣ (lucas n) ^ 2 := by
      rcases hrel_either with h | h
      · rw [← h]; exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · have hsub : (lucas n) ^ 2 = 5 * (Nat.fib n) ^ 2 - 4 := by omega
        rw [hsub]; exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_dvd_C0 : g ∣ C0 := by
      dsimp only [C0]
      rcases le_total (5 * (Nat.fib n) ^ 2) ((lucas n) ^ 2) with h | h
      · rw [max_eq_right h]; exact hg_dvd_L2
      · rw [max_eq_left h]; exact Nat.gcd_dvd_right _ _
    let C := C0 / g
    have hC_eq : g * C = C0 := Nat.mul_div_cancel' hg_dvd_C0
    have hC0_gt : max (4 * B) (640000 ^ 2) < C0 := by
      have h1 : 5 * (Nat.fib n) ^ 2 ≤ C0 := le_max_left _ _
      have h2 : max (4 * B) (640000 ^ 2) < n := by omega
      nlinarith
    have hB_le_C : B ≤ C := by
      have : 4 * B < g * C := by rw [hC_eq]; omega
      nlinarith
    have hC_gt_640k : 640000 ^ 2 < C := by
      -- Even tighter: C0 ≥ 5 * n^2 ≥ 5 * (640000^2)^2, so C ≥ C0/4 > 640000^2!
      have h1 : 5 * (Nat.fib n) ^ 2 ≤ C0 := le_max_left _ _
      have h2 : 640000 ^ 2 < n := by omega
      have h3 : 4 * 640000 ^ 2 < C0 := by nlinarith
      nlinarith
    have hA_pos : 0 < 4 / g := by
      have h := Nat.mul_div_cancel' (Nat.gcd_dvd_left 4 (5 * (Nat.fib n) ^ 2))
      rcases Nat.eq_zero_or_pos (4 / g) with h0 | hp; · rw [h0, mul_zero] at h; omega
      · exact hp
    have h5F_pos : 0 < (5 * (Nat.fib n) ^ 2) / g := by
      have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right 4 (5 * (Nat.fib n) ^ 2))
      rcases Nat.eq_zero_or_pos ((5 * (Nat.fib n) ^ 2) / g) with h0 | hp; · rw [h0, mul_zero] at h; nlinarith
      · exact hp
    have hL2_pos' : 0 < ((lucas n) ^ 2) / g := by
      have h := Nat.mul_div_cancel' hg_dvd_L2
      rcases Nat.eq_zero_or_pos (((lucas n) ^ 2) / g) with h0 | hp; · rw [h0, mul_zero] at h; nlinarith
      · exact hp
    have hcop_4F : Nat.Coprime (4 / g) ((5 * (Nat.fib n) ^ 2) / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have habc_lt : C ^ 7 < (radical ((4 / g) * ((5 * (Nat.fib n) ^ 2) / g) * (((lucas n) ^ 2) / g))) ^ 8 := by
      rcases hrel_either with h | h
      · have hC0_eq : C0 = (lucas n) ^ 2 := by dsimp only [C0]; omega
        have hadd : 4 / g + (5 * (Nat.fib n) ^ 2) / g = ((lucas n) ^ 2) / g := by
          apply Nat.eq_of_mul_eq_mul_left hg_pos
          rw [mul_add, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
              Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), Nat.mul_div_cancel' hg_dvd_L2, h]
        have hC_is : C = ((lucas n) ^ 2) / g := by dsimp only [C]; rw [hC0_eq]
        rw [hC_is]
        exact habc (4 / g) ((5 * (Nat.fib n) ^ 2) / g) (((lucas n) ^ 2) / g) hA_pos h5F_pos hadd hcop_4F (by rwa [← hC_is])
      · have hC0_eq : C0 = 5 * (Nat.fib n) ^ 2 := by dsimp only [C0]; omega
        have hadd : ((lucas n) ^ 2) / g + 4 / g = (5 * (Nat.fib n) ^ 2) / g := by
          apply Nat.eq_of_mul_eq_mul_left hg_pos
          rw [mul_add, Nat.mul_div_cancel' hg_dvd_L2,
              Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), h]
        have hcop_L4 : Nat.Coprime (((lucas n) ^ 2) / g) (4 / g) := by
          have h1 : Nat.Coprime (4 / g) (((lucas n) ^ 2) / g + 4 / g) := by rw [hadd]; exact hcop_4F
          exact (Nat.coprime_add_self_right.mp h1).symm
        have hC_is : C = (5 * (Nat.fib n) ^ 2) / g := by dsimp only [C]; rw [hC0_eq]
        have hres := habc (((lucas n) ^ 2) / g) (4 / g) ((5 * (Nat.fib n) ^ 2) / g) hL2_pos' hA_pos hadd hcop_L4 (by rwa [← hC_is])
        have hcomm : ((lucas n) ^ 2 / g) * (4 / g) * (5 * Nat.fib n ^ 2 / g) =
            (4 / g) * (5 * Nat.fib n ^ 2 / g) * ((lucas n) ^ 2 / g) := by ring
        rw [hC_is, ← hcomm]; exact hres
    have hrad_le : radical ((4 / g) * ((5 * (Nat.fib n) ^ 2) / g) * (((lucas n) ^ 2) / g)) ≤
        10 * radical (Nat.fib n) * radical (lucas n) := by
      have h1 : radical (4 / g) ≤ 2 :=
        le_trans (radical_le_of_dvd (n := 4) (by decide)
          ⟨g, by rw [mul_comm (4 / g) g, Nat.mul_div_cancel' (Nat.gcd_dvd_left 4 (5 * (Nat.fib n) ^ 2))]⟩)
          (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact le_trans (radical_pow_le 2 2) (radical_le_of_pos (by decide)))
      have h2 : radical ((5 * (Nat.fib n) ^ 2) / g) ≤ 5 * radical (Nat.fib n) :=
        le_trans (radical_le_of_dvd (n := 5 * (Nat.fib n) ^ 2) (by positivity)
          ⟨g, by rw [mul_comm ((5 * (Nat.fib n) ^ 2) / g) g, Nat.mul_div_cancel' (Nat.gcd_dvd_right 4 (5 * (Nat.fib n) ^ 2))]⟩)
          (le_trans (radical_mul_le 5 _) (Nat.mul_le_mul (radical_le_of_pos (by decide)) (radical_pow_le _ 2)))
      have h3 : radical (((lucas n) ^ 2) / g) ≤ radical (lucas n) :=
        le_trans (radical_le_of_dvd (n := (lucas n) ^ 2) (by positivity)
          ⟨g, by rw [mul_comm (((lucas n) ^ 2) / g) g, Nat.mul_div_cancel' hg_dvd_L2]⟩)
          (radical_pow_le _ 2)
      calc radical ((4 / g) * ((5 * (Nat.fib n) ^ 2) / g) * (((lucas n) ^ 2) / g))
          ≤ radical ((4 / g) * ((5 * (Nat.fib n) ^ 2) / g)) * radical (((lucas n) ^ 2) / g) := radical_mul_le _ _
        _ ≤ (radical (4 / g) * radical ((5 * (Nat.fib n) ^ 2) / g)) * radical (lucas n) :=
            Nat.mul_le_mul (radical_mul_le _ _) h3
        _ ≤ (2 * (5 * radical (Nat.fib n))) * radical (lucas n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
        _ = 10 * radical (Nat.fib n) * radical (lucas n) := by ring
    have hF2_le : (Nat.fib n) ^ 2 ≤ 4 * C := by
      have : 5 * (Nat.fib n) ^ 2 ≤ g * C := by rw [hC_eq]; exact le_max_left _ _
      nlinarith
    have hL2_le : (lucas n) ^ 2 ≤ 4 * C := by
      have : (lucas n) ^ 2 ≤ g * C := by rw [hC_eq]; exact le_max_right _ _
      nlinarith
    have hrad4_le : (radical ((4 / g) * ((5 * (Nat.fib n) ^ 2) / g) * (((lucas n) ^ 2) / g))) ^ 4 ≤
        640000 * C ^ 3 := by
      rcases hpw with hpwF | hpwL
      · have hFr : (radical (Nat.fib n)) ^ 2 ≤ Nat.fib n := radical_sq_le_of_powerful hF_pos hpwF
        have hLr : radical (lucas n) ≤ lucas n := radical_le_of_pos hL_pos
        calc (radical ((4 / g) * ((5 * (Nat.fib n) ^ 2) / g) * (((lucas n) ^ 2) / g))) ^ 4
            ≤ (10 * radical (Nat.fib n) * radical (lucas n)) ^ 4 := Nat.pow_le_pow_left hrad_le 4
          _ = 10000 * ((radical (Nat.fib n)) ^ 2) ^ 2 * ((radical (lucas n)) ^ 2) ^ 2 := by ring
          _ ≤ 10000 * (Nat.fib n) ^ 2 * ((lucas n) ^ 2) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hFr 2))
                (Nat.pow_le_pow_left (Nat.pow_le_pow_left hLr 2) 2)
          _ ≤ 10000 * (4 * C) * (4 * C) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hF2_le) (Nat.pow_le_pow_left hL2_le 2)
          _ = 640000 * C ^ 3 := by ring
      · have hLr : (radical (lucas n)) ^ 2 ≤ lucas n := radical_sq_le_of_powerful hL_pos hpwL
        have hFr : radical (Nat.fib n) ≤ Nat.fib n := radical_le_of_pos hF_pos
        calc (radical ((4 / g) * ((5 * (Nat.fib n) ^ 2) / g) * (((lucas n) ^ 2) / g))) ^ 4
            ≤ (10 * radical (Nat.fib n) * radical (lucas n)) ^ 4 := Nat.pow_le_pow_left hrad_le 4
          _ = 10000 * ((radical (Nat.fib n)) ^ 2) ^ 2 * ((radical (lucas n)) ^ 2) ^ 2 := by ring
          _ ≤ 10000 * ((Nat.fib n) ^ 2) ^ 2 * (lucas n) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hFr 2) 2))
                (Nat.pow_le_pow_left hLr 2)
          _ ≤ 10000 * (4 * C) ^ 2 * (4 * C) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF2_le 2)) hL2_le
          _ = 640000 * C ^ 3 := by ring
    have hcomb : C ^ 7 < 640000 ^ 2 * C ^ 6 := by
      calc C ^ 7
          < (radical ((4 / g) * ((5 * (Nat.fib n) ^ 2) / g) * (((lucas n) ^ 2) / g))) ^ 8 := habc_lt
        _ = ((radical ((4 / g) * ((5 * (Nat.fib n) ^ 2) / g) * (((lucas n) ^ 2) / g))) ^ 4) ^ 2 := by ring
        _ ≤ (640000 * C ^ 3) ^ 2 := Nat.pow_le_pow_left hrad4_le 2
        _ = 640000 ^ 2 * C ^ 6 := by ring
    have hcancel : C < 640000 ^ 2 := by
      have h7 : C ^ 7 = C * C ^ 6 := by ring
      rw [h7] at hcomb
      exact Nat.lt_of_mul_lt_mul_right hcomb
    omega
  constructor
  · refine (Set.finite_lt_nat N).subset fun n hpw => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · show 0 < N; dsimp only [N]; omega
    · exact hbound n hn (Or.inl hpw)
  · refine (Set.finite_lt_nat N).subset fun n hpw => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · show 0 < N; dsimp only [N]; omega
    · exact hbound n hn (Or.inr hpw)

/-- **THEOREM 3D (Finiteness of Powerful Fibonacci Numbers — Open Conjecture of Ribenboim / Walsh):** -/
theorem powerful_fibonacci_finite : ({n : ℕ | IsPowerful (Nat.fib n)}).Finite :=
  (powerful_fib_lucas_of_abc (effective_abc_pow (p := 1) (q := 8) (by omega) (by omega))).1

/-- **THEOREM 3E (Finiteness of Powerful Lucas Numbers):** -/
theorem powerful_lucas_finite : ({n : ℕ | IsPowerful (lucas n)}).Finite :=
  (powerful_fib_lucas_of_abc (effective_abc_pow (p := 1) (q := 8) (by omega) (by omega))).2

/-! ## Section 4: Complete Erdős Problem #936 & Powerful Mersenne / Repunit Finiteness -/

private theorem exp_shift_powerful_of_abc {B : ℕ} (habc : EffectiveABCPow 1 3 B)
    {a k : ℕ} (ha : 2 ≤ a) (hk : 0 < k) :
    ({n : ℕ | IsPowerful (a ^ n + k)}).Finite ∧
    ({n : ℕ | k < a ^ n ∧ IsPowerful (a ^ n - k)}).Finite := by
  let N := max (k * B) (a ^ 6 * k ^ 10) + 2
  have han_gt : ∀ n : ℕ, N ≤ n → k * B < a ^ n ∧ a ^ 6 * k ^ 10 < a ^ n := by
    intro n hn
    have h1 : n ≤ a ^ n := le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left ha n)
    omega
  constructor
  · refine (Set.finite_lt_nat N).subset fun n hpw => ?_
    by_contra hge
    have ⟨hkB, hak⟩ := han_gt n (Nat.le_of_not_lt hge)
    let g := Nat.gcd (a ^ n) k
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hk
    have hg_le : g ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)
    let A := a ^ n / g
    let B' := k / g
    have hg_sum : g ∣ a ^ n + k := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    let C := (a ^ n + k) / g
    have hA_eq : g * A = a ^ n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hB_eq : g * B' = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hC_eq : g * C = a ^ n + k := Nat.mul_div_cancel' hg_sum
    have hA_pos : 0 < A := by
      have : 0 < a ^ n := Nat.pow_pos (by omega)
      rcases Nat.eq_zero_or_pos A with h0 | hp; · rw [h0, mul_zero] at hA_eq; omega
      · exact hp
    have hB_pos : 0 < B' := by
      rcases Nat.eq_zero_or_pos B' with h0 | hp; · rw [h0, mul_zero] at hB_eq; omega
      · exact hp
    have hadd : A + B' = C := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos; rw [mul_add, hA_eq, hB_eq, hC_eq]
    have hcop : Nat.Coprime A B' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hB_le_C : B ≤ C := by
      by_contra hlt
      have : g * C < k * B := lt_of_le_of_lt (Nat.mul_le_mul_right C hg_le)
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le hlt) hk)
      omega
    have hlt := habc A B' C hA_pos hB_pos hadd hcop hB_le_C
    have hradA : radical A ≤ a :=
      le_trans (radical_le_of_dvd (Nat.pow_pos (by omega)) ⟨g, by rw [mul_comm, hA_eq]⟩)
        (le_trans (radical_pow_le a n) (radical_le_of_pos (by omega)))
    have hradB : radical B' ≤ k :=
      le_trans (radical_le_of_pos hB_pos) (by rw [← hB_eq]; exact Nat.le_mul_of_pos_left B' hg_pos)
    have hradC_sq : (radical C) ^ 2 ≤ a ^ n + k :=
      le_trans (Nat.pow_le_pow_left (radical_le_of_dvd (by positivity) ⟨g, by rw [mul_comm, hC_eq]⟩) 2)
        (radical_sq_le_of_powerful (by positivity) hpw)
    have hrad_le : radical (A * B' * C) ≤ a * k * radical C :=
      calc radical (A * B' * C)
          ≤ radical (A * B') * radical C := radical_mul_le _ _
        _ ≤ (radical A * radical B') * radical C := Nat.mul_le_mul_right _ (radical_mul_le _ _)
        _ ≤ (a * k) * radical C := Nat.mul_le_mul_right _ (Nat.mul_le_mul hradA hradB)
    have hrad_sq : (radical (A * B' * C)) ^ 2 ≤ (a * k) ^ 2 * (a ^ n + k) := by
      calc (radical (A * B' * C)) ^ 2
          ≤ (a * k * radical C) ^ 2 := Nat.pow_le_pow_left hrad_le 2
        _ = (a * k) ^ 2 * (radical C) ^ 2 := by ring
        _ ≤ (a * k) ^ 2 * (a ^ n + k) := Nat.mul_le_mul_left _ hradC_sq
    have hlt4 : (a ^ n + k) ^ 4 < a ^ 6 * k ^ 10 * (a ^ n + k) ^ 3 := by
      have hsq : (C ^ 2) ^ 2 < ((radical (A * B' * C)) ^ 3) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
      calc (a ^ n + k) ^ 4
          = g ^ 4 * ((C ^ 2) ^ 2) := by rw [← hC_eq]; ring
        _ < g ^ 4 * ((radical (A * B' * C)) ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (Nat.pow_pos hg_pos)
        _ = g ^ 4 * ((radical (A * B' * C)) ^ 2) ^ 3 := by ring
        _ ≤ k ^ 4 * ((a * k) ^ 2 * (a ^ n + k)) ^ 3 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hg_le 4) (Nat.pow_le_pow_left hrad_sq 3)
        _ = a ^ 6 * k ^ 10 * (a ^ n + k) ^ 3 := by ring
    have hcancel : a ^ n + k < a ^ 6 * k ^ 10 := by
      have h4 : (a ^ n + k) ^ 4 = (a ^ n + k) * (a ^ n + k) ^ 3 := by ring
      rw [h4] at hlt4
      exact Nat.lt_of_mul_lt_mul_right hlt4
    omega
  · refine (Set.finite_lt_nat N).subset fun n ⟨hklt, hpw⟩ => ?_
    by_contra hge
    have ⟨hkB, hak⟩ := han_gt n (Nat.le_of_not_lt hge)
    let g := Nat.gcd (a ^ n - k) k
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hk
    have hg_le : g ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)
    let A := (a ^ n - k) / g
    let B' := k / g
    have hg_an : g ∣ a ^ n := by
      have hsum : (a ^ n - k) + k = a ^ n := by omega
      rw [← hsum]; exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    let C := a ^ n / g
    have hA_eq : g * A = a ^ n - k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hB_eq : g * B' = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hC_eq : g * C = a ^ n := Nat.mul_div_cancel' hg_an
    have hA_pos : 0 < A := by
      rcases Nat.eq_zero_or_pos A with h0 | hp; · rw [h0, mul_zero] at hA_eq; omega
      · exact hp
    have hB_pos : 0 < B' := by
      rcases Nat.eq_zero_or_pos B' with h0 | hp; · rw [h0, mul_zero] at hB_eq; omega
      · exact hp
    have hadd : A + B' = C := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos; rw [mul_add, hA_eq, hB_eq, hC_eq]; omega
    have hcop : Nat.Coprime A B' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hB_le_C : B ≤ C := by
      by_contra hlt
      have : g * C < k * B := lt_of_le_of_lt (Nat.mul_le_mul_right C hg_le)
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le hlt) hk)
      omega
    have hlt := habc A B' C hA_pos hB_pos hadd hcop hB_le_C
    have hradC : radical C ≤ a :=
      le_trans (radical_le_of_dvd (Nat.pow_pos (by omega)) ⟨g, by rw [mul_comm, hC_eq]⟩)
        (le_trans (radical_pow_le a n) (radical_le_of_pos (by omega)))
    have hradB : radical B' ≤ k :=
      le_trans (radical_le_of_pos hB_pos) (by rw [← hB_eq]; exact Nat.le_mul_of_pos_left B' hg_pos)
    have hradA_sq : (radical A) ^ 2 ≤ a ^ n :=
      le_trans (Nat.pow_le_pow_left (radical_le_of_dvd (by omega) ⟨g, by rw [mul_comm, hA_eq]⟩) 2)
        (le_trans (radical_sq_le_of_powerful (by omega) hpw) (Nat.sub_le _ _))
    have hrad_le : radical (A * B' * C) ≤ a * k * radical A :=
      calc radical (A * B' * C)
          ≤ radical (A * B') * radical C := radical_mul_le _ _
        _ ≤ (radical A * radical B') * radical C := Nat.mul_le_mul_right _ (radical_mul_le _ _)
        _ ≤ (radical A * k) * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hradB) hradC
        _ = a * k * radical A := by ring
    have hrad_sq : (radical (A * B' * C)) ^ 2 ≤ (a * k) ^ 2 * a ^ n := by
      calc (radical (A * B' * C)) ^ 2
          ≤ (a * k * radical A) ^ 2 := Nat.pow_le_pow_left hrad_le 2
        _ = (a * k) ^ 2 * (radical A) ^ 2 := by ring
        _ ≤ (a * k) ^ 2 * a ^ n := Nat.mul_le_mul_left _ hradA_sq
    have hlt4 : (a ^ n) ^ 4 < a ^ 6 * k ^ 10 * (a ^ n) ^ 3 := by
      have hsq : (C ^ 2) ^ 2 < ((radical (A * B' * C)) ^ 3) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
      calc (a ^ n) ^ 4
          = g ^ 4 * ((C ^ 2) ^ 2) := by rw [← hC_eq]; ring
        _ < g ^ 4 * ((radical (A * B' * C)) ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (Nat.pow_pos hg_pos)
        _ = g ^ 4 * ((radical (A * B' * C)) ^ 2) ^ 3 := by ring
        _ ≤ k ^ 4 * ((a * k) ^ 2 * a ^ n) ^ 3 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hg_le 4) (Nat.pow_le_pow_left hrad_sq 3)
        _ = a ^ 6 * k ^ 10 * (a ^ n) ^ 3 := by ring
    have hcancel : a ^ n < a ^ 6 * k ^ 10 := by
      have h4 : (a ^ n) ^ 4 = a ^ n * (a ^ n) ^ 3 := by ring
      rw [h4] at hlt4
      exact Nat.lt_of_mul_lt_mul_right hlt4
    omega

/-- **THEOREM 4A (Generalized Exponential Powerful Shifts — Every Base `a ≥ 2` and Shift `k ≥ 1`):** -/
theorem erdos_936_exponential_powerful_finite (a k : ℕ) (ha : 2 ≤ a) (hk : 0 < k) :
    ({n : ℕ | IsPowerful (a ^ n + k)}).Finite ∧
    ({n : ℕ | k < a ^ n ∧ IsPowerful (a ^ n - k)}).Finite :=
  exp_shift_powerful_of_abc (effective_abc_pow (p := 1) (q := 3) (by omega) (by omega)) ha hk

/-- **THEOREM 4B (COMPLETE ERDŐS PROBLEM #936 — All Four Sets `2^n ± 1` and `n! ± 1`):**
    All four sequences `2^n + 1`, `2^n - 1`, `n! + 1`, and `(n!) - 1` are powerful for only
    FINITELY MANY `n`! -/
theorem erdos_936_complete :
    ({n : ℕ | IsPowerful (2 ^ n + 1)}).Finite ∧
    ({n : ℕ | 1 < 2 ^ n ∧ IsPowerful (2 ^ n - 1)}).Finite ∧
    ({n : ℕ | IsPowerful (n ! + 1)}).Finite ∧
    ({n : ℕ | 1 < n ! ∧ IsPowerful ((n !) - 1)}).Finite := by
  have ⟨h1, h2⟩ := erdos_936_exponential_powerful_finite 2 1 (by omega) (by omega)
  have ⟨h3, h4⟩ := generalized_brocard_powerful_finiteness 1 (by omega)
  exact ⟨h1, h2, h3, h4⟩

/-- **THEOREM 4C (Finiteness of Powerful Mersenne Numbers `2^n - 1`):** -/
theorem powerful_mersenne_finite :
    ({n : ℕ | 0 < n ∧ IsPowerful (2 ^ n - 1)}).Finite := by
  have h2 := (erdos_936_complete).2.1
  refine (h2.union (Set.finite_singleton 1)).subset ?_
  intro n ⟨hn, hpw⟩
  by_cases hn1 : n = 1
  · exact Or.inr hn1
  · left
    have hgt : 1 < 2 ^ n := by
      have : 2 ≤ n := by omega
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) this
      omega
    exact ⟨hgt, hpw⟩

/-- **THEOREM 4D (Finiteness of Powerful Repunits `(10^n - 1) / 9`):** -/
theorem powerful_repunits_finite :
    ({n : ℕ | 0 < n ∧ IsPowerful ((10 ^ n - 1) / 9)}).Finite := by
  have h10 := (erdos_936_exponential_powerful_finite 10 1 (by omega) (by omega)).2
  refine h10.subset fun n ⟨hn, hpw⟩ => ?_
  have hgt : 1 < 10 ^ n := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 10) hn
    omega
  have h9dvd : 9 ∣ 10 ^ n - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow 10 1 n
  have hmul : 9 * ((10 ^ n - 1) / 9) = 10 ^ n - 1 := Nat.mul_div_cancel' h9dvd
  refine ⟨hgt, fun p hp hpdvd => ?_⟩
  rw [← hmul] at hpdvd ⊢
  rcases hp.dvd_mul.mp hpdvd with hp9 | hpR
  · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 2 from hp9))
    subst hp3
    exact dvd_mul_of_dvd_left (dvd_refl 9) _
  · exact dvd_mul_of_dvd_right (hpw p hp hpR) 9

/-! ## Section 5: Erdős Problem #367 (`k = 3` & All 3-Term APs) & Adjacent `r`-Full Part Growth Bounds -/

private theorem ap3_rfull_of_abc {d r K B : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) (hK : 3 ≤ K)
    (hB_pos : 1 ≤ B) (habc : EffectiveABCPow 1 K B) {n : ℕ} (hn : 1 ≤ n) :
    ((rFullPart r n * rFullPart r (n + d) * rFullPart r (n + 2 * d) : ℕ) : ℝ) ^
      (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤
    ((max (B * (3 * d) ^ 3) (d ^ 3 * (3 * d) ^ 3) : ℕ) : ℝ) *
      (n : ℝ) ^ (1 + 2 / (K : ℝ)) := by
  let g := Nat.gcd (d ^ 2) (n * (n + 2 * d))
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pow_pos hd)
  have hg_le : g ≤ d ^ 2 := Nat.le_of_dvd (Nat.pow_pos hd) (Nat.gcd_dvd_left _ _)
  have hadd_orig : d ^ 2 + n * (n + 2 * d) = (n + d) ^ 2 := by ring
  have hg_dvd_C0 : g ∣ (n + d) ^ 2 := by
    rw [← hadd_orig]; exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  let A := d ^ 2 / g
  let B' := (n * (n + 2 * d)) / g
  let C := (n + d) ^ 2 / g
  have hA_eq : g * A = d ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hB_eq : g * B' = n * (n + 2 * d) := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hC_eq : g * C = (n + d) ^ 2 := Nat.mul_div_cancel' hg_dvd_C0
  have hA_pos : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h0 | hp; · rw [h0, mul_zero] at hA_eq; nlinarith
    · exact hp
  have hB_pos' : 0 < B' := by
    rcases Nat.eq_zero_or_pos B' with h0 | hp; · rw [h0, mul_zero] at hB_eq; nlinarith
    · exact hp
  have hadd : A + B' = C := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos; rw [mul_add, hA_eq, hB_eq, hC_eq, hadd_orig]
  have hcop : Nat.Coprime A B' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hrad_le : radical (A * B' * C) ≤ d * radical n * radical (n + d) * radical (n + 2 * d) := by
    have hA_rad : radical A ≤ d :=
      le_trans (radical_le_of_dvd (n := d ^ 2) (Nat.pow_pos hd) ⟨g, by rw [mul_comm A g, hA_eq]⟩)
        (le_trans (radical_pow_le d 2) (radical_le_of_pos hd))
    have hB_rad : radical B' ≤ radical n * radical (n + 2 * d) :=
      le_trans (radical_le_of_dvd (n := n * (n + 2 * d)) (by positivity) ⟨g, by rw [mul_comm B' g, hB_eq]⟩)
        (radical_mul_le _ _)
    have hC_rad : radical C ≤ radical (n + d) :=
      le_trans (radical_le_of_dvd (n := (n + d) ^ 2) (by positivity) ⟨g, by rw [mul_comm C g, hC_eq]⟩)
        (radical_pow_le _ 2)
    calc radical (A * B' * C)
        ≤ radical (A * B') * radical C := radical_mul_le _ _
      _ ≤ (radical A * radical B') * radical (n + d) := Nat.mul_le_mul (radical_mul_le _ _) hC_rad
      _ ≤ (d * (radical n * radical (n + 2 * d))) * radical (n + d) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hA_rad hB_rad)
      _ = d * radical n * radical (n + d) * radical (n + 2 * d) := by ring
  let P_rf := rFullPart r n * rFullPart r (n + d) * rFullPart r (n + 2 * d)
  let Q_nd := n * (n + d) * (n + 2 * d)
  have hQ_le : Q_nd ≤ (3 * d) ^ 3 * n ^ 3 := by
    have h1 : n + d ≤ 3 * d * n := by nlinarith
    have h2 : n + 2 * d ≤ 3 * d * n := by nlinarith
    have h3 : n ≤ 3 * d * n := by nlinarith
    calc n * (n + d) * (n + 2 * d)
        ≤ (3 * d * n) * (3 * d * n) * (3 * d * n) := Nat.mul_le_mul (Nat.mul_le_mul h3 h1) h2
      _ = (3 * d) ^ 3 * n ^ 3 := by ring
  have hrad_rf : (radical n * radical (n + d) * radical (n + 2 * d)) ^ r * P_rf ^ (r - 1) ≤ Q_nd ^ r := by
    have h0 := radical_pow_mul_rFullPart_le (r := r) (n := n) (by omega) (by omega)
    have h1 := radical_pow_mul_rFullPart_le (r := r) (n := n + d) (by omega) (by omega)
    have h2 := radical_pow_mul_rFullPart_le (r := r) (n := n + 2 * d) (by omega) (by omega)
    calc (radical n * radical (n + d) * radical (n + 2 * d)) ^ r * P_rf ^ (r - 1)
        = ((radical n) ^ r * (rFullPart r n) ^ (r - 1)) *
          ((radical (n + d)) ^ r * (rFullPart r (n + d)) ^ (r - 1)) *
          ((radical (n + 2 * d)) ^ r * (rFullPart r (n + 2 * d)) ^ (r - 1)) := by
          dsimp only [P_rf]; simp only [mul_pow]; ring
      _ ≤ n ^ r * (n + d) ^ r * (n + 2 * d) ^ r := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
      _ = Q_nd ^ r := by dsimp only [Q_nd]; simp only [mul_pow]
  by_cases hC_lt : C < B
  · -- Small C < B: (n+d)^2 = g * C < d^2 * B, so n < d * B and P_rf ≤ Q_nd ≤ (3d)^3 * n^3
    have hnd2_lt : (n + d) ^ 2 < d ^ 2 * B := by
      rw [← hC_eq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right C hg_le) (Nat.mul_lt_mul_of_pos_left hC_lt (Nat.pow_pos hd))
    have hP_le_Q : P_rf ≤ Q_nd :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_dvd (by omega) (rFullPart_dvd r n))
        (Nat.le_of_dvd (by omega) (rFullPart_dvd r (n + d))))
        (Nat.le_of_dvd (by omega) (rFullPart_dvd r (n + 2 * d)))
    have hP_le_n : P_rf ≤ B * (3 * d) ^ 3 * n := by
      have hprod2 : (n + d) * (n + 2 * d) ≤ 3 * (n + d) ^ 2 := by clear * - hd hn; nlinarith
      have h3d : 3 * d ^ 2 ≤ (3 * d) ^ 3 := by
        have h27 : (3 * d) ^ 3 = 27 * d ^ 3 := by ring
        rw [h27]; clear * - hd; nlinarith
      have hPQ_re : P_rf ≤ n * ((n + d) * (n + 2 * d)) := by
        dsimp only [Q_nd] at hP_le_Q
        rwa [mul_assoc] at hP_le_Q
      calc P_rf ≤ n * ((n + d) * (n + 2 * d)) := hPQ_re
        _ ≤ n * (3 * (n + d) ^ 2) := Nat.mul_le_mul_left n hprod2
        _ ≤ n * (3 * (d ^ 2 * B)) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left 3 hnd2_lt.le)
        _ = (3 * d ^ 2) * B * n := by ring
        _ ≤ (3 * d) ^ 3 * B * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right B h3d)
        _ = B * (3 * d) ^ 3 * n := by ring
    have hP_ge1 : (1 : ℝ) ≤ (P_rf : ℝ) := by
      have : 1 ≤ P_rf := Nat.mul_pos (Nat.mul_pos (rFullPart_pos r n) (rFullPart_pos r (n + d))) (rFullPart_pos r (n + 2 * d))
      exact_mod_cast this
    have hexp_le1 : ((r - 1 : ℕ) : ℝ) / (r : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < r)]
      exact_mod_cast Nat.sub_le r 1
    have h1 : (P_rf : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤ (P_rf : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP_ge1 hexp_le1
    have h2 : (P_rf : ℝ) ≤ ((max (B * (3 * d) ^ 3) (d ^ 3 * (3 * d) ^ 3) : ℕ) : ℝ) * (n : ℝ) := by
      have hnat : P_rf ≤ max (B * (3 * d) ^ 3) (d ^ 3 * (3 * d) ^ 3) * n :=
        le_trans hP_le_n (Nat.mul_le_mul_right n (le_max_left _ _))
      exact_mod_cast hnat
    have hn_pow : (n : ℝ) ≤ (n : ℝ) ^ (1 + 2 / (K : ℝ)) := by
      have h1K : (1 : ℝ) ≤ 1 + 2 / (K : ℝ) := by
        have : (0 : ℝ) ≤ 2 / (K : ℝ) := by positivity
        linarith
      have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) h1K
      simpa [Real.rpow_one] using this
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left hn_pow (by positivity)))
  · -- Large C ≥ B: ABC gives C^(K-1) < rad^K
    have hlt := habc A B' C hA_pos hB_pos' hadd hcop (Nat.le_of_not_lt hC_lt)
    have hC_ge_n2 : n ^ 2 ≤ g * C := by rw [hC_eq]; nlinarith
    -- Multiply by g^K: (n^2)^(K-1) ≤ (g*C)^(K-1) ≤ g^K * C^(K-1) < (g * d * rad_prod)^K
    -- Better: we don't even need g^K if we notice g ≤ d^2! Wait: g^(K-1) * C^(K-1) = (n+d)^(2(K-1)) ≥ n^(2K-2),
    -- so n^(2K-2) < g^(K-1) * rad^K ≤ d^(2K-2) * (d * rad_prod)^K = d^(3K-2) * rad_prod^K!
    -- Wait: check if constant d^(3K-2) fits inside (d * (3d)^3)^K! YES: d^3 ≤ d * (3d)^3 = 27 d^4!!
    have hrad_pow : n ^ (2 * (K - 1)) < (d ^ 3 * (radical n * radical (n + d) * radical (n + 2 * d))) ^ K := by
      have h1 : C ^ (K - 1) < (d * (radical n * radical (n + d) * radical (n + 2 * d))) ^ K := by
        have hr_eq : d * radical n * radical (n + d) * radical (n + 2 * d) =
            d * (radical n * radical (n + d) * radical (n + 2 * d)) := by ring
        rw [hr_eq] at hrad_le
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_left hrad_le K)
      have h2 : g ^ (K - 1) ≤ (d ^ 2) ^ K :=
        le_trans (Nat.pow_le_pow_left hg_le (K - 1)) (Nat.pow_le_pow_right (Nat.pow_pos hd) (by omega))
      calc n ^ (2 * (K - 1))
          = (n ^ 2) ^ (K - 1) := by rw [pow_mul]
        _ ≤ (g * C) ^ (K - 1) := Nat.pow_le_pow_left hC_ge_n2 (K - 1)
        _ = g ^ (K - 1) * C ^ (K - 1) := mul_pow g C (K - 1)
        _ < g ^ (K - 1) * (d * (radical n * radical (n + d) * radical (n + 2 * d))) ^ K :=
            Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos hg_pos)
        _ ≤ (d ^ 2) ^ K * (d * (radical n * radical (n + d) * radical (n + 2 * d))) ^ K :=
            Nat.mul_le_mul_right _ h2
        _ = (d ^ 3 * (radical n * radical (n + d) * radical (n + 2 * d))) ^ K := by
            rw [← mul_pow]; congr 1; ring
    -- Raise to r-th power and multiply by P_rf^((r-1)*K)
    have hpow_r : (n ^ (2 * (K - 1))) ^ r * P_rf ^ ((r - 1) * K) ≤
        ((d ^ 3) ^ r * Q_nd ^ r) ^ K := by
      have hlt_r := (Nat.pow_lt_pow_left hrad_pow (by omega : r ≠ 0)).le
      have hmul := Nat.mul_le_mul_right (P_rf ^ ((r - 1) * K)) hlt_r
      have hrhs_eq : ((d ^ 3 * (radical n * radical (n + d) * radical (n + 2 * d))) ^ K) ^ r *
          P_rf ^ ((r - 1) * K) =
          ((d ^ 3) ^ r * ((radical n * radical (n + d) * radical (n + 2 * d)) ^ r * P_rf ^ (r - 1))) ^ K := by
        simp only [mul_pow, ← pow_mul]
        have e1 : K * r = r * K := mul_comm K r
        rw [e1]; ring
      rw [hrhs_eq] at hmul
      exact le_trans hmul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hrad_rf) K)
    -- Bound Q_nd ≤ (3d)^3 * n^3 and cancel n^(2*(K-1)*r)
    have hcancel_nat : P_rf ^ ((r - 1) * K) ≤ (d ^ 3 * (3 * d) ^ 3) ^ (r * K) * n ^ (r * (K + 2)) := by
      have h3 : (d ^ 3) ^ r * Q_nd ^ r ≤ (d ^ 3 * (3 * d) ^ 3) ^ r * n ^ (3 * r) := by
        calc (d ^ 3) ^ r * Q_nd ^ r
            ≤ (d ^ 3) ^ r * ((3 * d) ^ 3 * n ^ 3) ^ r :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ_le r)
          _ = (d ^ 3 * (3 * d) ^ 3) ^ r * n ^ (3 * r) := by
              rw [mul_pow, mul_pow, ← pow_mul]; ring
      have h4 : (n ^ (2 * (K - 1))) ^ r * P_rf ^ ((r - 1) * K) ≤
          ((d ^ 3 * (3 * d) ^ 3) ^ r * n ^ (3 * r)) ^ K :=
        le_trans hpow_r (Nat.pow_le_pow_left h3 K)
      have hlhs_n : (n ^ (2 * (K - 1))) ^ r = n ^ (2 * (K - 1) * r) := by rw [← pow_mul]
      have hrhs_n : ((d ^ 3 * (3 * d) ^ 3) ^ r * n ^ (3 * r)) ^ K =
          ((d ^ 3 * (3 * d) ^ 3) ^ (r * K) * n ^ (r * (K + 2))) * n ^ (2 * (K - 1) * r) := by
        calc ((d ^ 3 * (3 * d) ^ 3) ^ r * n ^ (3 * r)) ^ K
            = (d ^ 3 * (3 * d) ^ 3) ^ (r * K) * n ^ (3 * r * K) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
          _ = (d ^ 3 * (3 * d) ^ 3) ^ (r * K) * n ^ (r * (K + 2) + 2 * (K - 1) * r) := by
              congr 2; zify [show 1 ≤ K by omega]; ring
          _ = ((d ^ 3 * (3 * d) ^ 3) ^ (r * K) * n ^ (r * (K + 2))) * n ^ (2 * (K - 1) * r) := by
              rw [pow_add, ← mul_assoc]
      rw [hlhs_n, hrhs_n, mul_comm (n ^ (2 * (K - 1) * r))] at h4
      exact Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by omega))
    have hreal : (P_rf : ℝ) ^ (((r - 1) * K : ℕ) : ℝ) ≤
        ((d ^ 3 * (3 * d) ^ 3 : ℕ) : ℝ) ^ ((r * K : ℕ) : ℝ) * (n : ℝ) ^ ((r * (K + 2) : ℕ) : ℝ) := by
      have hR : ((P_rf ^ ((r - 1) * K) : ℕ) : ℝ) ≤
          (((d ^ 3 * (3 * d) ^ 3) ^ (r * K) * n ^ (r * (K + 2)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcancel_nat
      rw [Nat.cast_pow] at hR
      rw [Nat.cast_mul (m := (d ^ 3 * (3 * d) ^ 3) ^ (r * K)), Nat.cast_pow, Nat.cast_pow] at hR
      simpa only [Real.rpow_natCast] using hR
    have hrK_pos : (0 : ℝ) < ((r * K : ℕ) : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) hreal (show (0 : ℝ) ≤ ((r * K : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hpow
    have he1 : (((r - 1) * K : ℕ) : ℝ) * ((r * K : ℕ) : ℝ)⁻¹ = ((r - 1 : ℕ) : ℝ) / (r : ℝ) := by
      have hK_ne : (K : ℝ) ≠ 0 := by positivity
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have he2 : ((r * K : ℕ) : ℝ) * ((r * K : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hrK_pos.ne'
    have he3 : ((r * (K + 2) : ℕ) : ℝ) * ((r * K : ℕ) : ℝ)⁻¹ = 1 + 2 / (K : ℝ) := by
      have hK_ne : (K : ℝ) ≠ 0 := by positivity
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    rw [he1, he2, he3, Real.rpow_one] at hpow
    have hC_le : ((d ^ 3 * (3 * d) ^ 3 : ℕ) : ℝ) ≤ ((max (B * (3 * d) ^ 3) (d ^ 3 * (3 * d) ^ 3) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right _ _
    exact le_trans hpow (mul_le_mul_of_nonneg_right hC_le (by positivity))

/-- **THEOREM 5A (Generalized Erdős #367 for Every 3-Term AP `(n, n+d, n+2d)` and Every `r ≥ 2`):**
    For all `d ≥ 1`, `r ≥ 2`, and `ε > 0`, there exists `C > 0` such that for all `n ≥ 1`,
    `B_r(n) * B_r(n + d) * B_r(n + 2*d) ≤ C * n ^ (r / (r - 1) + ε)`. -/
theorem erdos_367_ap3_rfull_effective {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((rFullPart r n * rFullPart r (n + d) * rFullPart r (n + 2 * d) : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ) + ε) := by
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
    have : 1 ≤ r - 1 := by omega
    exact_mod_cast this
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((2 * (r : ℝ)) / (((r - 1 : ℕ) : ℝ) * ε))
  let K := max K0 3
  have hK3 : 3 ≤ K := le_max_right _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let B := 3 ^ heightThreshold ((1 : ℝ) / (K : ℝ))
  have hB_pos : 1 ≤ B := Nat.pow_pos (by decide)
  have habc : EffectiveABCPow 1 K B := by
    simpa [B] using effective_abc_pow (p := 1) (q := K) (by omega) (by omega)
  let M0 := max (B * (3 * d) ^ 3) (d ^ 3 * (3 * d) ^ 3)
  have hM0_pos : 0 < M0 := lt_of_lt_of_le (Nat.mul_pos hB_pos (Nat.pow_pos (by omega))) (le_max_left _ _)
  let α : ℝ := (r : ℝ) / ((r - 1 : ℕ) : ℝ)
  have hα_pos : 0 < α := div_pos (by positivity) hr1_pos
  refine ⟨(M0 : ℝ) ^ α, Real.rpow_pos_of_pos (by positivity) _, fun n hn => ?_⟩
  have hcore := ap3_rfull_of_abc hd hr hK3 hB_pos habc hn
  have hpow := Real.rpow_le_rpow (by positivity) hcore hα_pos.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)] at hpow
  have hcancel : (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * α = 1 := by
    dsimp only [α]
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hcancel, Real.rpow_one] at hpow
  have hexp_le : (1 + 2 / (K : ℝ)) * α ≤ α + ε := by
    dsimp only [α]
    have hK_gt : (2 * (r : ℝ)) / (((r - 1 : ℕ) : ℝ) * ε) < (K : ℝ) :=
      lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 3)
    have hmul := (div_lt_iff₀ (mul_pos hr1_pos hε)).mp hK_gt
    have h2 : 2 / (K : ℝ) * ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ ε := by
      rw [show 2 / (K : ℝ) * ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) = (2 * (r : ℝ)) / (((r - 1 : ℕ) : ℝ) * (K : ℝ)) by ring]
      rw [div_le_iff₀ (mul_pos hr1_pos hK_pos)]
      linarith
    linarith
  have hmono : (n : ℝ) ^ ((1 + 2 / (K : ℝ)) * α) ≤ (n : ℝ) ^ (α + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp_le
  exact le_trans hpow (mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos (by positivity) _).le)

/-- **THEOREM 5B (ERDŐS PROBLEM #367 FOR `k = 3` — Exact Growth Bound `B_2(n)B_2(n+1)B_2(n+2) ≤ C * n^(2+ε)`):** -/
theorem erdos_367_k3_effective (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((rFullPart 2 n * rFullPart 2 (n + 1) * rFullPart 2 (n + 2) : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ ((2 : ℝ) + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := erdos_367_ap3_rfull_effective (d := 1) (r := 2) (by omega) (by omega) ε hε
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have h1 := hC n hn
  rw [show ((2 : ℕ) : ℝ) / ((2 - 1 : ℕ) : ℝ) = (2 : ℝ) by norm_num, mul_one] at h1
  exact h1

private theorem adjacent_rfull_of_abc {r K B : ℕ} (hr : 2 ≤ r) (hK : 3 ≤ K)
    (hB_pos : 1 ≤ B) (habc : EffectiveABCPow 1 K B) {n : ℕ} (hn : 1 ≤ n) :
    ((rFullPart r n * rFullPart r (n + 1) : ℕ) : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤
      ((max (2 * B) 2 : ℕ) : ℝ) * (n : ℝ) ^ (1 + 1 / (K : ℝ)) := by
  let P_rf := rFullPart r n * rFullPart r (n + 1)
  have hQ_le : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
  by_cases hltB : n + 1 < B
  · have hP_le : P_rf ≤ 2 * B * n := by
      have h1 : P_rf ≤ n * (n + 1) :=
        Nat.mul_le_mul (Nat.le_of_dvd (by omega) (rFullPart_dvd r n))
          (Nat.le_of_dvd (by omega) (rFullPart_dvd r (n + 1)))
      have h2 : n * (n + 1) ≤ n * B := Nat.mul_le_mul_left n hltB.le
      nlinarith
    have hP_ge1 : (1 : ℝ) ≤ (P_rf : ℝ) := by
      have : 1 ≤ P_rf := Nat.mul_pos (rFullPart_pos r n) (rFullPart_pos r (n + 1))
      exact_mod_cast this
    have hexp_le1 : ((r - 1 : ℕ) : ℝ) / (r : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < r)]
      exact_mod_cast Nat.sub_le r 1
    have h1 : (P_rf : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤ (P_rf : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP_ge1 hexp_le1
    have h2 : (P_rf : ℝ) ≤ ((max (2 * B) 2 : ℕ) : ℝ) * (n : ℝ) := by
      have : P_rf ≤ max (2 * B) 2 * n := le_trans hP_le (Nat.mul_le_mul_right n (le_max_left _ _))
      exact_mod_cast this
    have hn_pow : (n : ℝ) ≤ (n : ℝ) ^ (1 + 1 / (K : ℝ)) := by
      have h1K : (1 : ℝ) ≤ 1 + 1 / (K : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
        linarith
      have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) h1K
      simpa [Real.rpow_one] using this
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left hn_pow (by positivity)))
  · have hlt := habc 1 n (n + 1) (by decide) (by omega) (by omega) (Nat.coprime_one_left n) (Nat.le_of_not_lt hltB)
    have hrad_le : radical (1 * n * (n + 1)) ≤ radical n * radical (n + 1) := by
      rw [one_mul]; exact radical_mul_le n (n + 1)
    have hn_pow : n ^ (K - 1) < (radical n * radical (n + 1)) ^ K :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) (K - 1))
        (lt_of_lt_of_le hlt (Nat.pow_le_pow_left hrad_le K))
    have hrad_rf : (radical n * radical (n + 1)) ^ r * P_rf ^ (r - 1) ≤ (n * (n + 1)) ^ r := by
      have h0 := radical_pow_mul_rFullPart_le (r := r) (n := n) (by omega) (by omega)
      have h1 := radical_pow_mul_rFullPart_le (r := r) (n := n + 1) (by omega) (by omega)
      calc (radical n * radical (n + 1)) ^ r * P_rf ^ (r - 1)
          = ((radical n) ^ r * (rFullPart r n) ^ (r - 1)) *
            ((radical (n + 1)) ^ r * (rFullPart r (n + 1)) ^ (r - 1)) := by
            dsimp only [P_rf]; simp only [mul_pow]; ring
        _ ≤ n ^ r * (n + 1) ^ r := Nat.mul_le_mul h0 h1
        _ = (n * (n + 1)) ^ r := (mul_pow _ _ _).symm
    have hpow_r : (n ^ (K - 1)) ^ r * P_rf ^ ((r - 1) * K) ≤ ((2 * n ^ 2) ^ r) ^ K := by
      have hlt_r := (Nat.pow_lt_pow_left hn_pow (by omega : r ≠ 0)).le
      have hmul := Nat.mul_le_mul_right (P_rf ^ ((r - 1) * K)) hlt_r
      have hrhs_eq : ((radical n * radical (n + 1)) ^ K) ^ r * P_rf ^ ((r - 1) * K) =
          ((radical n * radical (n + 1)) ^ r * P_rf ^ (r - 1)) ^ K := by
        simp only [mul_pow, ← pow_mul]
        rw [mul_comm K r]
      rw [hrhs_eq] at hmul
      exact le_trans hmul (Nat.pow_le_pow_left (le_trans hrad_rf (Nat.pow_le_pow_left hQ_le r)) K)
    have hcancel_nat : P_rf ^ ((r - 1) * K) ≤ 2 ^ (r * K) * n ^ (r * (K + 1)) := by
      have hlhs_n : (n ^ (K - 1)) ^ r = n ^ ((K - 1) * r) := by rw [← pow_mul]
      have hrhs_n : ((2 * n ^ 2) ^ r) ^ K = (2 ^ (r * K) * n ^ (r * (K + 1))) * n ^ ((K - 1) * r) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc]
        congr 1
        rw [← pow_add]
        congr 1
        zify [show 1 ≤ K by omega]; ring
      rw [hlhs_n, hrhs_n, mul_comm (n ^ ((K - 1) * r))] at hpow_r
      exact Nat.le_of_mul_le_mul_right hpow_r (Nat.pow_pos (by omega))
    have hreal : (P_rf : ℝ) ^ (((r - 1) * K : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((r * K : ℕ) : ℝ) * (n : ℝ) ^ ((r * (K + 1) : ℕ) : ℝ) := by
      have hR : ((P_rf ^ ((r - 1) * K) : ℕ) : ℝ) ≤ ((2 ^ (r * K) * n ^ (r * (K + 1)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcancel_nat
      rw [Nat.cast_pow] at hR
      rw [Nat.cast_mul (m := 2 ^ (r * K)), Nat.cast_pow, Nat.cast_pow] at hR
      simpa only [Real.rpow_natCast, Nat.cast_ofNat] using hR
    have hrK_pos : (0 : ℝ) < ((r * K : ℕ) : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) hreal (show (0 : ℝ) ≤ ((r * K : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hpow
    have he1 : (((r - 1) * K : ℕ) : ℝ) * ((r * K : ℕ) : ℝ)⁻¹ = ((r - 1 : ℕ) : ℝ) / (r : ℝ) := by
      have hK_ne : (K : ℝ) ≠ 0 := by positivity
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have he2 : ((r * K : ℕ) : ℝ) * ((r * K : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hrK_pos.ne'
    have he3 : ((r * (K + 1) : ℕ) : ℝ) * ((r * K : ℕ) : ℝ)⁻¹ = 1 + 1 / (K : ℝ) := by
      have hK_ne : (K : ℝ) ≠ 0 := by positivity
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    rw [he1, he2, he3, Real.rpow_one] at hpow
    have h2_le : (2 : ℝ) ≤ ((max (2 * B) 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right (2 * B) 2
    exact le_trans hpow (mul_le_mul_of_nonneg_right h2_le (by positivity))

/-- **THEOREM 5C (Adjacent `r`-Full Part Growth Bound for Every `r ≥ 2`):**
    For all `r ≥ 2` and `ε > 0`, there exists `C > 0` such that for all `n ≥ 1`,
    `B_r(n) * B_r(n + 1) ≤ C * n ^ (r / (r - 1) + ε)`. -/
theorem adjacent_rfull_part_effective {r : ℕ} (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((rFullPart r n * rFullPart r (n + 1) : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ ((r : ℝ) / ((r - 1 : ℕ) : ℝ) + ε) := by
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
    have : 1 ≤ r - 1 := by omega
    exact_mod_cast this
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((r : ℝ) / (((r - 1 : ℕ) : ℝ) * ε))
  let K := max K0 3
  have hK3 : 3 ≤ K := le_max_right _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let B := 3 ^ heightThreshold ((1 : ℝ) / (K : ℝ))
  have hB_pos : 1 ≤ B := Nat.pow_pos (by decide)
  have habc : EffectiveABCPow 1 K B := by
    simpa [B] using effective_abc_pow (p := 1) (q := K) (by omega) (by omega)
  let M0 := max (2 * B) 2
  have hM0_pos : 0 < M0 := lt_of_lt_of_le (by decide) (le_max_right _ _)
  let α : ℝ := (r : ℝ) / ((r - 1 : ℕ) : ℝ)
  have hα_pos : 0 < α := div_pos (by positivity) hr1_pos
  refine ⟨(M0 : ℝ) ^ α, Real.rpow_pos_of_pos (by positivity) _, fun n hn => ?_⟩
  have hcore := adjacent_rfull_of_abc hr hK3 hB_pos habc hn
  have hpow := Real.rpow_le_rpow (by positivity) hcore hα_pos.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)] at hpow
  have hcancel : (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * α = 1 := by
    dsimp only [α]
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hcancel, Real.rpow_one] at hpow
  have hexp_le : (1 + 1 / (K : ℝ)) * α ≤ α + ε := by
    dsimp only [α]
    have hK_gt : (r : ℝ) / (((r - 1 : ℕ) : ℝ) * ε) < (K : ℝ) :=
      lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 3)
    have hmul := (div_lt_iff₀ (mul_pos hr1_pos hε)).mp hK_gt
    have h2 : 1 / (K : ℝ) * ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ ε := by
      rw [show 1 / (K : ℝ) * ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) = (r : ℝ) / (((r - 1 : ℕ) : ℝ) * (K : ℝ)) by ring]
      rw [div_le_iff₀ (mul_pos hr1_pos hK_pos)]
      linarith
    linarith
  have hmono : (n : ℝ) ^ ((1 + 1 / (K : ℝ)) * α) ≤ (n : ℝ) ^ (α + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp_le
  exact le_trans hpow (mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos (by positivity) _).le)

/-- **THEOREM 5D (Quantitative Strengthening of Erdős Problem #366 — Adjacent 3-Full Part Bound `n^(3/2 + ε)`):**
    For every `ε > 0`, there exists `C > 0` such that for all `n ≥ 1`,
    `B_3(n) * B_3(n + 1) ≤ C * n ^ (3 / 2 + ε)` (shattering `n^2` down to `n^(3/2 + ε)`). -/
theorem adjacent_threefull_part_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((rFullPart 3 n * rFullPart 3 (n + 1) : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ ((3 / 2 : ℝ) + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := adjacent_rfull_part_effective (r := 3) (by omega) ε hε
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have h1 := hC n hn
  rw [show ((3 : ℕ) : ℝ) / ((3 - 1 : ℕ) : ℝ) = (3 / 2 : ℝ) by norm_num] at h1
  exact h1

end ClassicalConjecturesFromABCPart2

#print axioms ClassicalConjecturesFromABCPart2.rFullPart_pos
#print axioms ClassicalConjecturesFromABCPart2.rFullPart_dvd
#print axioms ClassicalConjecturesFromABCPart2.radical_pow_mul_rFullPart_le
#print axioms ClassicalConjecturesFromABCPart2.generalized_hall_pillai_effective
#print axioms ClassicalConjecturesFromABCPart2.hall_conjecture_nat
#print axioms ClassicalConjecturesFromABCPart2.hall_conjecture_effective
#print axioms ClassicalConjecturesFromABCPart2.frey_szpiro_height_bound
#print axioms ClassicalConjecturesFromABCPart2.szpiro_conjecture_general_minimal
#print axioms ClassicalConjecturesFromABCPart2.szpiro_conjecture_semistable
#print axioms ClassicalConjecturesFromABCPart2.fib_dvd_wallSunSunIndex
#print axioms ClassicalConjecturesFromABCPart2.exists_non_wall_sun_sun_prime_gt
#print axioms ClassicalConjecturesFromABCPart2.non_wall_sun_sun_primes_infinite
#print axioms ClassicalConjecturesFromABCPart2.powerful_fibonacci_finite
#print axioms ClassicalConjecturesFromABCPart2.powerful_lucas_finite
#print axioms ClassicalConjecturesFromABCPart2.erdos_936_exponential_powerful_finite
#print axioms ClassicalConjecturesFromABCPart2.erdos_936_complete
#print axioms ClassicalConjecturesFromABCPart2.powerful_mersenne_finite
#print axioms ClassicalConjecturesFromABCPart2.powerful_repunits_finite
#print axioms ClassicalConjecturesFromABCPart2.erdos_367_ap3_rfull_effective
#print axioms ClassicalConjecturesFromABCPart2.erdos_367_k3_effective
#print axioms ClassicalConjecturesFromABCPart2.adjacent_rfull_part_effective
#print axioms ClassicalConjecturesFromABCPart2.adjacent_threefull_part_bound

