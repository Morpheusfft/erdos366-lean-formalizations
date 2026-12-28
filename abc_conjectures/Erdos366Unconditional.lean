import OAI.NumberTheory.ABC.Effective.Main
import Erdos366Unconditional.BareCore

/-!
# Unconditional Effective Finiteness & Structural Bounds for Erdős Problem 366
# (Weaker & Full) and Three Consecutive Powerful Numbers

Directly links OpenAI's Lean-verified `OAI.NumberTheory.ABC.Effective.log_radical_bound`
(`github.com/openai/math`, commit `25d68c071b4859f800ddbe07a3d51f37830104d2`) with our
Round 21 Bare Lean 4 library `EffectiveABCErdos366Finiteness` (`Erdos366Unconditional.BareCore`),
producing **100% UNCONDITIONAL** (zero hypotheses, zero custom axioms, zero `sorry`) machine-checked
finiteness, bounded decidability, critical-exponent `A * B < B_w^2`, and all-height Pell/index bounds!

Strict Honesty Boundary:
- Target open conjecture `Erdos366.erdos_366.variants.weaker` (`∃ n > 0, (3).Full n ∧ (3).Full (n + 1)`)
  is NOT solved (and its file remains untouched with `sorry` intact): what is proved unconditionally here
  is that the set of solutions is FINITE, explicitly bounded below `3 ^ oaiHeightThresholdNat 1 3`,
  and therefore decidable by a finite search.
-/

namespace Erdos366Unconditional

open EffectiveABCErdos366Finiteness
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Effective

/-! ## Section 1: Exact Bridge Between Bare Lean 4 Primitives and Mathlib / `OAI.NumberTheory.ABC.Effective` -/

/-- Exact equivalence between our Bare Lean `IsPrime` and Mathlib's `Nat.Prime`. -/
theorem isPrime_iff_natPrime {p : ℕ} :
    EffectiveABCErdos366Finiteness.IsPrime p ↔ p.Prime := by
  rw [Nat.prime_def]
  rfl

/-- Exact equality between `OAI.NumberTheory.ABC.radical n` and our computable Bare Lean `rad n` for `0 < n`. -/
theorem oai_radical_eq_bare_rad {n : ℕ} (hn : 0 < n) :
    OAI.NumberTheory.ABC.radical n = EffectiveABCErdos366Finiteness.rad n := by
  have hrad := EffectiveABCErdos366Finiteness.rad_basic_props hn
  have hR1_pos : 0 < OAI.NumberTheory.ABC.radical n :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hR2_pos : 0 < EffectiveABCErdos366Finiteness.rad n := hrad.1
  apply Nat.eq_of_factorization_eq hR1_pos.ne' hR2_pos.ne'
  intro p
  by_cases hp : p.Prime
  · have hR1_fac : (OAI.NumberTheory.ABC.radical n).factorization p = if p ∣ n then 1 else 0 := by
      change (∏ q ∈ n.primeFactors, q).factorization p = if p ∣ n then 1 else 0
      rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
      simp only [Finsupp.finsetSum_apply]
      have hterm : ∀ q ∈ n.primeFactors, q.factorization p = if q = p then 1 else 0 := fun q hq => by
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        rw [hqp.factorization, Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hpn : p ∣ n
      · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
        simp only [hmem, hpn, ↓reduceIte]
      · have hmem : p ∉ n.primeFactors := fun h => hpn (Nat.dvd_of_mem_primeFactors h)
        simp only [hmem, hpn, ↓reduceIte]
    have hR2_fac : (EffectiveABCErdos366Finiteness.rad n).factorization p = if p ∣ n then 1 else 0 := by
      have hp_bare : EffectiveABCErdos366Finiteness.IsPrime p := isPrime_iff_natPrime.mpr hp
      by_cases hpn : p ∣ n
      · simp only [hpn, ↓reduceIte]
        have hd1 : p ∣ EffectiveABCErdos366Finiteness.rad n := (hrad.2.2.2.1 p hp_bare).mpr hpn
        have hge1 : 1 ≤ (EffectiveABCErdos366Finiteness.rad n).factorization p :=
          (hp.dvd_iff_one_le_factorization hR2_pos.ne').mp hd1
        have hnd2 : ¬ (p ^ 2 ∣ EffectiveABCErdos366Finiteness.rad n) := hrad.2.1.2 p hp_bare
        have hlt2 : (EffectiveABCErdos366Finiteness.rad n).factorization p < 2 := by
          by_contra hnotlt
          exact hnd2 ((hp.pow_dvd_iff_le_factorization hR2_pos.ne').mpr (Nat.le_of_not_lt hnotlt))
        omega
      · simp only [hpn, ↓reduceIte]
        have hnd : ¬ (p ∣ EffectiveABCErdos366Finiteness.rad n) := fun h => hpn ((hrad.2.2.2.1 p hp_bare).mp h)
        exact Nat.factorization_eq_zero_of_not_dvd hnd
    rw [hR1_fac, hR2_fac]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Exact symbolic equality between `OAI.NumberTheory.ABC.Effective.heightThreshold (p / q)`
    and our Bare Lean `oaiHeightThresholdNat p q` for all `0 < p`, `0 < q`. -/
theorem oai_heightThreshold_eq_bare {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    OAI.NumberTheory.ABC.Effective.heightThreshold ((p : ℝ) / q) =
    EffectiveABCErdos366Finiteness.oaiHeightThresholdNat p q := by
  have hceil : ⌈(64000 : ℝ) / ((p : ℝ) / q)⌉₊ = (64000 * q + p - 1) / p := by
    have hdiv : (64000 : ℝ) / ((p : ℝ) / q) = ((64000 * q : ℕ) : ℝ) / p := by
      push_cast
      field_simp
    rw [hdiv]
    refine eq_of_forall_ge_iff fun k => ?_
    rw [Nat.ceil_le, div_le_iff₀' (by positivity : (0 : ℝ) < p), ← Nat.cast_mul, Nat.cast_le,
      ← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hp]
  simp only [OAI.NumberTheory.ABC.Effective.heightThreshold,
    OAI.NumberTheory.ABC.Effective.digitCount,
    OAI.NumberTheory.ABC.Effective.wittLength, hceil,
    EffectiveABCErdos366Finiteness.oaiHeightThresholdNat,
    EffectiveABCErdos366Finiteness.oaiDigitCountNat,
    EffectiveABCErdos366Finiteness.oaiWittLengthNat]

/-- **CORE BRIDGE THEOREM (Unconditional Pure-`Nat` Effective ABC from `OAI.NumberTheory.ABC.Effective.log_radical_bound`):**
    For EVERY rational `η = p / q ∈ (0, 1/2)` (`0 < p`, `2 * p < q`), our Bare Lean predicate
    `LogRadicalBoundInt p q (3 ^ oaiHeightThresholdNat p q)` holds **UNCONDITIONALLY**! -/
theorem oai_log_radical_bound_int {p q : ℕ} (hp : 0 < p) (hpq : 2 * p < q) :
    EffectiveABCErdos366Finiteness.LogRadicalBoundInt p q
      (3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat p q) := by
  intro a b c ha hb hadd hcop hge
  have hq : 0 < q := by omega
  have hc : 0 < c := by omega
  have habc_pos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) hc
  let η : ℝ := (p : ℝ) / q
  have hη0 : 0 < η := div_pos (by positivity) (by positivity)
  have hηhalf : η < 1 / 2 := by
    dsimp only [η]
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < q) (by norm_num : (0 : ℝ) < 2)]
    have : ((2 * p : ℕ) : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
    push_cast at this
    linarith
  have hheight : (OAI.NumberTheory.ABC.Effective.heightThreshold η : ℝ) ≤ Real.log c := by
    rw [show η = (p : ℝ) / q from rfl, oai_heightThreshold_eq_bare hp hq]
    have h3 : (1 : ℝ) ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
    have hpos3 : (0 : ℝ) < ((3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat p q : ℕ) : ℝ) := by
      positivity
    have hlog_le : Real.log ((3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat p q : ℕ) : ℝ) ≤ Real.log c :=
      Real.log_le_log hpos3 (Nat.cast_le.mpr hge)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h3).trans hlog_le
  have hlog := OAI.NumberTheory.ABC.Effective.log_radical_bound η hη0 hηhalf a b c ha hb hadd hcop hheight
  have hq_pos_r : (0 : ℝ) < q := by positivity
  have hq_lt : (q : ℝ) * ((1 - η) * Real.log c) < (q : ℝ) * Real.log (OAI.NumberTheory.ABC.radical (a * b * c)) :=
    mul_lt_mul_of_pos_left hlog hq_pos_r
  have hcoeff : (q : ℝ) * (1 - η) = ((q - p : ℕ) : ℝ) := by
    dsimp only [η]
    rw [Nat.cast_sub (by omega : p ≤ q)]
    field_simp
  have hpow_log : Real.log ((c ^ (q - p) : ℕ) : ℝ) <
      Real.log (((OAI.NumberTheory.ABC.radical (a * b * c)) ^ q : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    calc ((q - p : ℕ) : ℝ) * Real.log c
        = (q : ℝ) * ((1 - η) * Real.log c) := by rw [← mul_assoc, hcoeff]
      _ < (q : ℝ) * Real.log (OAI.NumberTheory.ABC.radical (a * b * c)) := hq_lt
  have hrad_pos : 0 < OAI.NumberTheory.ABC.radical (a * b * c) := by
    rw [oai_radical_eq_bare_rad habc_pos]
    exact (EffectiveABCErdos366Finiteness.rad_basic_props habc_pos).1
  have hreal_lt : ((c ^ (q - p) : ℕ) : ℝ) < (((OAI.NumberTheory.ABC.radical (a * b * c)) ^ q : ℕ) : ℝ) :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp hpow_log
  have hnat_lt : c ^ (q - p) < (OAI.NumberTheory.ABC.radical (a * b * c)) ^ q :=
    Nat.cast_lt.mp hreal_lt
  rwa [oai_radical_eq_bare_rad habc_pos] at hnat_lt

/-! ## Section 2: Polymorphic-`B` Packaging Helpers (Zero Kernel `Nat.pow` Evaluation!) -/

private theorem weaker_of_log_bound {B : ℕ} (hlog : LogRadicalBoundInt 1 3 B) :
    (∀ n : ℕ, 0 < n → ThreeFull n → ThreeFull (n + 1) → n + 1 < B) ∧
    ({n : ℕ | 0 < n ∧ ThreeFull n ∧ ThreeFull (n + 1)}).Finite ∧
    ({n : ℕ | 0 < n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ^ 3 ∣ n) ∧
                      (∀ p : ℕ, p.Prime → p ∣ (n + 1) → p ^ 3 ∣ (n + 1))}).Finite ∧
    ((∃ n : ℕ, 0 < n ∧ ThreeFull n ∧ ThreeFull (n + 1)) ↔
     (∃ n : ℕ, 0 < n ∧ n < B ∧ ThreeFull n ∧ ThreeFull (n + 1))) := by
  have hfin := erdos366_weaker_finiteness_and_decidability_of_log_abc hlog
  have hbd := hfin.1
  have hset1 : ({n : ℕ | 0 < n ∧ ThreeFull n ∧ ThreeFull (n + 1)}).Finite :=
    (Set.finite_lt_nat B).subset fun n hn => Nat.lt_of_succ_lt (hbd n hn.1 hn.2.1 hn.2.2)
  have hset2 : ({n : ℕ | 0 < n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ^ 3 ∣ n) ∧
                                 (∀ p : ℕ, p.Prime → p ∣ (n + 1) → p ^ 3 ∣ (n + 1))}).Finite :=
    hset1.subset fun n hn =>
      ⟨hn.1,
       ⟨hn.1, fun p hp hpn => hn.2.1 p (isPrime_iff_natPrime.mp hp) hpn⟩,
       ⟨Nat.succ_pos n, fun p hp hpn => hn.2.2 p (isPrime_iff_natPrime.mp hp) hpn⟩⟩
  exact ⟨hbd, hset1, hset2, hfin.2⟩

private theorem full_of_log_bound {B : ℕ} (hlog : LogRadicalBoundInt 1 6 B) :
    (∀ n : ℕ, 0 < n → ((TwoFull n ∧ ThreeFull (n + 1)) ∨ (ThreeFull n ∧ TwoFull (n + 1))) → n + 1 < B) ∧
    ({n : ℕ | 0 < n ∧ TwoFull n ∧ ThreeFull (n + 1)}).Finite ∧
    ({n : ℕ | 0 < n ∧ ThreeFull n ∧ TwoFull (n + 1)}).Finite ∧
    ((∃ n : ℕ, 0 < n ∧ TwoFull n ∧ ThreeFull (n + 1)) ↔
     (∃ n : ℕ, 0 < n ∧ n < B ∧ TwoFull n ∧ ThreeFull (n + 1))) := by
  have hfin := erdos366_full_finiteness_and_decidability_of_log_abc hlog
  have hbd := hfin.1
  have hset1 : ({n : ℕ | 0 < n ∧ TwoFull n ∧ ThreeFull (n + 1)}).Finite :=
    (Set.finite_lt_nat B).subset fun n hn => Nat.lt_of_succ_lt (hbd n hn.1 (Or.inl hn.2))
  have hset2 : ({n : ℕ | 0 < n ∧ ThreeFull n ∧ TwoFull (n + 1)}).Finite :=
    (Set.finite_lt_nat B).subset fun n hn => Nat.lt_of_succ_lt (hbd n hn.1 (Or.inr hn.2))
  exact ⟨hbd, hset1, hset2, hfin.2⟩

private theorem triple_of_log_bound {B : ℕ} (hlog : LogRadicalBoundInt 1 4 B) :
    (∀ m : ℕ, TwoFull m → TwoFull (m + 1) → TwoFull (m + 2) → (m + 1) ^ 2 < B) ∧
    ({m : ℕ | TwoFull m ∧ TwoFull (m + 1) ∧ TwoFull (m + 2)}).Finite := by
  have hbd := (three_consecutive_powerful_finiteness_of_log_abc hlog).2
  have hset : ({m : ℕ | TwoFull m ∧ TwoFull (m + 1) ∧ TwoFull (m + 2)}).Finite :=
    (Set.finite_lt_nat B).subset fun m hm =>
      Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_self_pow (by decide : 2 ≠ 0) (m + 1)))
        (hbd m hm.1 hm.2.1 hm.2.2)
  exact ⟨hbd, hset⟩

private theorem general_rs_of_full_bound {B r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hsum : r + s < r * s)
    (hfull : ∀ n : ℕ, 0 < n → ((TwoFull n ∧ ThreeFull (n + 1)) ∨ (ThreeFull n ∧ TwoFull (n + 1))) → n + 1 < B) :
    (∀ n : ℕ, 0 < n → KFull r n → KFull s (n + 1) → n + 1 < B) ∧
    ({n : ℕ | 0 < n ∧ KFull r n ∧ KFull s (n + 1)}).Finite := by
  have hmono : ∀ a b n : ℕ, a ≤ b → KFull b n → KFull a n := fun a b n hab hkb =>
    ⟨hkb.1, fun p hp hpn => dvd_trans (Nat.pow_dvd_pow p hab) (hkb.2 p hp hpn)⟩
  have hbd : ∀ n : ℕ, 0 < n → KFull r n → KFull s (n + 1) → n + 1 < B := fun n hn hkr hks => by
    by_cases hr3 : 3 ≤ r
    · exact hfull n hn (Or.inr ⟨hmono 3 r n hr3 hkr, hmono 2 s (n + 1) hs hks⟩)
    · have hs3 : 3 ≤ s := by
        have hr2 : r = 2 := by omega
        subst hr2
        omega
      exact hfull n hn (Or.inl ⟨hmono 2 r n hr hkr, hmono 3 s (n + 1) hs3 hks⟩)
  exact ⟨hbd, (Set.finite_lt_nat B).subset fun n hn => Nat.lt_of_succ_lt (hbd n hn.1 hn.2.1 hn.2.2)⟩

private theorem pell_of_log_bound_pow3 {e : ℕ} (hlog : LogRadicalBoundInt 1 3 (3 ^ e)) :
    (∀ W : CanonicalThreeFullWitness, W.A * W.B < (3 ^ e) ^ 2) ∧
    (∀ (W : CanonicalThreeFullWitness) {da db a' b' : ℕ},
      0 < da → 0 < db → 0 < a' → 0 < b' →
      a' * da ^ 2 = W.g * W.u → b' * db ^ 2 = W.h * W.v →
      (a' * b') * (da * db) ^ 2 < 3 ^ e ∧
      ∀ (ε : QuadInt), qnorm ((a' : ℤ) * (b' : ℤ)) ε = 1 →
        ∀ {t : ℕ}, 2 ≤ t →
          qpow ((a' : ℤ) * (b' : ℤ)) ε (2 * t + 1) =
            ⟨(a' : ℤ) * ((da * W.i * W.u : ℕ) : ℤ) ^ 2 + (b' : ℤ) * ((db * W.j * W.v : ℕ) : ℤ) ^ 2,
             2 * ((da * W.i * W.u : ℕ) : ℤ) * ((db * W.j * W.v : ℕ) : ℤ)⟩ →
          16 ^ t < 3 ^ e ∧
          (EffectiveABCErdos366Finiteness.Squarefree (a' * b') → 4096 ^ t * (a' * b') ^ 3 < (3 ^ e) ^ 2)) := by
  have hB : 1 ≤ 3 ^ e := Nat.pow_pos (by omega)
  have hexp : ExplicitABCBoundInt 1 2 (3 ^ e) :=
    explicit_abc_of_log_radical_bound (p := 1) (q := 3) (by omega) (by omega) hB hlog
  refine ⟨fun W => ((critical_half_abc_bounds_AB_and_kills_K1 W).2 (3 ^ e) hexp).1, ?_⟩
  intro W da db a' b' hda hdb ha' hb' ha'_eq hb'_eq
  have hinv := effective_abc_bounds_all_pell_invariants W hda hdb ha' hb' ha'_eq hb'_eq hlog
  refine ⟨hinv.2.2.2.2.2.2.1, fun ε hnorm t ht2 hpow => ?_⟩
  have hceil := effective_abc_universal_pell_index_ceiling W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm ht2 hlog hpow
  exact ⟨hceil.2.1, hceil.2.2⟩

/-! ## Section 3: UNCONDITIONAL Master Theorems (Zero `EffectiveABC` Hypotheses, Zero Custom Axioms!) -/

/-- **UNCONDITIONAL THEOREM 1 (Erdős Problem 366 — Weaker: Explicit Upper Bound, Finiteness, & Bounded Decidability):**
    Unconditionally (linking `OAI.NumberTheory.ABC.Effective.log_radical_bound` with Round 21):
    1. Every consecutive positive 3-full pair satisfies **`n + 1 < 3 ^ oaiHeightThresholdNat 1 3`**;
    2. The set `{n : ℕ | 0 < n ∧ ThreeFull n ∧ ThreeFull (n + 1)}` is **FINITE** (`Set.Finite`);
    3. The set in standard Mathlib `Nat.Prime` form `{n : ℕ | 0 < n ∧ (∀ p, p.Prime → p ∣ n → p^3 ∣ n) ∧ (∀ p, p.Prime → p ∣ (n+1) → p^3 ∣ (n+1))}` is **FINITE**;
    4. Existence of consecutive positive 3-full pairs reduces identically to bounded search below `3 ^ oaiHeightThresholdNat 1 3`! -/
theorem erdos366_weaker_unconditional_finiteness :
    (∀ n : ℕ, 0 < n → ThreeFull n → ThreeFull (n + 1) →
      n + 1 < 3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat 1 3) ∧
    ({n : ℕ | 0 < n ∧ ThreeFull n ∧ ThreeFull (n + 1)}).Finite ∧
    ({n : ℕ | 0 < n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ^ 3 ∣ n) ∧
                      (∀ p : ℕ, p.Prime → p ∣ (n + 1) → p ^ 3 ∣ (n + 1))}).Finite ∧
    ((∃ n : ℕ, 0 < n ∧ ThreeFull n ∧ ThreeFull (n + 1)) ↔
     (∃ n : ℕ, 0 < n ∧ n < 3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat 1 3 ∧
       ThreeFull n ∧ ThreeFull (n + 1))) :=
  weaker_of_log_bound (oai_log_radical_bound_int (p := 1) (q := 3) (by omega) (by omega))

/-- **UNCONDITIONAL THEOREM 2 (FULL Erdős Problem 366: Explicit Upper Bound, Finiteness, & Bounded Decidability):**
    Unconditionally:
    1. Every Erdős 366 pair (`TwoFull n ∧ ThreeFull (n + 1)`) AND every reversed pair (`ThreeFull n ∧ TwoFull (n + 1)`)
       satisfies **`n + 1 < 3 ^ oaiHeightThresholdNat 1 6`**;
    2. Both `{n : ℕ | 0 < n ∧ TwoFull n ∧ ThreeFull (n + 1)}` and `{n : ℕ | 0 < n ∧ ThreeFull n ∧ TwoFull (n + 1)}`
       are **FINITE** (`Set.Finite`);
    3. Existence of Erdős 366 pairs reduces identically to bounded search below `3 ^ oaiHeightThresholdNat 1 6`! -/
theorem erdos366_full_unconditional_finiteness :
    (∀ n : ℕ, 0 < n → ((TwoFull n ∧ ThreeFull (n + 1)) ∨ (ThreeFull n ∧ TwoFull (n + 1))) →
      n + 1 < 3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat 1 6) ∧
    ({n : ℕ | 0 < n ∧ TwoFull n ∧ ThreeFull (n + 1)}).Finite ∧
    ({n : ℕ | 0 < n ∧ ThreeFull n ∧ TwoFull (n + 1)}).Finite ∧
    ((∃ n : ℕ, 0 < n ∧ TwoFull n ∧ ThreeFull (n + 1)) ↔
     (∃ n : ℕ, 0 < n ∧ n < 3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat 1 6 ∧
       TwoFull n ∧ ThreeFull (n + 1))) :=
  full_of_log_bound (oai_log_radical_bound_int (p := 1) (q := 6) (by omega) (by omega))

/-- **UNCONDITIONAL THEOREM 3 (Erdős Three Consecutive Powerful Numbers: Explicit Bound & Finiteness):**
    Unconditionally:
    1. Every triple of consecutive powerful integers satisfies **`(m + 1) ^ 2 < 3 ^ oaiHeightThresholdNat 1 4`**;
    2. The set `{m : ℕ | TwoFull m ∧ TwoFull (m + 1) ∧ TwoFull (m + 2)}` is **FINITE** (`Set.Finite`)! -/
theorem three_consecutive_powerful_unconditional_finiteness :
    (∀ m : ℕ, TwoFull m → TwoFull (m + 1) → TwoFull (m + 2) →
      (m + 1) ^ 2 < 3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat 1 4) ∧
    ({m : ℕ | TwoFull m ∧ TwoFull (m + 1) ∧ TwoFull (m + 2)}).Finite :=
  triple_of_log_bound (oai_log_radical_bound_int (p := 1) (q := 4) (by omega) (by omega))

/-- **UNCONDITIONAL THEOREM 4 (Universal Finiteness for ALL Consecutive `(r, s)`-Full Pairs with `1/r + 1/s < 1`):**
    For EVERY `r, s ≥ 2` satisfying `r + s < r * s` (`1/r + 1/s < 1`), WITHOUT any upper restriction on `r, s`:
    1. Every consecutive pair `(n, n + 1)` with `KFull r n ∧ KFull s (n + 1)` satisfies **`n + 1 < 3 ^ oaiHeightThresholdNat 1 6`**;
    2. The set `{n : ℕ | 0 < n ∧ KFull r n ∧ KFull s (n + 1)}` is **FINITE** (`Set.Finite`)! -/
theorem general_rs_full_unconditional_finiteness {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hsum : r + s < r * s) :
    (∀ n : ℕ, 0 < n → KFull r n → KFull s (n + 1) →
      n + 1 < 3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat 1 6) ∧
    ({n : ℕ | 0 < n ∧ KFull r n ∧ KFull s (n + 1)}).Finite :=
  general_rs_of_full_bound hr hs hsum erdos366_full_unconditional_finiteness.1

/-- **UNCONDITIONAL THEOREM 5 (Unconditional Critical-Exponent `A * B < B_w^2` & All-Height Pell/Index Ceilings):**
    Unconditionally (zero `EffectiveABC` hypotheses, zero minimality!), for EVERY canonical consecutive
    3-full witness `W` and EVERY Pell decomposition `a' * da^2 = W.g * W.u`, `b' * db^2 = W.h * W.v`:
    1. **`W.A * W.B < (3 ^ oaiHeightThresholdNat 1 3) ^ 2`**;
    2. **`(a' * b') * (da * db) ^ 2 < 3 ^ oaiHeightThresholdNat 1 3`**;
    3. For EVERY odd `k = 2*t + 1 ≥ 5` (`2 ≤ t`, norm `+1`):
       **`16 ^ t < 3 ^ oaiHeightThresholdNat 1 3`** AND
       **(in maximal order `Squarefree (a' * b')`): `4096 ^ t * (a' * b') ^ 3 < (3 ^ oaiHeightThresholdNat 1 3) ^ 2`**! -/
theorem erdos366_weaker_unconditional_pell_and_index_bounds :
    (∀ W : CanonicalThreeFullWitness,
      W.A * W.B < (3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat 1 3) ^ 2) ∧
    (∀ (W : CanonicalThreeFullWitness) {da db a' b' : ℕ},
      0 < da → 0 < db → 0 < a' → 0 < b' →
      a' * da ^ 2 = W.g * W.u → b' * db ^ 2 = W.h * W.v →
      (a' * b') * (da * db) ^ 2 < 3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat 1 3 ∧
      ∀ (ε : QuadInt), qnorm ((a' : ℤ) * (b' : ℤ)) ε = 1 →
        ∀ {t : ℕ}, 2 ≤ t →
          qpow ((a' : ℤ) * (b' : ℤ)) ε (2 * t + 1) =
            ⟨(a' : ℤ) * ((da * W.i * W.u : ℕ) : ℤ) ^ 2 + (b' : ℤ) * ((db * W.j * W.v : ℕ) : ℤ) ^ 2,
             2 * ((da * W.i * W.u : ℕ) : ℤ) * ((db * W.j * W.v : ℕ) : ℤ)⟩ →
          16 ^ t < 3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat 1 3 ∧
          (EffectiveABCErdos366Finiteness.Squarefree (a' * b') →
            4096 ^ t * (a' * b') ^ 3 < (3 ^ EffectiveABCErdos366Finiteness.oaiHeightThresholdNat 1 3) ^ 2)) :=
  pell_of_log_bound_pow3
    (oai_log_radical_bound_int (p := 1) (q := 3) (by omega) (by omega))

end Erdos366Unconditional

#print axioms Erdos366Unconditional.isPrime_iff_natPrime
#print axioms Erdos366Unconditional.oai_radical_eq_bare_rad
#print axioms Erdos366Unconditional.oai_heightThreshold_eq_bare
#print axioms Erdos366Unconditional.oai_log_radical_bound_int
#print axioms Erdos366Unconditional.erdos366_weaker_unconditional_finiteness
#print axioms Erdos366Unconditional.erdos366_full_unconditional_finiteness
#print axioms Erdos366Unconditional.three_consecutive_powerful_unconditional_finiteness
#print axioms Erdos366Unconditional.general_rs_full_unconditional_finiteness
#print axioms Erdos366Unconditional.erdos366_weaker_unconditional_pell_and_index_bounds
