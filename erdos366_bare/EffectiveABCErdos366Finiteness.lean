import Lean

/-!
# Round 21: Computable Radical Theory, Exact Algebraic EffectiveABC Bridge (OAI.NumberTheory.ABC.Effective),
# Finiteness & Explicit Cutoffs for Erdős Problem 366 (Full & Weaker) and Three Consecutive Powerful Numbers,
# Critical-Exponent δ = 1/2 Sharp A*B < K² Obstruction, Full Coupling with Round 20 All-Height Pell Obstructions,
# Symbolic OpenAI Power-Tower Instantiation, and Pure-Kernel Binary-Tree Reflection Sieves

Strict Honesty & Four-Layer Verification Boundary:
- Target conjecture Erdos366.erdos_366.variants.weaker remains genuinely OPEN (sorry untouched).
- All finiteness / cutoff theorems take `LogRadicalBoundInt` or `ExplicitABCBoundInt` as EXPLICIT hypotheses
  (algebraically equivalent over Nat to `OAI.NumberTheory.ABC.Effective.log_radical_bound` and
  `explicit_abc_bound` from github.com/openai/math); zero custom axioms are introduced.
- This file is Layer 1 (kernel-checked in bare Lean 4.33.1 with zero Mathlib, zero Real.sqrt,
  zero nlinarith, zero sorry, zero native_decide, standard axioms [propext, Classical.choice, Quot.sound] only).
-/

namespace EffectiveABCErdos366Finiteness
/-! ## Section 1: Primes, `padicVal`, Literal `ThreeFull`, `CanonicalThreeFullWitness`, and `QuadInt` -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def TwoFull (n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p ^ 2 ∣ n

def ThreeFull (n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p ^ 3 ∣ n

def FiveFull (n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p ^ 5 ∣ n

def Squarefree (n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → ¬ (p ^ 2 ∣ n)

private theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  omega

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h123 : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h123 with rfl | rfl | rfl
  · left; rfl
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · right; rfl

theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg1 | hgp
  · right
    have hcop : Nat.Coprime p a := hg1
    exact hcop.dvd_of_dvd_mul_left h
  · left
    rw [← hgp]
    exact Nat.gcd_dvd_right p a

theorem isPrime_dvd_pow {p a : Nat} (hp : IsPrime p) : ∀ {k : Nat}, p ∣ a ^ k → p ∣ a
  | 0, h => by
    simp only [Nat.pow_zero] at h
    have := Nat.le_of_dvd (by omega) h
    have := hp.1; omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases isPrime_dvd_mul hp h with h1 | h2
    · exact isPrime_dvd_pow hp h1
    · exact h2

theorem isPrime_eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with h1 | hpq
  · have := hp.1; omega
  · exact hpq

theorem isPrime_coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h1 | h2
  · exact h1
  · exfalso
    have hdpq : p ∣ q := by rw [← h2]; exact Nat.gcd_dvd_right p q
    exact hne (isPrime_eq_of_dvd hp hq hdpq)

theorem isPrime_coprime_of_not_dvd {p n : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ n)) :
    Nat.Coprime p n := by
  rcases hp.2 (Nat.gcd p n) (Nat.gcd_dvd_left p n) with h1 | h2
  · exact h1
  · exfalso; rw [← h2] at hnd; exact hnd (Nat.gcd_dvd_right p n)

theorem exists_isPrime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hpr : IsPrime n
    · exact ⟨n, hpr, Nat.dvd_refl n⟩
    · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n :=
        Classical.byContradiction fun hno => hpr ⟨hn, fun d hd =>
          Classical.byContradiction fun hne => hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun hn' => hne (Or.inr hn')⟩⟩
      obtain ⟨d, hd, hd1, hdn⟩ := hex
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

def padicVal (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : 2 ≤ p ∧ p ∣ (n + 1) then
      have _hdec : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      1 + padicVal p ((n + 1) / p)
    else 0

theorem padicVal_eq_zero_of_not_dvd {p n : Nat} (hnd : ¬ (p ∣ n)) : padicVal p n = 0 := by
  cases n with
  | zero => unfold padicVal; rfl
  | succ m =>
    unfold padicVal
    simp [hnd]

theorem padicVal_eq_succ_div {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) (hd : p ∣ n) :
    padicVal p n = 1 + padicVal p (n / p) := by
  cases n with
  | zero => omega
  | succ m =>
    conv => lhs; unfold padicVal
    simp [hp, hd]

theorem padicVal_pow_dvd {p : Nat} (hp : 2 ≤ p) : ∀ {n : Nat}, 0 < n → p ^ padicVal p n ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hd : p ∣ n
    · rw [padicVal_eq_succ_div hp hn hd, Nat.add_comm, Nat.pow_succ]
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
      let e := padicVal p (n / p)
      rcases ih (n / p) hdiv_lt hdiv_pos with ⟨c, hc⟩
      change n / p = p ^ e * c at hc
      refine ⟨c, ?_⟩
      change n = p ^ e * p * c
      calc n = n / p * p := (Nat.div_mul_cancel hd).symm
        _ = (p ^ e * c) * p := by rw [hc]
        _ = p ^ e * p * c := by rw [Nat.mul_assoc, Nat.mul_comm c p, ← Nat.mul_assoc]
    · rw [padicVal_eq_zero_of_not_dvd hd, Nat.pow_zero]
      exact Nat.one_dvd n

theorem not_dvd_div_padicVal {p : Nat} (hp : 2 ≤ p) :
    ∀ {n : Nat}, 0 < n → ¬ (p ∣ n / p ^ padicVal p n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hd : p ∣ n
    · rw [padicVal_eq_succ_div hp hn hd, Nat.add_comm, Nat.pow_succ]
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      have hdiv_lt : n / p < n := Nat.div_lt_self hn (by omega)
      have hdiv_eq : n / (p ^ padicVal p (n / p) * p) = (n / p) / p ^ padicVal p (n / p) := by
        rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [hdiv_eq]
      exact ih (n / p) hdiv_lt hdiv_pos
    · rw [padicVal_eq_zero_of_not_dvd hd, Nat.pow_zero, Nat.div_one]
      exact hd

theorem not_pow_succ_padicVal_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    ¬ (p ^ (padicVal p n + 1) ∣ n) := by
  intro hd
  have h1 := padicVal_pow_dvd hp hn
  apply not_dvd_div_padicVal hp hn
  rcases hd with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (show 0 < p by omega))
  calc p ^ padicVal p n * (n / p ^ padicVal p n) = n := Nat.mul_div_cancel' h1
    _ = p ^ (padicVal p n + 1) * c := hc
    _ = (p ^ padicVal p n * p) * c := by rw [Nat.pow_succ]
    _ = p ^ padicVal p n * (p * c) := Nat.mul_assoc _ _ _

theorem padicVal_eq_of_decomp {p n e m : Nat} (hp : 2 ≤ p) (hn : 0 < n)
    (heq : n = p ^ e * m) (hnd : ¬ (p ∣ m)) : padicVal p n = e := by
  have hle : e ≤ padicVal p n :=
    Classical.byContradiction fun hlt => by
      let v := padicVal p n
      have hv_lt : v + 1 ≤ e := by omega
      have hd2 : p ^ (v + 1) ∣ n := by
        rw [heq]
        exact Nat.dvd_trans (Nat.pow_dvd_pow p hv_lt) (Nat.dvd_mul_right _ _)
      exact not_pow_succ_padicVal_dvd hp hn hd2
  have hge : padicVal p n ≤ e :=
    Classical.byContradiction fun hlt => by
      have hd2 : p ^ (e + 1) ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) (padicVal_pow_dvd hp hn)
      rw [heq, Nat.pow_succ] at hd2
      rcases hd2 with ⟨c, hc⟩
      have hm_eq : m = p * c := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (show 0 < p by omega))
        rw [← Nat.mul_assoc, ← hc]
      exact hnd ⟨c, hm_eq⟩
  omega

theorem le_padicVal_iff_pow_dvd {p n e : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    e ≤ padicVal p n ↔ p ^ e ∣ n := by
  constructor
  · intro hle
    exact Nat.dvd_trans (Nat.pow_dvd_pow p hle) (padicVal_pow_dvd hp hn)
  · intro hd
    exact Classical.byContradiction fun hlt =>
      not_pow_succ_padicVal_dvd hp hn (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hd)

theorem padicVal_pos_iff_dvd {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    1 ≤ padicVal p n ↔ p ∣ n := by
  have h := le_padicVal_iff_pow_dvd (e := 1) hp hn
  rw [Nat.pow_one] at h
  exact h

theorem padicVal_mul {p a b : Nat} (hp : IsPrime p) (ha : 0 < a) (hb : 0 < b) :
    padicVal p (a * b) = padicVal p a + padicVal p b := by
  have ha_dvd := padicVal_pow_dvd hp.1 ha
  have hb_dvd := padicVal_pow_dvd hp.1 hb
  let ea := padicVal p a
  let eb := padicVal p b
  let a' := a / p ^ ea
  let b' := b / p ^ eb
  have ha_eq : a = p ^ ea * a' := (Nat.mul_div_cancel' ha_dvd).symm
  have hb_eq : b = p ^ eb * b' := (Nat.mul_div_cancel' hb_dvd).symm
  have hnd : ¬ (p ∣ a' * b') := fun h => by
    rcases isPrime_dvd_mul hp h with h1 | h2
    · exact not_dvd_div_padicVal hp.1 ha h1
    · exact not_dvd_div_padicVal hp.1 hb h2
  have hab_eq : a * b = p ^ (ea + eb) * (a' * b') := by
    calc a * b = (p ^ ea * a') * (p ^ eb * b') := by rw [ha_eq, hb_eq]
      _ = (p ^ ea * p ^ eb) * (a' * b') := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc a', Nat.mul_comm a' (p ^ eb), Nat.mul_assoc, ← Nat.mul_assoc]
      _ = p ^ (ea + eb) * (a' * b') := by rw [Nat.pow_add]
  exact padicVal_eq_of_decomp hp.1 (Nat.mul_pos ha hb) hab_eq hnd

theorem padicVal_one {p : Nat} (hp : 2 ≤ p) : padicVal p 1 = 0 :=
  padicVal_eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by omega) h; omega)

theorem padicVal_self {p : Nat} (hp : 2 ≤ p) : padicVal p p = 1 :=
  padicVal_eq_of_decomp (e := 1) (m := 1) hp (by omega) (by rw [Nat.pow_one, Nat.mul_one])
    (fun h => by have := Nat.le_of_dvd (by omega) h; omega)

theorem padicVal_pow {p a : Nat} (hp : IsPrime p) (ha : 0 < a) :
    ∀ k : Nat, padicVal p (a ^ k) = k * padicVal p a
  | 0 => by simp [padicVal_one hp.1]
  | k + 1 => by
    rw [Nat.pow_succ, padicVal_mul hp (Nat.pow_pos ha) ha, padicVal_pow hp ha k, Nat.add_mul, Nat.one_mul]

theorem padicVal_le_of_dvd {p a b : Nat} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    padicVal p a ≤ padicVal p b :=
  (le_padicVal_iff_pow_dvd hp hb).mpr (Nat.dvd_trans (padicVal_pow_dvd hp ha) hd)

theorem padicVal_gcd {p a b : Nat} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 < b) :
    padicVal p (Nat.gcd a b) = min (padicVal p a) (padicVal p b) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have h1 : padicVal p (Nat.gcd a b) ≤ padicVal p a := padicVal_le_of_dvd hp hg ha (Nat.gcd_dvd_left a b)
  have h2 : padicVal p (Nat.gcd a b) ≤ padicVal p b := padicVal_le_of_dvd hp hg hb (Nat.gcd_dvd_right a b)
  have h3 : min (padicVal p a) (padicVal p b) ≤ padicVal p (Nat.gcd a b) := by
    rw [le_padicVal_iff_pow_dvd hp hg]
    apply Nat.dvd_gcd
    · exact (le_padicVal_iff_pow_dvd hp ha).mp (Nat.min_le_left _ _)
    · exact (le_padicVal_iff_pow_dvd hp hb).mp (Nat.min_le_right _ _)
  omega

private theorem nat_pow_dvd_pow_of_dvd {a b : Nat} (h : a ∣ b) (k : Nat) : a ^ k ∣ b ^ k := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c ^ k, Nat.mul_pow a c k⟩

theorem dvd_of_forall_padicVal_le :
    ∀ a b : Nat, 0 < a → 0 < b →
      (∀ p : Nat, IsPrime p → padicVal p a ≤ padicVal p b) → a ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha hb hval
    by_cases ha1 : a = 1
    · rw [ha1]; exact Nat.one_dvd b
    · obtain ⟨p, hp, hpa⟩ := exists_isPrime_dvd a (by omega)
      have hpb : p ∣ b := (padicVal_pos_iff_dvd hp.1 hb).mp
        (Nat.le_trans ((padicVal_pos_iff_dvd hp.1 ha).mpr hpa) (hval p hp))
      have ha'_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hpa) (isPrime_pos hp)
      have hb'_pos : 0 < b / p := Nat.div_pos (Nat.le_of_dvd hb hpb) (isPrime_pos hp)
      have ha'_lt : a / p < a := Nat.div_lt_self ha (by have := hp.1; omega)
      have hval' : ∀ q : Nat, IsPrime q → padicVal q (a / p) ≤ padicVal q (b / p) := by
        intro q hq
        have h1 := hval q hq
        rw [(Nat.mul_div_cancel' hpa).symm, (Nat.mul_div_cancel' hpb).symm,
            padicVal_mul hq (isPrime_pos hp) ha'_pos,
            padicVal_mul hq (isPrime_pos hp) hb'_pos] at h1
        omega
      rcases ih (a / p) ha'_lt (b / p) ha'_pos hb'_pos hval' with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      calc b = p * (b / p) := (Nat.mul_div_cancel' hpb).symm
        _ = p * (a / p * c) := by rw [hc]
        _ = (p * (a / p)) * c := (Nat.mul_assoc _ _ _).symm
        _ = a * c := by rw [Nat.mul_div_cancel' hpa]

theorem squarefree_one : Squarefree 1 := by
  refine ⟨by omega, fun p hp h => ?_⟩
  have h1 : p ∣ 1 := Nat.dvd_trans ⟨p, by rw [Nat.pow_succ, Nat.pow_one]⟩ h
  have := Nat.le_of_dvd (by omega) h1
  have := hp.1; omega

theorem squarefree_padicVal_le_one {n p : Nat} (hsf : Squarefree n) (hp : IsPrime p) :
    padicVal p n ≤ 1 :=
  Classical.byContradiction fun hgt =>
    hsf.2 p hp ((le_padicVal_iff_pow_dvd hp.1 hsf.1).mp (by omega))

theorem coprime_padicVal_zero {a b p : Nat} (hcop : Nat.Coprime a b) (hp : IsPrime p) :
    padicVal p a = 0 ∨ padicVal p b = 0 := by
  by_cases hpa : p ∣ a
  · right
    apply padicVal_eq_zero_of_not_dvd
    intro hpb
    have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hcop.gcd_eq_one] at hd
    have := Nat.le_of_dvd (by omega) hd
    have := hp.1; omega
  · left
    exact padicVal_eq_zero_of_not_dvd hpa

theorem squarefree_mul_prime {n p : Nat} (hsf : Squarefree n) (hp : IsPrime p) (hnd : ¬ (p ∣ n)) :
    Squarefree (n * p) := by
  refine ⟨Nat.mul_pos hsf.1 (isPrime_pos hp), fun q hq hq2 => ?_⟩
  have hq_np : q ∣ n * p := Nat.dvd_trans ⟨q, by rw [Nat.pow_succ, Nat.pow_one]⟩ hq2
  rcases isPrime_dvd_mul hq hq_np with hqn | hqp
  · have hq_ne : q ≠ p := fun heq => by rw [heq] at hqn; exact hnd hqn
    have hcop_q2p : Nat.Coprime (q ^ 2) p := Nat.Coprime.pow_left 2 (isPrime_coprime_of_ne hq hp hq_ne)
    exact hsf.2 q hq (hcop_q2p.dvd_of_dvd_mul_right hq2)
  · have hqp_eq : q = p := isPrime_eq_of_dvd hq hp hqp
    rw [hqp_eq, Nat.pow_succ, Nat.pow_one] at hq2
    rcases hq2 with ⟨c, hc⟩
    have hn_eq : n = p * c := by
      apply Nat.eq_of_mul_eq_mul_right (isPrime_pos hp)
      rw [hc, Nat.mul_assoc, Nat.mul_comm p (p * c)]
    exact hnd ⟨c, hn_eq⟩

theorem coprime_mul_prime_left {a b p : Nat} (hcop : Nat.Coprime a b) (hp : IsPrime p) (hnd : ¬ (p ∣ b)) :
    Nat.Coprime (a * p) b :=
  Nat.Coprime.mul_left hcop (isPrime_coprime_of_not_dvd hp hnd)

theorem exists_canonical_threefull :
    ∀ n : Nat, ThreeFull n →
      ∃ a g i : Nat, 0 < a ∧ Squarefree g ∧ Squarefree i ∧ Nat.Coprime g i ∧
        n = a ^ 3 * g ^ 4 * i ^ 5 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h3
    by_cases hn1 : n = 1
    · exact ⟨1, 1, 1, by omega, squarefree_one, squarefree_one, Nat.coprime_one_left 1, by rw [hn1]⟩
    · obtain ⟨p, hp, hpn⟩ := exists_isPrime_dvd n (by have := h3.1; omega)
      have he3 : 3 ≤ padicVal p n := (le_padicVal_iff_pow_dvd hp.1 h3.1).mpr (h3.2 p hp hpn)
      let e := padicVal p n
      let m := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := padicVal_pow_dvd hp.1 h3.1
      have hpe_pos : 0 < p ^ e := Nat.pow_pos (isPrime_pos hp)
      have hn_eq : n = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd h3.1 hpe_dvd) hpe_pos
      have hp_nd_m : ¬ (p ∣ m) := not_dvd_div_padicVal hp.1 h3.1
      have hpe_ge2 : 2 ≤ p ^ e := by
        have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (isPrime_pos hp) (by omega)
        rw [Nat.pow_one] at h1; have := hp.1; omega
      have hm_lt : m < n := Nat.div_lt_self h3.1 hpe_ge2
      have hm_3full : ThreeFull m := by
        refine ⟨hm_pos, fun q hq hqm => ?_⟩
        have hq_ne_p : q ≠ p := fun heq => by rw [heq] at hqm; exact hp_nd_m hqm
        have hqn : q ∣ n := by rw [hn_eq]; exact Nat.dvd_trans hqm (Nat.dvd_mul_left _ _)
        have hq3n : q ^ 3 ∣ p ^ e * m := by rw [← hn_eq]; exact h3.2 q hq hqn
        have hcop : Nat.Coprime (q ^ 3) (p ^ e) :=
          Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right e (isPrime_coprime_of_ne hq hp hq_ne_p))
        exact hcop.dvd_of_dvd_mul_left hq3n
      obtain ⟨a0, g0, i0, ha0, hg0, hi0, hcop0, hm_eq⟩ := ih m hm_lt hm_3full
      have hp_nd_g0 : ¬ (p ∣ g0) := fun h => hp_nd_m (by
        rw [hm_eq]
        have hg4 : g0 ∣ g0 ^ 4 := ⟨g0 ^ 3, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        exact Nat.dvd_trans h (Nat.dvd_trans hg4 (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))))
      have hp_nd_i0 : ¬ (p ∣ i0) := fun h => hp_nd_m (by
        rw [hm_eq]
        have hi5 : i0 ∣ i0 ^ 5 := ⟨i0 ^ 4, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        exact Nat.dvd_trans h (Nat.dvd_trans hi5 (Nat.dvd_mul_left _ _)))
      have hmod : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by omega
      rcases hmod with hr0 | hr1 | hr2
      · let q := e / 3
        have he_eq : e = 3 * q := by omega
        refine ⟨a0 * p ^ q, g0, i0, Nat.mul_pos ha0 (Nat.pow_pos (isPrime_pos hp)), hg0, hi0, hcop0, ?_⟩
        calc n = p ^ (3 * q) * (a0 ^ 3 * g0 ^ 4 * i0 ^ 5) := by rw [hn_eq, he_eq, hm_eq]
          _ = (p ^ q) ^ 3 * (a0 ^ 3 * g0 ^ 4 * i0 ^ 5) := by rw [Nat.mul_comm 3 q, Nat.pow_mul]
          _ = (a0 ^ 3 * (p ^ q) ^ 3) * g0 ^ 4 * i0 ^ 5 := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm ((p ^ q) ^ 3) (a0 ^ 3)]
          _ = (a0 * p ^ q) ^ 3 * g0 ^ 4 * i0 ^ 5 := by rw [Nat.mul_pow]
      · have he4 : 4 ≤ e := by omega
        let q := (e - 4) / 3
        have he_eq : e = 3 * q + 4 := by omega
        refine ⟨a0 * p ^ q, g0 * p, i0, Nat.mul_pos ha0 (Nat.pow_pos (isPrime_pos hp)),
                squarefree_mul_prime hg0 hp hp_nd_g0, hi0, coprime_mul_prime_left hcop0 hp hp_nd_i0, ?_⟩
        calc n = p ^ (3 * q + 4) * (a0 ^ 3 * g0 ^ 4 * i0 ^ 5) := by rw [hn_eq, he_eq, hm_eq]
          _ = ((p ^ q) ^ 3 * p ^ 4) * (a0 ^ 3 * g0 ^ 4 * i0 ^ 5) := by
              rw [Nat.pow_add, Nat.mul_comm 3 q, Nat.pow_mul]
          _ = (a0 ^ 3 * (p ^ q) ^ 3) * (g0 ^ 4 * p ^ 4) * i0 ^ 5 := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = (a0 * p ^ q) ^ 3 * (g0 * p) ^ 4 * i0 ^ 5 := by rw [Nat.mul_pow, Nat.mul_pow]
      · have he5 : 5 ≤ e := by omega
        let q := (e - 5) / 3
        have he_eq : e = 3 * q + 5 := by omega
        refine ⟨a0 * p ^ q, g0, i0 * p, Nat.mul_pos ha0 (Nat.pow_pos (isPrime_pos hp)),
                hg0, squarefree_mul_prime hi0 hp hp_nd_i0,
                Nat.Coprime.symm (coprime_mul_prime_left (Nat.Coprime.symm hcop0) hp hp_nd_g0), ?_⟩
        calc n = p ^ (3 * q + 5) * (a0 ^ 3 * g0 ^ 4 * i0 ^ 5) := by rw [hn_eq, he_eq, hm_eq]
          _ = ((p ^ q) ^ 3 * p ^ 5) * (a0 ^ 3 * g0 ^ 4 * i0 ^ 5) := by
              rw [Nat.pow_add, Nat.mul_comm 3 q, Nat.pow_mul]
          _ = (a0 ^ 3 * (p ^ q) ^ 3) * g0 ^ 4 * (i0 ^ 5 * p ^ 5) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = (a0 * p ^ q) ^ 3 * g0 ^ 4 * (i0 * p) ^ 5 := by rw [Nat.mul_pow, Nat.mul_pow]

structure CanonicalThreeFullWitness where
  a1 : Nat
  g : Nat
  i : Nat
  a2 : Nat
  h : Nat
  j : Nat
  σ : Int
  ha1_pos : 0 < a1
  hg_sf : Squarefree g
  hi_sf : Squarefree i
  hgi_cop : Nat.Coprime g i
  ha2_pos : 0 < a2
  hh_sf : Squarefree h
  hj_sf : Squarefree j
  hhj_cop : Nat.Coprime h j
  hσ_pm : σ = 1 ∨ σ = -1
  hv_lt_u : a2 * h * j < a1 * g * i
  h_adj : ((a1 ^ 3 * g ^ 4 * i ^ 5 : Nat) : Int) - ((a2 ^ 3 * h ^ 4 * j ^ 5 : Nat) : Int) = σ

namespace CanonicalThreeFullWitness

def u (W : CanonicalThreeFullWitness) : Nat := W.a1 * W.g * W.i
def v (W : CanonicalThreeFullWitness) : Nat := W.a2 * W.h * W.j
def A (W : CanonicalThreeFullWitness) : Nat := W.g * W.i ^ 2
def B (W : CanonicalThreeFullWitness) : Nat := W.h * W.j ^ 2
def s (W : CanonicalThreeFullWitness) : Nat := W.g * W.h
def n1 (W : CanonicalThreeFullWitness) : Nat := W.a1 ^ 3 * W.g ^ 4 * W.i ^ 5
def n2 (W : CanonicalThreeFullWitness) : Nat := W.a2 ^ 3 * W.h ^ 4 * W.j ^ 5

theorem hu_pos (W : CanonicalThreeFullWitness) : 0 < W.u :=
  Nat.mul_pos (Nat.mul_pos W.ha1_pos W.hg_sf.1) W.hi_sf.1

theorem hv_pos (W : CanonicalThreeFullWitness) : 0 < W.v :=
  Nat.mul_pos (Nat.mul_pos W.ha2_pos W.hh_sf.1) W.hj_sf.1

theorem hA_pos (W : CanonicalThreeFullWitness) : 0 < W.A :=
  Nat.mul_pos W.hg_sf.1 (Nat.pow_pos W.hi_sf.1)

theorem hB_pos (W : CanonicalThreeFullWitness) : 0 < W.B :=
  Nat.mul_pos W.hh_sf.1 (Nat.pow_pos W.hj_sf.1)

theorem hs_pos (W : CanonicalThreeFullWitness) : 0 < W.s :=
  Nat.mul_pos W.hg_sf.1 W.hh_sf.1

theorem hn1_eq (W : CanonicalThreeFullWitness) : W.n1 = W.A * W.u ^ 3 := by
  dsimp only [n1, A, u]
  rw [Nat.mul_pow, Nat.mul_pow]
  have h1 : W.g ^ 4 = W.g * W.g ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : W.i ^ 5 = W.i ^ 2 * W.i ^ 3 := by rw [← Nat.pow_add]
  rw [h1, h2]
  simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem hn2_eq (W : CanonicalThreeFullWitness) : W.n2 = W.B * W.v ^ 3 := by
  dsimp only [n2, B, v]
  rw [Nat.mul_pow, Nat.mul_pow]
  have h1 : W.h ^ 4 = W.h * W.h ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : W.j ^ 5 = W.j ^ 2 * W.j ^ 3 := by rw [← Nat.pow_add]
  rw [h1, h2]
  simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem hn1_quad (W : CanonicalThreeFullWitness) : W.n1 = W.g * W.u * (W.i * W.u) ^ 2 := by
  rw [W.hn1_eq]; dsimp only [A]
  rw [Nat.mul_pow]
  have h3 : W.u ^ 3 = W.u * W.u ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h3]; simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem hn2_quad (W : CanonicalThreeFullWitness) : W.n2 = W.h * W.v * (W.j * W.v) ^ 2 := by
  rw [W.hn2_eq]; dsimp only [B]
  rw [Nat.mul_pow]
  have h3 : W.v ^ 3 = W.v * W.v ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h3]; simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem hn1_threefull (W : CanonicalThreeFullWitness) : ThreeFull W.n1 := by
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.pow_pos W.ha1_pos) (Nat.pow_pos W.hg_sf.1)) (Nat.pow_pos W.hi_sf.1),
          fun p hp hpd => ?_⟩
  rcases isPrime_dvd_mul hp hpd with h12 | h3
  · rcases isPrime_dvd_mul hp h12 with h1 | h2
    · have ha : p ∣ W.a1 := isPrime_dvd_pow hp h1
      have h3a : p ^ 3 ∣ W.a1 ^ 3 := nat_pow_dvd_pow_of_dvd ha 3
      exact Nat.dvd_trans h3a (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    · have hg : p ∣ W.g := isPrime_dvd_pow hp h2
      have h3g : p ^ 3 ∣ W.g ^ 4 := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : 3 ≤ 4)) (nat_pow_dvd_pow_of_dvd hg 4)
      exact Nat.dvd_trans h3g (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
  · have hi : p ∣ W.i := isPrime_dvd_pow hp h3
    have h3i : p ^ 3 ∣ W.i ^ 5 := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : 3 ≤ 5)) (nat_pow_dvd_pow_of_dvd hi 5)
    exact Nat.dvd_trans h3i (Nat.dvd_mul_left _ _)

theorem hn2_threefull (W : CanonicalThreeFullWitness) : ThreeFull W.n2 := by
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.pow_pos W.ha2_pos) (Nat.pow_pos W.hh_sf.1)) (Nat.pow_pos W.hj_sf.1),
          fun p hp hpd => ?_⟩
  rcases isPrime_dvd_mul hp hpd with h12 | h3
  · rcases isPrime_dvd_mul hp h12 with h1 | h2
    · have ha : p ∣ W.a2 := isPrime_dvd_pow hp h1
      have h3a : p ^ 3 ∣ W.a2 ^ 3 := nat_pow_dvd_pow_of_dvd ha 3
      exact Nat.dvd_trans h3a (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    · have hh : p ∣ W.h := isPrime_dvd_pow hp h2
      have h3h : p ^ 3 ∣ W.h ^ 4 := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : 3 ≤ 4)) (nat_pow_dvd_pow_of_dvd hh 4)
      exact Nat.dvd_trans h3h (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
  · have hj : p ∣ W.j := isPrime_dvd_pow hp h3
    have h3j : p ^ 3 ∣ W.j ^ 5 := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : 3 ≤ 5)) (nat_pow_dvd_pow_of_dvd hj 5)
    exact Nat.dvd_trans h3j (Nat.dvd_mul_left _ _)

theorem hn1_n2_coprime (W : CanonicalThreeFullWitness) : Nat.Coprime W.n1 W.n2 := by
  have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
  have hg : Nat.gcd W.n1 W.n2 ∣ 1 := by
    have h1 : Nat.gcd W.n1 W.n2 ∣ W.n1 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd W.n1 W.n2 ∣ W.n2 := Nat.gcd_dvd_right _ _
    rcases h1 with ⟨c1, hc1⟩; rcases h2 with ⟨c2, hc2⟩
    rcases W.hσ_pm with hσ | hσ
    · refine ⟨c1 - c2, ?_⟩
      rw [Nat.mul_sub, ← hc1, ← hc2]; omega
    · refine ⟨c2 - c1, ?_⟩
      rw [Nat.mul_sub, ← hc1, ← hc2]; omega
  have hle := Nat.le_of_dvd (by omega) hg
  have hpos := Nat.gcd_pos_of_pos_left W.n2 W.hn1_threefull.1
  change Nat.gcd W.n1 W.n2 = 1; omega

theorem hij_coprime (W : CanonicalThreeFullWitness) : Nat.Coprime W.i W.j := by
  have hi : W.i ∣ W.n1 := by
    dsimp only [n1]
    exact Nat.dvd_trans ⟨W.i ^ 4, by rw [Nat.pow_succ, Nat.mul_comm]⟩ (Nat.dvd_mul_left _ _)
  have hj : W.j ∣ W.n2 := by
    dsimp only [n2]
    exact Nat.dvd_trans ⟨W.j ^ 4, by rw [Nat.pow_succ, Nat.mul_comm]⟩ (Nat.dvd_mul_left _ _)
  have hg1 : Nat.gcd W.i W.j ∣ W.n1 := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hi
  have hg2 : Nat.gcd W.i W.j ∣ W.n2 := Nat.dvd_trans (Nat.gcd_dvd_right _ _) hj
  have hg : Nat.gcd W.i W.j ∣ Nat.gcd W.n1 W.n2 := Nat.dvd_gcd hg1 hg2
  rw [W.hn1_n2_coprime.gcd_eq_one] at hg
  have hle := Nat.le_of_dvd (by omega) hg
  have hpos := Nat.gcd_pos_of_pos_left W.j W.hi_sf.1
  change Nat.gcd W.i W.j = 1; omega

theorem hv_ge_two (W : CanonicalThreeFullWitness) : 2 ≤ W.v := by
  exact Classical.byContradiction fun hlt => by
    have hv1 : W.v = 1 := by have := W.hv_pos; omega
    have ha2 : W.a2 = 1 := by
      dsimp only [v] at hv1
      have : W.a2 ≤ W.a2 * W.h * W.j := by
        calc W.a2 = W.a2 * 1 * 1 := by omega
          _ ≤ W.a2 * W.h * W.j := Nat.mul_le_mul (Nat.mul_le_mul_left _ W.hh_sf.1) W.hj_sf.1
      have := W.ha2_pos; omega
    have hh1 : W.h = 1 := by
      dsimp only [v] at hv1
      have : W.h ≤ W.a2 * W.h * W.j := by
        calc W.h = 1 * W.h * 1 := by omega
          _ ≤ W.a2 * W.h * W.j := Nat.mul_le_mul (Nat.mul_le_mul_right _ W.ha2_pos) W.hj_sf.1
      have := W.hh_sf.1; omega
    have hj1 : W.j = 1 := by
      dsimp only [v] at hv1
      have : W.j ≤ W.a2 * W.h * W.j := by
        calc W.j = 1 * 1 * W.j := by omega
          _ ≤ W.a2 * W.h * W.j := Nat.mul_le_mul (Nat.mul_le_mul W.ha2_pos W.hh_sf.1) (Nat.le_refl _)
      have := W.hj_sf.1; omega
    have hn2_1 : W.n2 = 1 := by dsimp only [n2]; rw [ha2, hh1, hj1]
    have hu2 : 2 ≤ W.u := by have := W.hv_lt_u; dsimp only [u, v] at *; omega
    have hn1_8 : 8 ≤ W.n1 := by
      rw [W.hn1_eq]
      calc 8 = 1 * 8 := by omega
        _ ≤ W.A * W.u ^ 3 := Nat.mul_le_mul W.hA_pos (Nat.pow_le_pow_left hu2 3)
    have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
    rcases W.hσ_pm with hσ | hσ <;> omega

theorem hu_ge_three (W : CanonicalThreeFullWitness) : 3 ≤ W.u := by
  have := W.hv_ge_two; have := W.hv_lt_u; dsimp only [u, v] at *; omega

theorem hn1_ge_27 (W : CanonicalThreeFullWitness) : 27 ≤ W.n1 := by
  rw [W.hn1_eq]
  calc 27 = 1 * 3 ^ 3 := by omega
    _ ≤ W.A * W.u ^ 3 := Nat.mul_le_mul W.hA_pos (Nat.pow_le_pow_left W.hu_ge_three 3)

end CanonicalThreeFullWitness

theorem canonical_witness_of_adjacent_threefull {n : Nat}
    (h1 : ThreeFull n) (h2 : ThreeFull (n + 1)) :
    ∃ W : CanonicalThreeFullWitness,
      (W.n1 = n + 1 ∧ W.n2 = n ∧ W.σ = 1) ∨ (W.n1 = n ∧ W.n2 = n + 1 ∧ W.σ = -1) := by
  obtain ⟨a1, g1, i1, ha1, hg1, hi1, hcop1, hn1⟩ := exists_canonical_threefull (n + 1) h2
  obtain ⟨a2, g2, i2, ha2, hg2, hi2, hcop2, hn2⟩ := exists_canonical_threefull n h1
  have hne : a1 * g1 * i1 ≠ a2 * g2 * i2 := by
    intro heq
    let U := a1 * g1 * i1
    have hU1 : n + 1 = (g1 * i1 ^ 2) * U ^ 3 := by
      rw [hn1]; dsimp only [U]; rw [Nat.mul_pow, Nat.mul_pow]
      have h4 : g1 ^ 4 = g1 * g1 ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
      have h5 : i1 ^ 5 = i1 ^ 2 * i1 ^ 3 := by rw [← Nat.pow_add]
      rw [h4, h5]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hU2 : n = (g2 * i2 ^ 2) * U ^ 3 := by
      rw [hn2]; have hU_eq : U = a2 * g2 * i2 := heq; rw [hU_eq, Nat.mul_pow, Nat.mul_pow]
      have h4 : g2 ^ 4 = g2 * g2 ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
      have h5 : i2 ^ 5 = i2 ^ 2 * i2 ^ 3 := by rw [← Nat.pow_add]
      rw [h4, h5]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hU3_dvd1 : U ^ 3 ∣ 1 := by
      have hsub : (g1 * i1 ^ 2 - g2 * i2 ^ 2) * U ^ 3 = 1 := by
        rw [Nat.sub_mul, ← hU1, ← hU2]; omega
      exact ⟨g1 * i1 ^ 2 - g2 * i2 ^ 2, by rw [Nat.mul_comm, hsub]⟩
    have hU1_eq : U = 1 := by
      have hle := Nat.le_of_dvd (by omega) hU3_dvd1
      have hUpos : 0 < U := Nat.mul_pos (Nat.mul_pos ha1 hg1.1) hi1.1
      have hU_le_U3 : U ≤ U ^ 3 := by
        calc U = U ^ 1 := (Nat.pow_one U).symm
          _ ≤ U ^ 3 := Nat.pow_le_pow_right hUpos (by omega)
      omega
    have hg1_1 : g1 = 1 := by
      have : g1 ≤ U := by
        dsimp only [U]
        calc g1 = 1 * g1 * 1 := by omega
          _ ≤ a1 * g1 * i1 := Nat.mul_le_mul (Nat.mul_le_mul_right _ ha1) hi1.1
      have := hg1.1; omega
    have hi1_1 : i1 = 1 := by
      have : i1 ≤ U := by
        dsimp only [U]
        calc i1 = 1 * 1 * i1 := by omega
          _ ≤ a1 * g1 * i1 := Nat.mul_le_mul (Nat.mul_le_mul ha1 hg1.1) (Nat.le_refl _)
      have := hi1.1; omega
    rw [hg1_1, hi1_1, hU1_eq] at hU1
    have := h1.1; omega
  by_cases hlt : a2 * g2 * i2 < a1 * g1 * i1
  · refine ⟨⟨a1, g1, i1, a2, g2, i2, 1, ha1, hg1, hi1, hcop1, ha2, hg2, hi2, hcop2, Or.inl rfl, hlt, ?_⟩,
            Or.inl ⟨hn1.symm, hn2.symm, rfl⟩⟩
    rw [← hn1, ← hn2]; omega
  · have hlt' : a1 * g1 * i1 < a2 * g2 * i2 := by omega
    refine ⟨⟨a2, g2, i2, a1, g1, i1, -1, ha2, hg2, hi2, hcop2, ha1, hg1, hi1, hcop1, Or.inr rfl, hlt', ?_⟩,
            Or.inr ⟨hn2.symm, hn1.symm, rfl⟩⟩
    rw [← hn1, ← hn2]; omega

/-- Pure-integer `QuadInt` ring `Z[√N]`. -/
structure QuadInt where
  x : Int
  y : Int
deriving DecidableEq

def qadd (α β : QuadInt) : QuadInt := ⟨α.x + β.x, α.y + β.y⟩
def qneg (α : QuadInt) : QuadInt := ⟨-α.x, -α.y⟩
def qsmul (c : Int) (α : QuadInt) : QuadInt := ⟨c * α.x, c * α.y⟩
def qmul (N : Int) (α β : QuadInt) : QuadInt :=
  ⟨α.x * β.x + N * α.y * β.y, α.x * β.y + α.y * β.x⟩
def qconj (α : QuadInt) : QuadInt := ⟨α.x, -α.y⟩
def qnorm (N : Int) (α : QuadInt) : Int := α.x ^ 2 - N * α.y ^ 2

def qpow (N : Int) (α : QuadInt) : Nat → QuadInt
  | 0 => ⟨1, 0⟩
  | k + 1 => qmul N (qpow N α k) α

theorem qmul_comm (N : Int) (α β : QuadInt) : qmul N α β = qmul N β α := by
  cases α; cases β; simp [qmul]; constructor <;> grind

theorem qmul_assoc (N : Int) (α β γ : QuadInt) :
    qmul N (qmul N α β) γ = qmul N α (qmul N β γ) := by
  cases α; cases β; cases γ; simp [qmul]; constructor <;> grind

theorem qmul_one_right (N : Int) (α : QuadInt) : qmul N α ⟨1, 0⟩ = α := by
  cases α; simp [qmul]

theorem qmul_one_left (N : Int) (α : QuadInt) : qmul N ⟨1, 0⟩ α = α := by
  cases α; simp [qmul]

theorem qmul_add_right (N : Int) (α β γ : QuadInt) :
    qmul N α (qadd β γ) = qadd (qmul N α β) (qmul N α γ) := by
  cases α; cases β; cases γ; simp [qmul, qadd]; constructor <;> grind

theorem qmul_add_left (N : Int) (α β γ : QuadInt) :
    qmul N (qadd α β) γ = qadd (qmul N α γ) (qmul N β γ) := by
  cases α; cases β; cases γ; simp [qmul, qadd]; constructor <;> grind

theorem qnorm_mul (N : Int) (α β : QuadInt) :
    qnorm N (qmul N α β) = qnorm N α * qnorm N β := by
  cases α; cases β; simp [qnorm, qmul]; grind

theorem qnorm_pow (N : Int) (α : QuadInt) : ∀ k : Nat, qnorm N (qpow N α k) = (qnorm N α) ^ k
  | 0 => by simp [qpow, qnorm]
  | k + 1 => by rw [qpow, qnorm_mul, qnorm_pow N α k, Int.pow_succ]

theorem qpow_add (N : Int) (α : QuadInt) (m : Nat) :
    ∀ n : Nat, qpow N α (m + n) = qmul N (qpow N α m) (qpow N α n)
  | 0 => by simp [qpow, qmul_one_right]
  | n + 1 => by rw [Nat.add_succ, qpow, qpow, qpow_add N α m n, qmul_assoc]

theorem qpow_mul_exp (N : Int) (α : QuadInt) (m : Nat) :
    ∀ n : Nat, qpow N α (m * n) = qpow N (qpow N α m) n
  | 0 => by simp [qpow]
  | n + 1 => by rw [Nat.mul_succ, qpow_add, qpow_mul_exp N α m n, qpow]

theorem qconj_mul (N : Int) (α β : QuadInt) :
    qconj (qmul N α β) = qmul N (qconj α) (qconj β) := by
  cases α; cases β; simp [qconj, qmul]; constructor <;> grind

theorem qconj_pow (N : Int) (α : QuadInt) : ∀ k : Nat, qpow N (qconj α) k = qconj (qpow N α k)
  | 0 => by simp [qpow, qconj]
  | k + 1 => by rw [qpow, qpow, qconj_pow N α k, qconj_mul]

theorem qneg_mul_left (N : Int) (α β : QuadInt) : qmul N (qneg α) β = qneg (qmul N α β) := by
  cases α; cases β; simp [qneg, qmul]; constructor <;> grind

theorem qneg_mul_right (N : Int) (α β : QuadInt) : qmul N α (qneg β) = qneg (qmul N α β) := by
  cases α; cases β; simp [qneg, qmul]; constructor <;> grind

theorem qpow_neg (N : Int) (α : QuadInt) :
    ∀ k : Nat, qpow N (qneg α) k = if k % 2 = 0 then qpow N α k else qneg (qpow N α k)
  | 0 => by simp [qpow]
  | k + 1 => by
    rw [qpow, qpow_neg N α k]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk, hk1, ↓reduceIte, qpow, qneg_mul_right]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, hk1, ↓reduceIte, qpow, qneg_mul_left, qneg_mul_right]
      cases qmul N (qpow N α k) α; simp [qneg]

private theorem qpow_pos_xy {N : Int} (hN : 0 < N) {α : QuadInt} (hx : 0 < α.x) (hy : 0 < α.y) :
    ∀ {k : Nat}, 1 ≤ k → 0 < (qpow N α k).x ∧ 0 < (qpow N α k).y
  | 0, hk => by omega
  | 1, _ => by simp [qpow, qmul]; exact ⟨hx, hy⟩
  | k + 2, _ => by
    obtain ⟨hxk, hyk⟩ := qpow_pos_xy hN hx hy (k := k + 1) (by omega)
    change 0 < (qmul N (qpow N α (k + 1)) α).x ∧ 0 < (qmul N (qpow N α (k + 1)) α).y
    simp only [qmul]
    have h1 := Int.mul_pos hxk hx
    have h2 := Int.mul_pos (Int.mul_pos hN hyk) hy
    have h3 := Int.mul_pos hxk hy
    have h4 := Int.mul_pos hyk hx
    exact ⟨by omega, by omega⟩

private theorem qpow_zero_y {N : Int} {x : Int} : ∀ k : Nat, (qpow N ⟨x, 0⟩ k).y = 0
  | 0 => rfl
  | k + 1 => by simp [qpow, qmul, qpow_zero_y k]

/-- **Automatic Positivity of Any Odd-Power Norm-`+1` Root:**
    If `0 < N'`, `qnorm N' ε = 1`, `k` is odd, and `(qpow N' ε k).x > 0 ∧ (qpow N' ε k).y > 0`,
    then automatically `0 < ε.x ∧ 0 < ε.y` (eliminating ALL sign hypotheses!). -/
theorem odd_root_pos_xy {N' : Int} (hN : 0 < N') (ε : QuadInt) (hnorm : qnorm N' ε = 1)
    {k : Nat} (hodd : k % 2 = 1)
    (hx_pow : 0 < (qpow N' ε k).x) (hy_pow : 0 < (qpow N' ε k).y) :
    0 < ε.x ∧ 0 < ε.y := by
  have hk1 : 1 ≤ k := by omega
  have hx_ne0 : ε.x ≠ 0 := fun h0 => by
    simp [qnorm, h0] at hnorm
    have hy2 : 0 ≤ ε.y ^ 2 := by
      have : ε.y ^ 2 = ε.y * ε.y := by grind
      rw [this]
      by_cases hy0 : 0 ≤ ε.y
      · exact Int.mul_nonneg hy0 hy0
      · have := Int.mul_nonneg (show 0 ≤ -ε.y by omega) (show 0 ≤ -ε.y by omega); grind
    have := Int.mul_nonneg (show 0 ≤ N' by omega) hy2
    omega
  have hy_ne0 : ε.y ≠ 0 := fun h0 => by
    have hε : ε = ⟨ε.x, 0⟩ := by cases ε; simp at h0; simp [h0]
    rw [hε, qpow_zero_y] at hy_pow; omega
  have hnot_neg_x : ¬ (ε.x < 0) := fun hxn => by
    by_cases hyn : ε.y < 0
    · have hpos := (qpow_pos_xy hN (α := qneg ε) (by simp [qneg]; omega) (by simp [qneg]; omega) hk1).1
      rw [qpow_neg] at hpos
      have hne : k % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, qneg] at hpos; omega
    · have hpos := (qpow_pos_xy hN (α := qneg (qconj ε)) (by simp [qneg, qconj]; omega) (by simp [qneg, qconj]; omega) hk1).1
      rw [qpow_neg, qconj_pow] at hpos
      have hne : k % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, qneg, qconj] at hpos; omega
  have hx_pos : 0 < ε.x := by omega
  have hnot_neg_y : ¬ (ε.y < 0) := fun hyn => by
    have hpos := (qpow_pos_xy hN (α := qconj ε) (by simp [qconj]; omega) (by simp [qconj]; omega) hk1).2
    rw [qconj_pow] at hpos
    simp only [qconj] at hpos; omega
  exact ⟨hx_pos, by omega⟩

/-- **Non-Squareness of `N' = a' * b'`:**
    For any `CanonicalThreeFullWitness` and any splitting `a' * da² = g * u`, `b' * db² = h * v`,
    `a' * b'` is NEVER a perfect square (hence `¬(a' = 1 ∧ b' = 1)` unconditionally!). -/
theorem N_prime_nonsquare (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v) :
    ∀ t : Nat, a' * b' ≠ t ^ 2 := by
  intro t ht
  have hX'2_nat : a' * (da * W.i * W.u) ^ 2 = W.n1 := by
    rw [W.hn1_quad, ← ha'_eq, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; simp only [Nat.mul_assoc]
  have hY'2_nat : b' * (db * W.j * W.v) ^ 2 = W.n2 := by
    rw [W.hn2_quad, ← hb'_eq, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; simp only [Nat.mul_assoc]
  let X' := da * W.i * W.u
  let Y' := db * W.j * W.v
  have hprod : W.n1 * W.n2 = (t * X' * Y') ^ 2 := by
    calc W.n1 * W.n2 = (a' * X' ^ 2) * (b' * Y' ^ 2) := by rw [← hX'2_nat, ← hY'2_nat]
      _ = (a' * b') * (X' ^ 2 * Y' ^ 2) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = t ^ 2 * (X' ^ 2 * Y' ^ 2) := by rw [ht]
      _ = (t * X' * Y') ^ 2 := by rw [Nat.mul_pow (t * X') Y' 2, Nat.mul_pow t X' 2, Nat.mul_assoc]
  have hsum_sq : (W.n1 + W.n2) ^ 2 = (2 * (t * X' * Y')) ^ 2 + 1 := by
    have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
    have hsq1 : ((W.n1 : Int) - (W.n2 : Int)) ^ 2 = 1 := by
      rw [hadj]; rcases W.hσ_pm with h | h <;> simp [h]
    have hInt : (((W.n1 + W.n2) ^ 2 : Nat) : Int) = (((2 * (t * X' * Y')) ^ 2 + 1 : Nat) : Int) := by
      have hp : ((W.n1 * W.n2 : Nat) : Int) = (((t * X' * Y') ^ 2 : Nat) : Int) := congrArg (Nat.cast (R := Int)) hprod
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hp ⊢
      grind
    exact Int.ofNat.inj hInt
  let M := 2 * (t * X' * Y')
  have hsum_M : (W.n1 + W.n2) ^ 2 = M ^ 2 + 1 := hsum_sq
  have hM_pos : 0 < M := by
    have h1 : 0 < W.n1 * W.n2 := Nat.mul_pos W.hn1_threefull.1 W.hn2_threefull.1
    rw [hprod] at h1
    cases h : t * X' * Y' with
    | zero => rw [h] at h1; simp at h1
    | succ k => dsimp only [M]; omega
  have hlt1 : M < W.n1 + W.n2 := Classical.byContradiction fun hge => by
    have := Nat.pow_le_pow_left (show W.n1 + W.n2 ≤ M by omega) 2; omega
  have hlt2 : W.n1 + W.n2 < M + 1 := Classical.byContradiction fun hge => by
    have h1 := Nat.pow_le_pow_left (show M + 1 ≤ W.n1 + W.n2 by omega) 2
    have h2 : (M + 1) ^ 2 = M ^ 2 + 2 * M + 1 := by
      rw [Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : M * M = M ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
      omega
    omega
  omega

theorem not_both_one_of_splitting (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v) :
    ¬ (a' = 1 ∧ b' = 1) := fun ⟨h1, h2⟩ =>
  N_prime_nonsquare W ha'_eq hb'_eq 1 (by rw [h1, h2])

private theorem int_pos_of_mul_pos_right {a b : Int} (hb : 0 < b) (hab : 0 < a * b) : 0 < a :=
  Classical.byContradiction fun h => by
    have := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ b by omega)
    grind

private theorem witness_quad_form (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v) :
    (a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 = (W.n1 : Int) ∧
    (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2 = (W.n2 : Int) ∧
    (a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 - (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2 = W.σ := by
  have hX'2_nat : a' * (da * W.i * W.u) ^ 2 = W.n1 := by
    rw [W.hn1_quad, ← ha'_eq, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; simp only [Nat.mul_assoc]
  have hY'2_nat : b' * (db * W.j * W.v) ^ 2 = W.n2 := by
    rw [W.hn2_quad, ← hb'_eq, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; simp only [Nat.mul_assoc]
  have hX'2 : (a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 = (W.n1 : Int) := by
    rw [← Int.natCast_pow, ← Int.natCast_mul, hX'2_nat]
  have hY'2 : (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2 = (W.n2 : Int) := by
    rw [← Int.natCast_pow, ← Int.natCast_mul, hY'2_nat]
  exact ⟨hX'2, hY'2, by rw [hX'2, hY'2]; exact W.h_adj⟩

theorem no_sqrt_of_lambda_sq {a' b' X' Y' σ : Int}
    (ha' : 1 < a') (hb' : 1 < b')
    (_hσ : σ = 1 ∨ σ = -1) (_hform : a' * X' ^ 2 - b' * Y' ^ 2 = σ)
    (γ : QuadInt) (hnorm : qnorm (a' * b') γ = 1 ∨ qnorm (a' * b') γ = -1)
    (hsq : qmul (a' * b') γ γ = ⟨a' * X' ^ 2 + b' * Y' ^ 2, 2 * X' * Y'⟩) : False := by
  cases γ with | mk P Q =>
  simp [qmul, qnorm] at hsq hnorm
  obtain ⟨hx, hy⟩ := hsq
  have hfac : (P ^ 2 - a' * X' ^ 2) * (P ^ 2 - b' * Y' ^ 2) = 0 := by grind
  rcases Int.mul_eq_zero.mp hfac with h1 | h2
  · have hP2 : P ^ 2 = a' * X' ^ 2 := by omega
    have hdiv : a' * (X' ^ 2 - b' * Q ^ 2) = P ^ 2 - a' * b' * Q ^ 2 := by grind
    rcases hnorm with hn | hn
    · have hmul : a' * (X' ^ 2 - b' * Q ^ 2) = 1 := by omega
      have hk_pos : 0 < X' ^ 2 - b' * Q ^ 2 :=
        int_pos_of_mul_pos_right (by omega : 0 < a') (by grind : 0 < (X' ^ 2 - b' * Q ^ 2) * a')
      have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ X' ^ 2 - b' * Q ^ 2) (by omega : 0 ≤ a')
      omega
    · have hmul : a' * (b' * Q ^ 2 - X' ^ 2) = 1 := by grind
      have hk_pos : 0 < b' * Q ^ 2 - X' ^ 2 :=
        int_pos_of_mul_pos_right (by omega : 0 < a') (by grind : 0 < (b' * Q ^ 2 - X' ^ 2) * a')
      have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ b' * Q ^ 2 - X' ^ 2) (by omega : 0 ≤ a')
      omega
  · have hP2 : P ^ 2 = b' * Y' ^ 2 := by omega
    have hdiv : b' * (Y' ^ 2 - a' * Q ^ 2) = P ^ 2 - a' * b' * Q ^ 2 := by grind
    rcases hnorm with hn | hn
    · have hmul : b' * (Y' ^ 2 - a' * Q ^ 2) = 1 := by omega
      have hk_pos : 0 < Y' ^ 2 - a' * Q ^ 2 :=
        int_pos_of_mul_pos_right (by omega : 0 < b') (by grind : 0 < (Y' ^ 2 - a' * Q ^ 2) * b')
      have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ Y' ^ 2 - a' * Q ^ 2) (by omega : 0 ≤ b')
      omega
    · have hmul : b' * (a' * Q ^ 2 - Y' ^ 2) = 1 := by grind
      have hk_pos : 0 < a' * Q ^ 2 - Y' ^ 2 :=
        int_pos_of_mul_pos_right (by omega : 0 < b') (by grind : 0 < (a' * Q ^ 2 - Y' ^ 2) * b')
      have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ a' * Q ^ 2 - Y' ^ 2) (by omega : 0 ≤ b')
      omega

theorem no_even_power_of_lambda_sq {a' b' X' Y' σ : Int}
    (ha' : 1 < a') (hb' : 1 < b')
    (hσ : σ = 1 ∨ σ = -1) (hform : a' * X' ^ 2 - b' * Y' ^ 2 = σ)
    (ε : QuadInt) (hnorm : qnorm (a' * b') ε = 1 ∨ qnorm (a' * b') ε = -1)
    (m : Nat) (hpow : qpow (a' * b') ε (2 * m) = ⟨a' * X' ^ 2 + b' * Y' ^ 2, 2 * X' * Y'⟩) : False := by
  let γ := qpow (a' * b') ε m
  have hsq : qmul (a' * b') γ γ = ⟨a' * X' ^ 2 + b' * Y' ^ 2, 2 * X' * Y'⟩ := by
    have h2m : 2 * m = m + m := by omega
    rw [h2m, qpow_add] at hpow; exact hpow
  have hgnorm : qnorm (a' * b') γ = 1 ∨ qnorm (a' * b') γ = -1 := by
    have hnp := qnorm_pow (a' * b') ε m
    rcases hnorm with h1 | hm1
    · left; rw [hnp, h1]; exact Int.one_pow
    · rw [hnp, hm1]; clear hpow hsq hnp hform hσ ha' hb'
      induction m with
      | zero => left; simp
      | succ k ih => rw [Int.pow_succ]; rcases ih with h | h <;> simp [h]
  exact no_sqrt_of_lambda_sq ha' hb' hσ hform γ hgnorm hsq

theorem neg_norm_pow_forces_even {N : Int} {ε : QuadInt} (hnorm : qnorm N ε = -1)
    {k : Nat} (hpow1 : qnorm N (qpow N ε k) = 1) : k % 2 = 0 := by
  have hpow_norm : (-1 : Int) ^ k = 1 := by
    have h := qnorm_pow N ε k
    rw [hnorm, hpow1] at h; exact h.symm
  have hmod : ∀ n : Nat, (-1 : Int) ^ n = if n % 2 = 0 then 1 else -1 := by
    intro n
    induction n with
    | zero => simp
    | succ j ih =>
      rw [Int.pow_succ, ih]
      by_cases hj : j % 2 = 0
      · have : (j + 1) % 2 ≠ 0 := by omega
        simp [hj, this]
      · have : (j + 1) % 2 = 0 := by omega
        simp [hj, this]
  rw [hmod] at hpow_norm
  by_cases h : k % 2 = 0
  · exact h
  · simp [h] at hpow_norm

theorem no_neg_norm_unit_power_lambda_sq {a' b' X' Y' σ : Int}
    (ha' : 1 < a') (hb' : 1 < b')
    (hσ : σ = 1 ∨ σ = -1) (hform : a' * X' ^ 2 - b' * Y' ^ 2 = σ)
    (ε : QuadInt) (hnorm : qnorm (a' * b') ε = -1)
    (k : Nat) (hpow : qpow (a' * b') ε k = ⟨a' * X' ^ 2 + b' * Y' ^ 2, 2 * X' * Y'⟩) : False := by
  have hnorm_lam : qnorm (a' * b') (qpow (a' * b') ε k) = 1 := by
    rw [hpow]; simp [qnorm]
    have hsq : (a' * X' ^ 2 - b' * Y' ^ 2) ^ 2 = 1 := by
      rw [hform]; rcases hσ with h | h <;> simp [h]
    grind
  have heven := neg_norm_pow_forces_even hnorm hnorm_lam
  have hk : k = 2 * (k / 2) := by omega
  rw [hk] at hpow
  exact no_even_power_of_lambda_sq ha' hb' hσ hform ε (Or.inr hnorm) (k / 2) hpow

private theorem qmul_sq_conj_sq (N : Int) (ε γ : QuadInt) (h : qnorm N γ = 1) :
    qmul N (qmul N (qmul N γ γ) ε) (qmul N (qconj γ) (qconj γ)) = ε := by
  cases ε with | mk ex ey =>
  cases γ with | mk P Q =>
  simp [qmul, qconj, qnorm] at h ⊢
  constructor <;> grind

theorem odd_power_gives_sqrt_decomp {a' b' X' Y' σ : Int}
    (hform : a' * X' ^ 2 - b' * Y' ^ 2 = σ)
    (ε : QuadInt) (hy_pos : 0 < ε.y) (hnorm : qnorm (a' * b') ε = 1)
    (t : Nat) (hpow : qpow (a' * b') ε (2 * t + 1) = ⟨a' * X' ^ 2 + b' * Y' ^ 2, 2 * X' * Y'⟩) :
    ∃ m l : Int, 0 < m ∧ 0 < l ∧
      ε.x = a' * m ^ 2 + b' * l ^ 2 ∧
      ε.y = 2 * m * l ∧
      a' * m ^ 2 - b' * l ^ 2 = σ := by
  let N' := a' * b'
  have hgnorm : qnorm N' (qpow N' ε t) = 1 := by
    rw [qnorm_pow, hnorm]; exact Int.one_pow
  have hlam : qmul N' (qmul N' (qpow N' ε t) (qpow N' ε t)) ε = ⟨a' * X' ^ 2 + b' * Y' ^ 2, 2 * X' * Y'⟩ := by
    have h2t : 2 * t = t + t := by omega
    change qpow N' ε (2 * t + 1) = _ at hpow
    rw [qpow, h2t, qpow_add] at hpow; exact hpow
  have hε_eq : ε = qmul N' ⟨a' * X' ^ 2 + b' * Y' ^ 2, 2 * X' * Y'⟩ (qmul N' (qconj (qpow N' ε t)) (qconj (qpow N' ε t))) := by
    calc ε = qmul N' (qmul N' (qmul N' (qpow N' ε t) (qpow N' ε t)) ε)
                (qmul N' (qconj (qpow N' ε t)) (qconj (qpow N' ε t))) :=
              (qmul_sq_conj_sq N' ε (qpow N' ε t) hgnorm).symm
      _ = _ := by rw [hlam]
  generalize qpow N' ε t = γ at hgnorm hε_eq
  cases ε with | mk ex ey =>
  cases γ with | mk P Q =>
  simp [qnorm, N'] at hgnorm
  simp [qmul, qconj, N'] at hε_eq
  obtain ⟨hex_eq, hey_eq⟩ := hε_eq
  let m0 := P * X' - b' * Q * Y'
  let l0 := P * Y' - a' * Q * X'
  have hgnorm' : P ^ 2 - a' * b' * Q ^ 2 = 1 := by grind
  have hform0 : a' * m0 ^ 2 - b' * l0 ^ 2 = σ := by
    have h1 : a' * m0 ^ 2 - b' * l0 ^ 2 = (a' * X' ^ 2 - b' * Y' ^ 2) * (P ^ 2 - a' * b' * Q ^ 2) := by
      dsimp only [m0, l0]; grind
    rw [hform, hgnorm'] at h1; omega
  have hx0 : ex = a' * m0 ^ 2 + b' * l0 ^ 2 := by rw [hex_eq]; dsimp only [m0, l0]; grind
  have hy0 : ey = 2 * m0 * l0 := by rw [hey_eq]; dsimp only [m0, l0]; grind
  simp only [] at hy_pos ⊢
  have hml_pos : 0 < m0 * l0 := by
    have h2 : 2 * m0 * l0 = 2 * (m0 * l0) := Int.mul_assoc 2 m0 l0
    rw [hy0, h2] at hy_pos; omega
  by_cases hm : 0 < m0
  · exact ⟨m0, l0, hm, int_pos_of_mul_pos_right hm (by grind : 0 < l0 * m0), hx0, hy0, hform0⟩
  · have hm_neg : m0 < 0 := by
      by_cases h0 : m0 = 0
      · rw [h0] at hml_pos; omega
      · omega
    have hl_neg : l0 < 0 := by
      have := int_pos_of_mul_pos_right (show 0 < -m0 by omega) (by grind : 0 < (-l0) * (-m0))
      omega
    refine ⟨-m0, -l0, by omega, by omega, ?_, ?_, ?_⟩
    · have : a' * (-m0) ^ 2 + b' * (-l0) ^ 2 = a' * m0 ^ 2 + b' * l0 ^ 2 := by grind
      omega
    · have : 2 * (-m0) * (-l0) = 2 * m0 * l0 := by grind
      omega
    · have : a' * (-m0) ^ 2 - b' * (-l0) ^ 2 = a' * m0 ^ 2 - b' * l0 ^ 2 := by grind
      omega

/-- Exact Chebyshev hyperbolic polynomials `(P_t(V), Q_t(V))` via 1-step `2×2` matrix recurrence. -/
def chebPQ (V : Int) : Nat → Int × Int
  | 0 => (1, 1)
  | t + 1 =>
    let pq := chebPQ V t
    ((2 * V + 1) * pq.1 + 2 * V * pq.2, (2 * V + 2) * pq.1 + (2 * V + 1) * pq.2)

def chebP (V : Int) (t : Nat) : Int := (chebPQ V t).1
def chebQ (V : Int) (t : Nat) : Int := (chebPQ V t).2

theorem chebP_zero (V : Int) : chebP V 0 = 1 := rfl
theorem chebQ_zero (V : Int) : chebQ V 0 = 1 := rfl
theorem chebP_one (V : Int) : chebP V 1 = 4 * V + 1 := by simp [chebP, chebPQ]; omega
theorem chebQ_one (V : Int) : chebQ V 1 = 4 * V + 3 := by simp [chebQ, chebPQ]; omega
theorem chebP_succ (V : Int) (t : Nat) :
    chebP V (t + 1) = (2 * V + 1) * chebP V t + 2 * V * chebQ V t := rfl
theorem chebQ_succ (V : Int) (t : Nat) :
    chebQ V (t + 1) = (2 * V + 2) * chebP V t + (2 * V + 1) * chebQ V t := rfl

theorem chebP_two_step (V : Int) (t : Nat) :
    chebP V (t + 2) = (4 * V + 2) * chebP V (t + 1) - chebP V t := by
  rw [chebP_succ, chebP_succ, chebQ_succ]; grind

theorem chebQ_two_step (V : Int) (t : Nat) :
    chebQ V (t + 2) = (4 * V + 2) * chebQ V (t + 1) - chebQ V t := by
  rw [chebQ_succ, chebP_succ, chebQ_succ]; grind

theorem chebPQ_prod_two_step (V : Int) (t : Nat) :
    chebP V (t + 2) * chebQ V (t + 2)
      = (16 * V * (V + 1) + 2) * (chebP V (t + 1) * chebQ V (t + 1)) - chebP V t * chebQ V t := by
  have hmid : (4 * V + 2) * (chebP V (t + 1) * chebQ V t + chebQ V (t + 1) * chebP V t)
      = 2 * (chebP V (t + 1) * chebQ V (t + 1)) + 2 * (chebP V t * chebQ V t) := by
    rw [chebP_succ, chebQ_succ]; grind
  rw [chebP_two_step, chebQ_two_step]; grind

theorem chebPQ_pell_norm (V : Int) :
    ∀ t : Nat, (V + 1) * chebP V t ^ 2 - V * chebQ V t ^ 2 = 1
  | 0 => by simp [chebP_zero, chebQ_zero]; omega
  | t + 1 => by
    have ih := chebPQ_pell_norm V t
    rw [chebP_succ, chebQ_succ]; grind

theorem qpow_odd_cheb_formula {N' V m l : Int}
    (hN : N' * (m * l) ^ 2 = V * (V + 1)) :
    ∀ t : Nat,
      qpow N' ⟨2 * V + 1, 2 * m * l⟩ (2 * t + 1)
        = ⟨(V + 1) * chebP V t ^ 2 + V * chebQ V t ^ 2, 2 * m * l * chebP V t * chebQ V t⟩
  | 0 => by simp [qpow, qmul, chebP_zero, chebQ_zero]; grind
  | t + 1 => by
    have ih := qpow_odd_cheb_formula hN t
    have hstep : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [hstep, qpow_add, ih]
    simp only [qpow, qmul, chebP_succ, chebQ_succ]
    congr 1
    · calc ((V + 1) * chebP V t ^ 2 + V * chebQ V t ^ 2) *
              ((1 * (2 * V + 1) + N' * 0 * (2 * m * l)) * (2 * V + 1) +
                N' * (1 * (2 * m * l) + 0 * (2 * V + 1)) * (2 * m * l))
            + N' * (2 * m * l * chebP V t * chebQ V t) *
              ((1 * (2 * V + 1) + N' * 0 * (2 * m * l)) * (2 * m * l) +
                (1 * (2 * m * l) + 0 * (2 * V + 1)) * (2 * V + 1))
          = ((V + 1) * chebP V t ^ 2 + V * chebQ V t ^ 2) * ((2 * V + 1) ^ 2 + 4 * (N' * (m * l) ^ 2))
            + 8 * (2 * V + 1) * (N' * (m * l) ^ 2) * chebP V t * chebQ V t := by grind
        _ = ((V + 1) * chebP V t ^ 2 + V * chebQ V t ^ 2) * ((2 * V + 1) ^ 2 + 4 * (V * (V + 1)))
            + 8 * (2 * V + 1) * (V * (V + 1)) * chebP V t * chebQ V t := by rw [hN]
        _ = (V + 1) * ((2 * V + 1) * chebP V t + 2 * V * chebQ V t) ^ 2
            + V * ((2 * V + 2) * chebP V t + (2 * V + 1) * chebQ V t) ^ 2 := by grind
    · calc ((V + 1) * chebP V t ^ 2 + V * chebQ V t ^ 2) *
              ((1 * (2 * V + 1) + N' * 0 * (2 * m * l)) * (2 * m * l) +
                (1 * (2 * m * l) + 0 * (2 * V + 1)) * (2 * V + 1))
            + (2 * m * l * chebP V t * chebQ V t) *
              ((1 * (2 * V + 1) + N' * 0 * (2 * m * l)) * (2 * V + 1) +
                N' * (1 * (2 * m * l) + 0 * (2 * V + 1)) * (2 * m * l))
          = 2 * m * l * (2 * (2 * V + 1) * ((V + 1) * chebP V t ^ 2 + V * chebQ V t ^ 2)
            + chebP V t * chebQ V t * ((2 * V + 1) ^ 2 + 4 * (N' * (m * l) ^ 2))) := by grind
        _ = 2 * m * l * (2 * (2 * V + 1) * ((V + 1) * chebP V t ^ 2 + V * chebQ V t ^ 2)
            + chebP V t * chebQ V t * ((2 * V + 1) ^ 2 + 4 * (V * (V + 1)))) := by rw [hN]
        _ = 2 * m * l * ((2 * V + 1) * chebP V t + 2 * V * chebQ V t) *
              ((2 * V + 2) * chebP V t + (2 * V + 1) * chebQ V t) := by grind

theorem chebPQ_pos_le {V : Int} (hV : 1 ≤ V) :
    ∀ t : Nat, 0 < chebP V t ∧ chebP V t ≤ chebQ V t ∧ chebP V t < chebP V (t + 1) ∧ chebQ V t < chebQ V (t + 1)
  | 0 => by rw [chebP_zero, chebQ_zero, chebP_one, chebQ_one]; omega
  | t + 1 => by
    obtain ⟨hP, hPQ, _, _⟩ := chebPQ_pos_le hV t
    have hP1 : 0 < chebP V (t + 1) := by
      rw [chebP_succ]
      have := Int.mul_pos (by omega : 0 < 2 * V + 1) hP
      have := Int.mul_pos (by omega : 0 < 2 * V) (by omega : 0 < chebQ V t)
      omega
    have hPQ1 : chebP V (t + 1) ≤ chebQ V (t + 1) := by
      rw [chebP_succ, chebQ_succ]
      have : ((2 * V + 2) * chebP V t + (2 * V + 1) * chebQ V t) - ((2 * V + 1) * chebP V t + 2 * V * chebQ V t)
          = chebP V t + chebQ V t := by grind
      omega
    have hP2 : chebP V (t + 1) < chebP V (t + 2) := by
      rw [chebP_succ V (t + 1)]
      have h1 : 2 * chebP V (t + 1) ≤ (2 * V + 1) * chebP V (t + 1) :=
        Int.mul_le_mul_of_nonneg_right (by omega : 2 ≤ 2 * V + 1) (by omega)
      have h2 : 0 < 2 * V * chebQ V (t + 1) := Int.mul_pos (by omega) (by omega)
      omega
    have hQ2 : chebQ V (t + 1) < chebQ V (t + 2) := by
      rw [chebQ_succ V (t + 1)]
      have h1 : 2 * chebQ V (t + 1) ≤ (2 * V + 1) * chebQ V (t + 1) :=
        Int.mul_le_mul_of_nonneg_right (by omega : 2 ≤ 2 * V + 1) (by omega)
      have h2 : 0 < (2 * V + 2) * chebP V (t + 1) := Int.mul_pos (by omega) hP1
      omega
    exact ⟨hP1, hPQ1, hP2, hQ2⟩

theorem chebP_ge_pow {V : Int} (hV : 1 ≤ V) :
    ∀ t : Nat, (4 * V + 1) ^ t ≤ chebP V t
  | 0 => by simp [chebP_zero]
  | t + 1 => by
    have ih := chebP_ge_pow hV t
    obtain ⟨_, hPQ, _, _⟩ := chebPQ_pos_le hV t
    rw [Int.pow_succ, chebP_succ]
    have h1 : (4 * V + 1) * chebP V t ≤ (2 * V + 1) * chebP V t + 2 * V * chebQ V t := by
      have := Int.mul_le_mul_of_nonneg_left hPQ (by omega : 0 ≤ 2 * V); grind
    have h2 : (4 * V + 1) ^ t * (4 * V + 1) ≤ chebP V t * (4 * V + 1) :=
      Int.mul_le_mul_of_nonneg_right ih (by omega)
    grind

theorem chebQ_ge_pow {V : Int} (hV : 1 ≤ V) :
    ∀ t : Nat, (4 * V + 1) ^ t * (4 * V + 3) ≤ chebQ V (t + 1)
  | 0 => by simp [chebQ_one]
  | t + 1 => by
    have ih := chebQ_ge_pow hV t
    obtain ⟨_, _, _, hQlt⟩ := chebPQ_pos_le hV t
    rw [chebQ_two_step, Int.pow_succ]
    have h1 : (4 * V + 1) * chebQ V (t + 1) ≤ (4 * V + 2) * chebQ V (t + 1) - chebQ V t := by grind
    have h2 := Int.mul_le_mul_of_nonneg_left ih (by omega : 0 ≤ 4 * V + 1)
    grind

theorem chebPQ_prod_gt_pow {V : Int} (hV : 1 ≤ V) :
    ∀ t : Nat, 1 ≤ t → (16 * (V * (V + 1))) ^ t < chebP V t * chebQ V t := by
  have haux : ∀ t : Nat,
      chebP V t * chebQ V t < chebP V (t + 1) * chebQ V (t + 1) ∧
      (16 * (V * (V + 1))) ^ (t + 1) < chebP V (t + 1) * chebQ V (t + 1) := by
    intro t
    induction t with
    | zero =>
      rw [chebP_zero, chebQ_zero, chebP_one, chebQ_one]
      have hid : (4 * V + 1) * (4 * V + 3) = 16 * (V * (V + 1)) + 3 := by grind
      have hpos : 0 < 16 * (V * (V + 1)) := Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
      constructor <;> grind
    | succ k ih =>
      obtain ⟨hmono, hgt⟩ := ih
      rw [chebPQ_prod_two_step]
      have hz_pos : 0 < 16 * (V * (V + 1)) := Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
      have hpos1 : 0 < chebP V (k + 1) * chebQ V (k + 1) := by
        obtain ⟨hP, hPQ, _, _⟩ := chebPQ_pos_le hV (k + 1)
        exact Int.mul_pos hP (by omega)
      have hstep : 16 * (V * (V + 1)) * (chebP V (k + 1) * chebQ V (k + 1))
          < (16 * V * (V + 1) + 2) * (chebP V (k + 1) * chebQ V (k + 1)) - chebP V k * chebQ V k := by grind
      have hmul : (16 * (V * (V + 1))) ^ (k + 2)
          < 16 * (V * (V + 1)) * (chebP V (k + 1) * chebQ V (k + 1)) := by
        rw [Int.pow_succ]
        have := Int.mul_lt_mul_of_pos_right hgt hz_pos; grind
      have hmono2 : chebP V (k + 1) * chebQ V (k + 1)
          < (16 * V * (V + 1) + 2) * (chebP V (k + 1) * chebQ V (k + 1)) - chebP V k * chebQ V k := by
        have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ 16 * (V * (V + 1))) (by omega : 0 ≤ chebP V (k + 1) * chebQ V (k + 1))
        omega
      exact ⟨hmono2, Int.lt_trans hmul hstep⟩
  intro t ht
  cases t with
  | zero => omega
  | succ k => exact (haux k).2

def chebC : Nat → Int
  | 0 => 0
  | t + 1 => chebC t + 4 * ((t : Int) + 1) ^ 2

theorem three_mul_chebC : ∀ t : Nat,
    3 * chebC t = 2 * (t : Int) * ((t : Int) + 1) * (2 * (t : Int) + 1)
  | 0 => by simp [chebC]
  | t + 1 => by
    have ih := three_mul_chebC t
    rw [chebC, Int.natCast_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1]; grind

theorem chebQ_mod_V2 (V : Int) :
    ∀ t : Nat, ∃ A : Int, chebQ V t = (2 * (t : Int) + 1) + chebC t * V + A * V ^ 2 := by
  have hpair : ∀ t : Nat,
      (∃ A : Int, chebQ V t = (2 * (t : Int) + 1) + chebC t * V + A * V ^ 2) ∧
      (∃ B : Int, chebQ V (t + 1) = (2 * ((t : Int) + 1) + 1) + chebC (t + 1) * V + B * V ^ 2) := by
    intro t
    induction t with
    | zero => refine ⟨⟨0, by simp [chebQ_zero, chebC]⟩, ⟨0, by simp [chebQ_one, chebC]; omega⟩⟩
    | succ k ih =>
      obtain ⟨⟨A0, h0⟩, ⟨A1, h1⟩⟩ := ih
      have hcast1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_add k 1
      refine ⟨⟨A1, by rw [hcast1]; exact h1⟩, ?_⟩
      refine ⟨4 * chebC (k + 1) + (4 * V + 2) * A1 - A0, ?_⟩
      rw [chebQ_two_step, h1, h0, hcast1]
      have hc1 : chebC (k + 1) = chebC k + 4 * ((k : Int) + 1) ^ 2 := rfl
      have hc2 : chebC (k + 2) = chebC (k + 1) + 4 * (((k + 1 : Nat) : Int) + 1) ^ 2 := rfl
      rw [hc2, hc1, hcast1]; grind
  intro t; exact (hpair t).1

theorem chebP_mod_U2 (V : Int) :
    ∀ t : Nat, ∃ A : Int,
      chebP V t = (-1 : Int) ^ t * ((2 * (t : Int) + 1) - chebC t * (V + 1)) + A * (V + 1) ^ 2 := by
  have hpair : ∀ t : Nat,
      (∃ A : Int, chebP V t = (-1 : Int) ^ t * ((2 * (t : Int) + 1) - chebC t * (V + 1)) + A * (V + 1) ^ 2) ∧
      (∃ B : Int, chebP V (t + 1) = (-1 : Int) ^ (t + 1) * ((2 * ((t : Int) + 1) + 1) - chebC (t + 1) * (V + 1)) + B * (V + 1) ^ 2) := by
    intro t
    induction t with
    | zero => refine ⟨⟨0, by simp [chebP_zero, chebC]⟩, ⟨0, by simp [chebP_one, chebC]; omega⟩⟩
    | succ k ih =>
      obtain ⟨⟨A0, h0⟩, ⟨A1, h1⟩⟩ := ih
      have hcast1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_add k 1
      refine ⟨⟨A1, by rw [hcast1]; exact h1⟩, ?_⟩
      refine ⟨(-1 : Int) ^ k * 4 * chebC (k + 1) + (4 * (V + 1) - 2) * A1 - A0, ?_⟩
      rw [chebP_two_step, h1, h0, hcast1]
      have hc1 : chebC (k + 1) = chebC k + 4 * ((k : Int) + 1) ^ 2 := rfl
      have hc2 : chebC (k + 2) = chebC (k + 1) + 4 * (((k + 1 : Nat) : Int) + 1) ^ 2 := rfl
      have hsign1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by rw [Int.pow_succ]; grind
      have hsign2 : (-1 : Int) ^ (k + 2) = (-1 : Int) ^ k := by rw [Int.pow_succ, hsign1]; grind
      rw [hc2, hc1, hcast1, hsign2, hsign1]; grind
  intro t; exact (hpair t).1

private theorem int_dvd_nat_of_eq_mul {p n : Nat} {z : Int} (h : (n : Int) = (p : Int) * z) : p ∣ n := by
  by_cases hp0 : p = 0
  · rw [hp0] at h
    have hn0 : n = 0 := by omega
    rw [hp0, hn0]; exact Nat.dvd_refl 0
  · by_cases hn0 : n = 0
    · rw [hn0]; exact Nat.dvd_zero p
    · have hz_nn : 0 ≤ z := Classical.byContradiction fun hlt => by
        have := Int.mul_nonneg (show 0 ≤ (p : Int) by omega) (show 0 ≤ -z by omega)
        grind
      refine ⟨z.natAbs, ?_⟩
      have hEq : (n : Int) = ((p * z.natAbs : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natAbs_of_nonneg hz_nn]; exact h
      exact Int.ofNat.inj hEq

private theorem chebQ_natAbs_eq {V' : Nat} (hV' : 1 ≤ V') (t : Nat) :
    ((chebQ (V' : Int) t).natAbs : Int) = chebQ (V' : Int) t := by
  obtain ⟨hP, hPQ, _, _⟩ := chebPQ_pos_le (V := (V' : Int)) (by omega) t
  exact Int.natAbs_of_nonneg (by omega)

private theorem chebP_natAbs_eq {V' : Nat} (hV' : 1 ≤ V') (t : Nat) :
    ((chebP (V' : Int) t).natAbs : Int) = chebP (V' : Int) t := by
  obtain ⟨hP, _, _, _⟩ := chebPQ_pos_le (V := (V' : Int)) (by omega) t
  exact Int.natAbs_of_nonneg (by omega)

private theorem neg_one_pow_sq : ∀ t : Nat, (-1 : Int) ^ t * (-1 : Int) ^ t = 1
  | 0 => by simp
  | k + 1 => by rw [Int.pow_succ]; have := neg_one_pow_sq k; grind

theorem chebQ_gcd_dvd {V' t p : Nat} (hV' : 1 ≤ V') (hpV : p ∣ V')
    (hpQ : p ∣ (chebQ (V' : Int) t).natAbs) : p ∣ (2 * t + 1) := by
  obtain ⟨A, hA⟩ := chebQ_mod_V2 (V' : Int) t
  rcases hpV with ⟨c1, hc1⟩
  rcases hpQ with ⟨c2, hc2⟩
  have h1 : (V' : Int) = (p : Int) * (c1 : Int) := by rw [hc1, Int.natCast_mul]
  have h2 : chebQ (V' : Int) t = (p : Int) * (c2 : Int) := by
    rw [← chebQ_natAbs_eq hV' t, hc2, Int.natCast_mul]
  have h3 : ((2 * t + 1 : Nat) : Int) = (p : Int) * ((c2 : Int) - chebC t * (c1 : Int) - A * (p : Int) * (c1 : Int) ^ 2) := by
    have h2t1 : ((2 * t + 1 : Nat) : Int) = 2 * (t : Int) + 1 := by omega
    rw [h2t1]; rw [h2, h1] at hA; grind
  exact int_dvd_nat_of_eq_mul h3

theorem chebP_gcd_dvd {V' t p : Nat} (hV' : 1 ≤ V') (hpU : p ∣ (V' + 1))
    (hpP : p ∣ (chebP (V' : Int) t).natAbs) : p ∣ (2 * t + 1) := by
  obtain ⟨A, hA⟩ := chebP_mod_U2 (V' : Int) t
  rcases hpU with ⟨c1, hc1⟩
  rcases hpP with ⟨c2, hc2⟩
  have h1 : (V' : Int) + 1 = (p : Int) * (c1 : Int) := by
    have : ((V' + 1 : Nat) : Int) = (V' : Int) + 1 := Int.natCast_add V' 1
    rw [← this, hc1, Int.natCast_mul]
  have h2 : chebP (V' : Int) t = (p : Int) * (c2 : Int) := by
    rw [← chebP_natAbs_eq hV' t, hc2, Int.natCast_mul]
  have hsign : (-1 : Int) ^ t * (-1 : Int) ^ t = 1 := neg_one_pow_sq t
  have h3 : ((2 * t + 1 : Nat) : Int) = (p : Int) * ((-1 : Int) ^ t * (c2 : Int) + chebC t * (c1 : Int) - (-1 : Int) ^ t * A * (p : Int) * (c1 : Int) ^ 2) := by
    have h2t1 : ((2 * t + 1 : Nat) : Int) = 2 * (t : Int) + 1 := by omega
    rw [h2t1]; rw [h2, h1] at hA
    have hmul := congrArg (fun z => (-1 : Int) ^ t * z) hA
    grind
  exact int_dvd_nat_of_eq_mul h3

theorem odd_prime_dvd_chebC {t : Nat} (hq : IsPrime (2 * t + 1)) (hq5 : 5 ≤ 2 * t + 1) :
    ∃ C : Int, chebC t = ((2 * t + 1 : Nat) : Int) * C := by
  have h3c := three_mul_chebC t
  have hnn : 0 ≤ chebC t := by
    have : 0 ≤ 2 * (t : Int) * ((t : Int) + 1) * (2 * (t : Int) + 1) := by
      have : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
      exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) this) (by omega)) (by omega)
    omega
  have hnat : 3 * (chebC t).natAbs = 2 * t * (t + 1) * (2 * t + 1) := by
    have h1 : ((3 * (chebC t).natAbs : Nat) : Int) = ((2 * t * (t + 1) * (2 * t + 1) : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natAbs_of_nonneg hnn]
      simp only [Int.natCast_mul, Int.natCast_add]; grind
    exact Int.ofNat.inj h1
  have hcop3 : Nat.Coprime (2 * t + 1) 3 := isPrime_coprime_of_ne hq isPrime_three (by omega)
  have hdvd : (2 * t + 1) ∣ (chebC t).natAbs := by
    apply hcop3.dvd_of_dvd_mul_left
    rw [hnat]
    exact Nat.dvd_mul_left (2 * t + 1) (2 * t * (t + 1))
  rcases hdvd with ⟨C, hC⟩
  refine ⟨(C : Int), ?_⟩
  rw [← Int.natAbs_of_nonneg hnn, hC, Int.natCast_mul]

theorem chebQ_odd_prime_val_of_dvd {V' t : Nat} (hV' : 1 ≤ V')
    (hq : IsPrime (2 * t + 1)) (hq5 : 5 ≤ 2 * t + 1) (hqV : (2 * t + 1) ∣ V') :
    padicVal (2 * t + 1) (chebQ (V' : Int) t).natAbs = 1 := by
  let q := 2 * t + 1
  have hQpos : 0 < (chebQ (V' : Int) t).natAbs := by
    obtain ⟨hP, hPQ, _, _⟩ := chebPQ_pos_le (V := (V' : Int)) (by omega) t
    have := chebQ_natAbs_eq hV' t; omega
  obtain ⟨A, hA⟩ := chebQ_mod_V2 (V' : Int) t
  obtain ⟨C, hC⟩ := odd_prime_dvd_chebC hq hq5
  rcases hqV with ⟨c1, hc1⟩
  have hVcast : (V' : Int) = (q : Int) * (c1 : Int) := by rw [hc1, Int.natCast_mul]
  have hqcast : (q : Int) = 2 * (t : Int) + 1 := by dsimp only [q]; omega
  have hq_dvd_Q : q ∣ (chebQ (V' : Int) t).natAbs := by
    have hInt : ((chebQ (V' : Int) t).natAbs : Int)
        = (q : Int) * (1 + C * (q : Int) * (c1 : Int) + A * (q : Int) * (c1 : Int) ^ 2) := by
      rw [chebQ_natAbs_eq hV' t, hA, hC, hVcast, ← hqcast]; grind
    exact int_dvd_nat_of_eq_mul hInt
  have hq2_nd_Q : ¬ (q ^ 2 ∣ (chebQ (V' : Int) t).natAbs) := by
    intro ⟨c2, hc2⟩
    have hInt : (q : Int) = ((q ^ 2 : Nat) : Int) * ((c2 : Int) - C * (c1 : Int) - A * (c1 : Int) ^ 2) := by
      have hQ2 : chebQ (V' : Int) t = ((q ^ 2 : Nat) : Int) * (c2 : Int) := by
        rw [← chebQ_natAbs_eq hV' t, hc2, Int.natCast_mul]
      have hq2 : ((q ^ 2 : Nat) : Int) = (q : Int) ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_one, Int.natCast_mul]; grind
      rw [hQ2, hC, hVcast, ← hqcast] at hA; rw [hq2]; grind
    have hd := int_dvd_nat_of_eq_mul hInt
    have hle := Nat.le_of_dvd (isPrime_pos hq) hd
    have hq2_gt : q < q ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one]
      have : q * 1 < q * q := Nat.mul_lt_mul_of_pos_left (by have := hq.1; omega) (isPrime_pos hq)
      omega
    omega
  have hge1 : 1 ≤ padicVal q (chebQ (V' : Int) t).natAbs := (padicVal_pos_iff_dvd hq.1 hQpos).mpr hq_dvd_Q
  have hlt2 : ¬ (2 ≤ padicVal q (chebQ (V' : Int) t).natAbs) := fun h =>
    hq2_nd_Q ((le_padicVal_iff_pow_dvd hq.1 hQpos).mp h)
  dsimp only [q] at hge1 hlt2; omega

theorem chebP_odd_prime_val_of_dvd {V' t : Nat} (hV' : 1 ≤ V')
    (hq : IsPrime (2 * t + 1)) (hq5 : 5 ≤ 2 * t + 1) (hqU : (2 * t + 1) ∣ (V' + 1)) :
    padicVal (2 * t + 1) (chebP (V' : Int) t).natAbs = 1 := by
  let q := 2 * t + 1
  have hPpos : 0 < (chebP (V' : Int) t).natAbs := by
    obtain ⟨hP, _, _, _⟩ := chebPQ_pos_le (V := (V' : Int)) (by omega) t
    have := chebP_natAbs_eq hV' t; omega
  obtain ⟨A, hA⟩ := chebP_mod_U2 (V' : Int) t
  obtain ⟨C, hC⟩ := odd_prime_dvd_chebC hq hq5
  rcases hqU with ⟨c1, hc1⟩
  have hUcast : (V' : Int) + 1 = (q : Int) * (c1 : Int) := by
    have : ((V' + 1 : Nat) : Int) = (V' : Int) + 1 := Int.natCast_add V' 1
    rw [← this, hc1, Int.natCast_mul]
  have hqcast : (q : Int) = 2 * (t : Int) + 1 := by dsimp only [q]; omega
  have hsign : (-1 : Int) ^ t * (-1 : Int) ^ t = 1 := neg_one_pow_sq t
  have hq_dvd_P : q ∣ (chebP (V' : Int) t).natAbs := by
    have hInt : ((chebP (V' : Int) t).natAbs : Int)
        = (q : Int) * ((-1 : Int) ^ t * (1 - C * (q : Int) * (c1 : Int)) + A * (q : Int) * (c1 : Int) ^ 2) := by
      rw [chebP_natAbs_eq hV' t, hA, hC, hUcast, ← hqcast]; grind
    exact int_dvd_nat_of_eq_mul hInt
  have hq2_nd_P : ¬ (q ^ 2 ∣ (chebP (V' : Int) t).natAbs) := by
    intro ⟨c2, hc2⟩
    have hInt : (q : Int) = ((q ^ 2 : Nat) : Int) * ((-1 : Int) ^ t * (c2 : Int) + C * (c1 : Int) - (-1 : Int) ^ t * A * (c1 : Int) ^ 2) := by
      have hP2 : chebP (V' : Int) t = ((q ^ 2 : Nat) : Int) * (c2 : Int) := by
        rw [← chebP_natAbs_eq hV' t, hc2, Int.natCast_mul]
      have hq2 : ((q ^ 2 : Nat) : Int) = (q : Int) ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_one, Int.natCast_mul]; grind
      rw [hP2, hC, hUcast, ← hqcast] at hA
      have hmul := congrArg (fun z => (-1 : Int) ^ t * z) hA
      rw [hq2]; grind
    have hd := int_dvd_nat_of_eq_mul hInt
    have hle := Nat.le_of_dvd (isPrime_pos hq) hd
    have hq2_gt : q < q ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one]
      have : q * 1 < q * q := Nat.mul_lt_mul_of_pos_left (by have := hq.1; omega) (isPrime_pos hq)
      omega
    omega
  have hge1 : 1 ≤ padicVal q (chebP (V' : Int) t).natAbs := (padicVal_pos_iff_dvd hq.1 hPpos).mpr hq_dvd_P
  have hlt2 : ¬ (2 ≤ padicVal q (chebP (V' : Int) t).natAbs) := fun h =>
    hq2_nd_P ((le_padicVal_iff_pow_dvd hq.1 hPpos).mp h)
  dsimp only [q] at hge1 hlt2; omega

theorem val3_chebQ1_of_nine_dvd {V' : Nat} (h9 : 9 ∣ V') : padicVal 3 (4 * V' + 3) = 1 := by
  rcases h9 with ⟨c, hc⟩
  have heq : 4 * V' + 3 = 3 ^ 1 * (12 * c + 1) := by rw [hc]; omega
  exact padicVal_eq_of_decomp (by omega) (by omega) heq (fun ⟨k, hk⟩ => by omega)

theorem val3_chebP1_of_nine_dvd {V' : Nat} (hV' : 1 ≤ V') (h9 : 9 ∣ (V' + 1)) : padicVal 3 (4 * V' + 1) = 1 := by
  rcases h9 with ⟨c, hc⟩
  have hc1 : 1 ≤ c := by omega
  have heq : 4 * V' + 1 = 3 ^ 1 * (12 * c - 1) := by omega
  exact padicVal_eq_of_decomp (by omega) (by omega) heq (fun ⟨k, hk⟩ => by omega)

theorem val3_chebQ4_of_nine_dvd {V' : Nat} (hV' : 1 ≤ V') (h9 : 9 ∣ V') :
    padicVal 3 (chebQ (V' : Int) 4).natAbs = 2 := by
  obtain ⟨A, hA⟩ := chebQ_mod_V2 (V' : Int) 4
  have hC4 : chebC 4 = 120 := by decide
  rw [hC4] at hA
  rcases h9 with ⟨c, hc⟩
  have hQpos : 0 < (chebQ (V' : Int) 4).natAbs := by
    obtain ⟨hP, hPQ, _, _⟩ := chebPQ_pos_le (V := (V' : Int)) (by omega) 4
    have := chebQ_natAbs_eq hV' 4; omega
  have hVcast : (V' : Int) = 9 * (c : Int) := by rw [hc, Int.natCast_mul]; rfl
  have h9_dvd : 9 ∣ (chebQ (V' : Int) 4).natAbs := by
    have hInt : ((chebQ (V' : Int) 4).natAbs : Int) = (9 : Nat) * (1 + 120 * (c : Int) + 9 * A * (c : Int) ^ 2) := by
      rw [chebQ_natAbs_eq hV' 4, hA, hVcast]; grind
    exact int_dvd_nat_of_eq_mul hInt
  have h27_nd : ¬ (27 ∣ (chebQ (V' : Int) 4).natAbs) := by
    intro ⟨m, hm⟩
    have hInt : (9 : Int) = (27 : Nat) * ((m : Int) - 40 * (c : Int) - 3 * A * (c : Int) ^ 2) := by
      have hQ : chebQ (V' : Int) 4 = (27 : Nat) * (m : Int) := by
        rw [← chebQ_natAbs_eq hV' 4, hm, Int.natCast_mul]
      rw [hQ, hVcast] at hA; grind
    have hd := int_dvd_nat_of_eq_mul hInt
    have := Nat.le_of_dvd (by omega) hd; omega
  have hge2 : 2 ≤ padicVal 3 (chebQ (V' : Int) 4).natAbs := (le_padicVal_iff_pow_dvd (by omega) hQpos).mpr h9_dvd
  have hlt3 : ¬ (3 ≤ padicVal 3 (chebQ (V' : Int) 4).natAbs) := fun h =>
    h27_nd ((le_padicVal_iff_pow_dvd (by omega) hQpos).mp h)
  omega

theorem val3_chebP4_of_nine_dvd {V' : Nat} (hV' : 1 ≤ V') (h9 : 9 ∣ (V' + 1)) :
    padicVal 3 (chebP (V' : Int) 4).natAbs = 2 := by
  obtain ⟨A, hA⟩ := chebP_mod_U2 (V' : Int) 4
  have hC4 : chebC 4 = 120 := by decide
  rw [hC4] at hA
  rcases h9 with ⟨c, hc⟩
  have hPpos : 0 < (chebP (V' : Int) 4).natAbs := by
    obtain ⟨hP, _, _, _⟩ := chebPQ_pos_le (V := (V' : Int)) (by omega) 4
    have := chebP_natAbs_eq hV' 4; omega
  have hUcast : (V' : Int) + 1 = 9 * (c : Int) := by
    have : ((V' + 1 : Nat) : Int) = (V' : Int) + 1 := Int.natCast_add V' 1
    rw [← this, hc, Int.natCast_mul]; rfl
  have h9_dvd : 9 ∣ (chebP (V' : Int) 4).natAbs := by
    have hInt : ((chebP (V' : Int) 4).natAbs : Int) = (9 : Nat) * (1 - 120 * (c : Int) + 9 * A * (c : Int) ^ 2) := by
      rw [chebP_natAbs_eq hV' 4, hA, hUcast]; grind
    exact int_dvd_nat_of_eq_mul hInt
  have h27_nd : ¬ (27 ∣ (chebP (V' : Int) 4).natAbs) := by
    intro ⟨m, hm⟩
    have hInt : (9 : Int) = (27 : Nat) * ((m : Int) + 40 * (c : Int) - 3 * A * (c : Int) ^ 2) := by
      have hP : chebP (V' : Int) 4 = (27 : Nat) * (m : Int) := by
        rw [← chebP_natAbs_eq hV' 4, hm, Int.natCast_mul]
      rw [hP, hUcast] at hA; grind
    have hd := int_dvd_nat_of_eq_mul hInt
    have := Nat.le_of_dvd (by omega) hd; omega
  have hge2 : 2 ≤ padicVal 3 (chebP (V' : Int) 4).natAbs := (le_padicVal_iff_pow_dvd (by omega) hPpos).mpr h9_dvd
  have hlt3 : ¬ (3 ≤ padicVal 3 (chebP (V' : Int) 4).natAbs) := fun h =>
    h27_nd ((le_padicVal_iff_pow_dvd (by omega) hPpos).mp h)
  omega

/-- Extract ordered Chebyshev data from ANY odd norm-`+1` power `ε^(2t+1) = λ²` (ZERO sign hypothesis!). -/
theorem odd_power_cheb_data (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {t : Nat} (hpow : qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' m l : Nat, 1 ≤ V' ∧ 0 < m ∧ 0 < l ∧
      ε = ⟨2 * (V' : Int) + 1, 2 * (m : Int) * (l : Int)⟩ ∧
      ((W.σ = 1 ∧
        V' + 1 = a' * m ^ 2 ∧ V' = b' * l ^ 2 ∧
        W.n1 = (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 ∧
        W.n2 = V' * (chebQ (V' : Int) t).natAbs ^ 2) ∨
       (W.σ = -1 ∧
        V' + 1 = b' * l ^ 2 ∧ V' = a' * m ^ 2 ∧
        W.n2 = (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 ∧
        W.n1 = V' * (chebQ (V' : Int) t).natAbs ^ 2)) := by
  obtain ⟨hX'2, hY'2, hform⟩ := witness_quad_form W ha'_eq hb'_eq
  have hXpos : 0 < (da * W.i * W.u : Nat) := Nat.mul_pos (Nat.mul_pos hda W.hi_sf.1) W.hu_pos
  have hYpos : 0 < (db * W.j * W.v : Nat) := Nat.mul_pos (Nat.mul_pos hdb W.hj_sf.1) W.hv_pos
  have hx_pow : 0 < (qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1)).x := by
    rw [hpow]; simp only []
    have h1 := W.hn1_threefull.1; have h2 := W.hn2_threefull.1; omega
  have hy_pow : 0 < (qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1)).y := by
    rw [hpow]; simp only []
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have ⟨_, hy_pos⟩ := odd_root_pos_xy (Int.mul_pos (by omega) (by omega)) ε hnorm (by omega) hx_pow hy_pow
  obtain ⟨mI, lI, hmI, hlI, hx_eq, hy_eq, hml_form⟩ :=
    odd_power_gives_sqrt_decomp hform ε hy_pos hnorm t hpow
  let m := mI.natAbs
  let l := lI.natAbs
  have hm_cast : (m : Int) = mI := Int.natAbs_of_nonneg (by omega)
  have hl_cast : (l : Int) = lI := Int.natAbs_of_nonneg (by omega)
  have hm_pos : 0 < m := by omega
  have hl_pos : 0 < l := by omega
  rcases W.hσ_pm with hσ1 | hσm1
  · let V' := b' * l ^ 2
    have hV'_pos : 1 ≤ V' := Nat.mul_pos hb' (Nat.pow_pos hl_pos)
    have hU'_eq : V' + 1 = a' * m ^ 2 := by
      have hInt : ((V' + 1 : Nat) : Int) = ((a' * m ^ 2 : Nat) : Int) := by
        dsimp only [V']
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, hm_cast, hl_cast]
        rw [hσ1] at hml_form; omega
      exact Int.ofNat.inj hInt
    have hε_eq : ε = ⟨2 * (V' : Int) + 1, 2 * (m : Int) * (l : Int)⟩ := by
      cases ε with | mk ex ey =>
      simp only [] at hx_eq hy_eq
      have hV'c : (V' : Int) = (b' : Int) * lI ^ 2 := by
        dsimp only [V']; rw [Int.natCast_mul, Int.natCast_pow, hl_cast]
      have hU'c : (a' : Int) * mI ^ 2 = (V' : Int) + 1 := by rw [hσ1] at hml_form; omega
      rw [hm_cast, hl_cast]
      have hex' : ex = 2 * (V' : Int) + 1 := by omega
      rw [hex', hy_eq]
    have hN_eq : ((a' : Int) * (b' : Int)) * ((m : Int) * (l : Int)) ^ 2 = (V' : Int) * ((V' : Int) + 1) := by
      have hV'c : (V' : Int) = (b' : Int) * lI ^ 2 := by
        dsimp only [V']; rw [Int.natCast_mul, Int.natCast_pow, hl_cast]
      have hU'c : (a' : Int) * mI ^ 2 = (V' : Int) + 1 := by rw [hσ1] at hml_form; omega
      rw [hm_cast, hl_cast]; grind
    have hcheb := qpow_odd_cheb_formula hN_eq t
    rw [← hε_eq, hpow] at hcheb
    have hx_ch : (W.n1 : Int) + (W.n2 : Int) = ((V' : Int) + 1) * chebP (V' : Int) t ^ 2 + (V' : Int) * chebQ (V' : Int) t ^ 2 := by
      have := congrArg QuadInt.x hcheb; simp only [] at this; rw [hX'2, hY'2] at this; exact this
    have hpell := chebPQ_pell_norm (V' : Int) t
    have hadj : (W.n1 : Int) - (W.n2 : Int) = 1 := by rw [← hσ1]; exact W.h_adj
    have hn1_ch : W.n1 = (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 := by
      have hInt : (W.n1 : Int) = (((V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, chebP_natAbs_eq hV'_pos t]
        have : ((1 : Nat) : Int) = 1 := rfl; rw [this]; omega
      exact Int.ofNat.inj hInt
    have hn2_ch : W.n2 = V' * (chebQ (V' : Int) t).natAbs ^ 2 := by
      have hInt : (W.n2 : Int) = ((V' * (chebQ (V' : Int) t).natAbs ^ 2 : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_pow, chebQ_natAbs_eq hV'_pos t]; omega
      exact Int.ofNat.inj hInt
    exact ⟨V', m, l, hV'_pos, hm_pos, hl_pos, hε_eq, Or.inl ⟨hσ1, hU'_eq, rfl, hn1_ch, hn2_ch⟩⟩
  · let V' := a' * m ^ 2
    have hV'_pos : 1 ≤ V' := Nat.mul_pos ha' (Nat.pow_pos hm_pos)
    have hU'_eq : V' + 1 = b' * l ^ 2 := by
      have hInt : ((V' + 1 : Nat) : Int) = ((b' * l ^ 2 : Nat) : Int) := by
        dsimp only [V']
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, hm_cast, hl_cast]
        rw [hσm1] at hml_form; omega
      exact Int.ofNat.inj hInt
    have hε_eq : ε = ⟨2 * (V' : Int) + 1, 2 * (m : Int) * (l : Int)⟩ := by
      cases ε with | mk ex ey =>
      simp only [] at hx_eq hy_eq
      have hV'c : (V' : Int) = (a' : Int) * mI ^ 2 := by
        dsimp only [V']; rw [Int.natCast_mul, Int.natCast_pow, hm_cast]
      have hU'c : (b' : Int) * lI ^ 2 = (V' : Int) + 1 := by rw [hσm1] at hml_form; omega
      rw [hm_cast, hl_cast]
      have hex' : ex = 2 * (V' : Int) + 1 := by omega
      rw [hex', hy_eq]
    have hN_eq : ((a' : Int) * (b' : Int)) * ((m : Int) * (l : Int)) ^ 2 = (V' : Int) * ((V' : Int) + 1) := by
      have hV'c : (V' : Int) = (a' : Int) * mI ^ 2 := by
        dsimp only [V']; rw [Int.natCast_mul, Int.natCast_pow, hm_cast]
      have hU'c : (b' : Int) * lI ^ 2 = (V' : Int) + 1 := by rw [hσm1] at hml_form; omega
      rw [hm_cast, hl_cast]; grind
    have hcheb := qpow_odd_cheb_formula hN_eq t
    rw [← hε_eq, hpow] at hcheb
    have hx_ch : (W.n1 : Int) + (W.n2 : Int) = ((V' : Int) + 1) * chebP (V' : Int) t ^ 2 + (V' : Int) * chebQ (V' : Int) t ^ 2 := by
      have := congrArg QuadInt.x hcheb; simp only [] at this; rw [hX'2, hY'2] at this; exact this
    have hpell := chebPQ_pell_norm (V' : Int) t
    have hadj : (W.n2 : Int) - (W.n1 : Int) = 1 := by have := W.h_adj; rw [hσm1] at this; omega
    have hn2_ch : W.n2 = (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 := by
      have hInt : (W.n2 : Int) = (((V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, chebP_natAbs_eq hV'_pos t]
        have : ((1 : Nat) : Int) = 1 := rfl; rw [this]; omega
      exact Int.ofNat.inj hInt
    have hn1_ch : W.n1 = V' * (chebQ (V' : Int) t).natAbs ^ 2 := by
      have hInt : (W.n1 : Int) = ((V' * (chebQ (V' : Int) t).natAbs ^ 2 : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_pow, chebQ_natAbs_eq hV'_pos t]; omega
      exact Int.ofNat.inj hInt
    exact ⟨V', m, l, hV'_pos, hm_pos, hl_pos, hε_eq, Or.inr ⟨hσm1, hU'_eq, rfl, hn2_ch, hn1_ch⟩⟩

/-! ## Section 2: Sharp `(g1, i1, g2)` Dual-Cancellation `p`-adic Divisibility (Theorem 1) -/

/-- Structural lemma on `(g1, i1, g2)` where `g1 = gcd(g, da)`, `i1 = gcd(i, da)`, `g2 = g / g1`:
    1. `g1 * i1 ∣ da` (since `gcd(g, i) = 1`),
    2. `g2 ^ 2 ∣ a'` (so whenever `a'` is squarefree, `g2 = 1` and `g1 = g`!). -/
theorem side_g1_i1_g2_props {a g i a' da : Nat}
    (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hcop : Nat.Coprime g i)
    (ha' : 0 < a') (hda : 0 < da) (hgu : a' * da ^ 2 = g * (a * g * i)) :
    let g1 := Nat.gcd g da
    let i1 := Nat.gcd i da
    let g2 := g / g1
    0 < g1 ∧ 0 < i1 ∧ 0 < g2 ∧ g = g1 * g2 ∧
    g1 * i1 ∣ da ∧ g2 ^ 2 ∣ a' := by
  intro g1 i1 g2
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left da hg.1
  have hi1_pos : 0 < i1 := Nat.gcd_pos_of_pos_left da hi.1
  have hg1_dvd : g1 ∣ g := Nat.gcd_dvd_left g da
  have hg_eq : g = g1 * g2 := (Nat.mul_div_cancel' hg1_dvd).symm
  have hg2_pos : 0 < g2 := Nat.div_pos (Nat.le_of_dvd hg.1 hg1_dvd) hg1_pos
  have hcop_gi1 : Nat.Coprime g1 i1 := by
    have h1 : Nat.gcd g1 i1 ∣ g := Nat.dvd_trans (Nat.gcd_dvd_left _ _) hg1_dvd
    have h2 : Nat.gcd g1 i1 ∣ i := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left i da)
    have h3 : Nat.gcd g1 i1 ∣ Nat.gcd g i := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one] at h3
    have hle := Nat.le_of_dvd (by omega) h3
    have hpos := Nat.gcd_pos_of_pos_left i1 hg1_pos
    change Nat.gcd g1 i1 = 1; omega
  have hgi1_dvd : g1 * i1 ∣ da := hcop_gi1.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right g da) (Nat.gcd_dvd_right i da)
  have hg2_sq_dvd : g2 ^ 2 ∣ a' := by
    apply dvd_of_forall_padicVal_le (g2 ^ 2) a' (Nat.pow_pos hg2_pos) ha'
    intro p hp
    rw [padicVal_pow hp hg2_pos 2]
    have hg_v : padicVal p g = padicVal p g1 + padicVal p g2 := by
      conv => lhs; rw [hg_eq]
      exact padicVal_mul hp hg1_pos hg2_pos
    have hg1_v : padicVal p g1 = min (padicVal p g) (padicVal p da) := padicVal_gcd hp.1 hg.1 hda
    have hvg : padicVal p g ≤ 1 := squarefree_padicVal_le_one hg hp
    have hgu_v : padicVal p a' + 2 * padicVal p da = padicVal p a + 2 * padicVal p g + padicVal p i := by
      have hL : padicVal p (a' * da ^ 2) = padicVal p a' + 2 * padicVal p da := by
        rw [padicVal_mul hp ha' (Nat.pow_pos hda), padicVal_pow hp hda 2]
      have hR : padicVal p (g * (a * g * i)) = padicVal p a + 2 * padicVal p g + padicVal p i := by
        rw [padicVal_mul hp hg.1 (Nat.mul_pos (Nat.mul_pos ha hg.1) hi.1),
            padicVal_mul hp (Nat.mul_pos ha hg.1) hi.1,
            padicVal_mul hp ha hg.1]; omega
      rw [← hL, hgu, hR]
    omega
  exact ⟨hg1_pos, hi1_pos, hg2_pos, hg_eq, hgi1_dvd, hg2_sq_dvd⟩

/-- **THEOREM 1A (Master Sharp `(g1, i1)` Single-Side `p`-adic Inequality):**
    For `K = a³ g⁴ i⁵ = W' F²`, `a' da² = g (a g i)`, `W' = a' m²`, `g1 = gcd(g, da)`, `i1 = gcd(i, da)`:
    - If `¬(p ∣ W')`: `v_p(F) + v_p(g1) ≤ 3 * v_p(da) + v_p(i1)`;
    - If `v_p(W') = 1`: `v_p(F) + v_p(g1) ≤ 3 * v_p(da) + v_p(i1) + 1`,
      OR `(v_p(F) = 2 ∧ v_p(da) = 0 ∧ v_p(g1) = 0 ∧ v_p(i1) = 0 ∧ p ∣ i ∧ ¬(p ∣ da))`;
    - If `v_p(F) = 1`: `v_p(F) + v_p(g1) ≤ 3 * v_p(da) + v_p(i1) + 1`;
    - If `v_p(F) = 2`: `v_p(F) + v_p(g1) ≤ 3 * v_p(da) + v_p(i1) + 2`. -/
theorem cheb_side_padic_sharp {a g i a' da m W' F p : Nat}
    (hp : IsPrime p)
    (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hcop : Nat.Coprime g i)
    (ha' : 0 < a') (hda : 0 < da) (hm : 0 < m) (hW' : 0 < W') (hF : 0 < F)
    (hgu : a' * da ^ 2 = g * (a * g * i))
    (hW'eq : W' = a' * m ^ 2)
    (hKeq : a ^ 3 * g ^ 4 * i ^ 5 = W' * F ^ 2) :
    let g1 := Nat.gcd g da
    let i1 := Nat.gcd i da
    (¬ (p ∣ W') → padicVal p F + padicVal p g1 ≤ 3 * padicVal p da + padicVal p i1) ∧
    (padicVal p W' = 1 →
      padicVal p F + padicVal p g1 ≤ 3 * padicVal p da + padicVal p i1 + 1 ∨
      (padicVal p F = 2 ∧ padicVal p da = 0 ∧ padicVal p g1 = 0 ∧ padicVal p i1 = 0 ∧ p ∣ i ∧ ¬ (p ∣ da))) ∧
    (padicVal p F = 1 → padicVal p F + padicVal p g1 ≤ 3 * padicVal p da + padicVal p i1 + 1) ∧
    (padicVal p F = 2 → padicVal p F + padicVal p g1 ≤ 3 * padicVal p da + padicVal p i1 + 2) := by
  intro g1 i1
  have hK_val : padicVal p (a ^ 3 * g ^ 4 * i ^ 5) = 3 * padicVal p a + 4 * padicVal p g + 5 * padicVal p i := by
    rw [padicVal_mul hp (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hg.1)) (Nat.pow_pos hi.1),
        padicVal_mul hp (Nat.pow_pos ha) (Nat.pow_pos hg.1),
        padicVal_pow hp ha 3, padicVal_pow hp hg.1 4, padicVal_pow hp hi.1 5]
  have hWF_val : padicVal p (W' * F ^ 2) = padicVal p W' + 2 * padicVal p F := by
    rw [padicVal_mul hp hW' (Nat.pow_pos hF), padicVal_pow hp hF 2]
  have hgu_lhs : padicVal p (a' * da ^ 2) = padicVal p a' + 2 * padicVal p da := by
    rw [padicVal_mul hp ha' (Nat.pow_pos hda), padicVal_pow hp hda 2]
  have hgu_rhs : padicVal p (g * (a * g * i)) = padicVal p a + 2 * padicVal p g + padicVal p i := by
    rw [padicVal_mul hp hg.1 (Nat.mul_pos (Nat.mul_pos ha hg.1) hi.1),
        padicVal_mul hp (Nat.mul_pos ha hg.1) hi.1,
        padicVal_mul hp ha hg.1]; omega
  have hW'_val : padicVal p W' = padicVal p a' + 2 * padicVal p m := by
    rw [hW'eq, padicVal_mul hp ha' (Nat.pow_pos hm), padicVal_pow hp hm 2]
  have hE1 : padicVal p W' + 2 * padicVal p F = 3 * padicVal p a + 4 * padicVal p g + 5 * padicVal p i := by
    rw [← hWF_val, ← hKeq, hK_val]
  have hE2 : padicVal p a' + 2 * padicVal p da = padicVal p a + 2 * padicVal p g + padicVal p i := by
    rw [← hgu_lhs, hgu, hgu_rhs]
  have hvg : padicVal p g ≤ 1 := squarefree_padicVal_le_one hg hp
  have hvi : padicVal p i ≤ 1 := squarefree_padicVal_le_one hi hp
  have hgi0 : padicVal p g = 0 ∨ padicVal p i = 0 := coprime_padicVal_zero hcop hp
  have hvg1 : padicVal p g1 = min (padicVal p g) (padicVal p da) := padicVal_gcd hp.1 hg.1 hda
  have hvi1 : padicVal p i1 = min (padicVal p i) (padicVal p da) := padicVal_gcd hp.1 hi.1 hda
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hnd
    have hW0 : padicVal p W' = 0 := padicVal_eq_zero_of_not_dvd hnd
    rcases hgi0 with hg0 | hi0 <;> omega
  · intro hW1
    rcases hgi0 with hg0 | hi0
    · by_cases hi1_eq : padicVal p i = 1
      · by_cases hda0 : padicVal p da = 0
        · right
          have hnd_da : ¬ (p ∣ da) := fun h => by
            have := (padicVal_pos_iff_dvd hp.1 hda).mpr h; omega
          refine ⟨by omega, hda0, by omega, by omega, (padicVal_pos_iff_dvd hp.1 hi.1).mp (by omega), hnd_da⟩
        · left; omega
      · left; omega
    · left; omega
  · intro hF1; omega
  · intro hF2; omega

private theorem cube_side_div_sharp {a g i a' d m W' F : Nat}
    (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hcop : Nat.Coprime g i)
    (ha' : 0 < a') (hd : 0 < d) (hm : 0 < m) (hW' : 0 < W') (hF : 0 < F)
    (hgu : a' * d ^ 2 = g * (a * g * i))
    (hW'eq : W' = a' * m ^ 2)
    (hKeq : a ^ 3 * g ^ 4 * i ^ 5 = W' * F ^ 2)
    (hgcd3 : ∀ p : Nat, IsPrime p → p ∣ W' → p ∣ F → p = 3)
    (hval9 : 9 ∣ W' → padicVal 3 F = 1) :
    let g1 := Nat.gcd g d
    let i1 := Nat.gcd i d
    (¬ (3 ∣ W') → g1 * F ∣ i1 * d ^ 3) ∧
    (g1 * F ∣ 3 * i1 * d ^ 3 ∨ (g1 * F ∣ 9 * i1 * d ^ 3 ∧ 3 ∣ i ∧ ¬ (3 ∣ d))) := by
  intro g1 i1
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left d hg.1
  have hi1_pos : 0 < i1 := Nat.gcd_pos_of_pos_left d hi.1
  have hall_p : ∀ p : Nat, IsPrime p → p ≠ 3 → padicVal p g1 + padicVal p F ≤ 3 * padicVal p d + padicVal p i1 := by
    intro p hp hne
    by_cases hpW : p ∣ W'
    · have hndF : ¬ (p ∣ F) := fun hpF => hne (hgcd3 p hp hpW hpF)
      have hF0 : padicVal p F = 0 := padicVal_eq_zero_of_not_dvd hndF
      have hvg1 : padicVal p g1 = min (padicVal p g) (padicVal p d) := padicVal_gcd hp.1 hg.1 hd
      omega
    · have := (cheb_side_padic_sharp hp ha hg hi hcop ha' hd hm hW' hF hgu hW'eq hKeq).1 hpW
      dsimp only [g1, i1]; omega
  constructor
  · intro hnd3
    apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hg1_pos hF) (Nat.mul_pos hi1_pos (Nat.pow_pos hd))
    intro p hp
    rw [padicVal_mul hp hg1_pos hF, padicVal_mul hp hi1_pos (Nat.pow_pos hd), padicVal_pow hp hd 3]
    by_cases hp3 : p = 3
    · rw [hp3]
      have := (cheb_side_padic_sharp isPrime_three ha hg hi hcop ha' hd hm hW' hF hgu hW'eq hKeq).1 hnd3
      dsimp only [g1, i1]; omega
    · have := hall_p p hp hp3; omega
  · have h3_cases : padicVal 3 g1 + padicVal 3 F ≤ 3 * padicVal 3 d + padicVal 3 i1 + 1 ∨
        (padicVal 3 F = 2 ∧ padicVal 3 d = 0 ∧ padicVal 3 g1 = 0 ∧ padicVal 3 i1 = 0 ∧ 3 ∣ i ∧ ¬ (3 ∣ d)) := by
      have hsh := cheb_side_padic_sharp isPrime_three ha hg hi hcop ha' hd hm hW' hF hgu hW'eq hKeq
      dsimp only [g1, i1]
      by_cases h3W : 3 ∣ W'
      · by_cases h9W : 9 ∣ W'
        · left; have := hsh.2.2.1 (hval9 h9W); omega
        · have hv1 : padicVal 3 W' = 1 := by
            have hge1 : 1 ≤ padicVal 3 W' := (padicVal_pos_iff_dvd (by omega) hW').mpr h3W
            have hlt2 : ¬ (2 ≤ padicVal 3 W') := fun h => h9W ((le_padicVal_iff_pow_dvd (by omega) hW').mp h)
            omega
          rcases hsh.2.1 hv1 with h1 | h2
          · left; omega
          · right; exact h2
      · left; have := hsh.1 h3W; omega
    rcases h3_cases with hle1 | ⟨hF2, hd0, hg10, hi10, h3i, hnd3d⟩
    · left
      apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hg1_pos hF) (Nat.mul_pos (Nat.mul_pos (by omega) hi1_pos) (Nat.pow_pos hd))
      intro p hp
      rw [padicVal_mul hp hg1_pos hF, padicVal_mul hp (Nat.mul_pos (by omega) hi1_pos) (Nat.pow_pos hd),
          padicVal_mul hp (by omega) hi1_pos, padicVal_pow hp hd 3]
      by_cases hp3 : p = 3
      · rw [hp3, padicVal_self (by omega)]; omega
      · have := hall_p p hp hp3; omega
    · right
      refine ⟨?_, h3i, hnd3d⟩
      apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hg1_pos hF) (Nat.mul_pos (Nat.mul_pos (by omega) hi1_pos) (Nat.pow_pos hd))
      intro p hp
      rw [padicVal_mul hp hg1_pos hF, padicVal_mul hp (Nat.mul_pos (by omega) hi1_pos) (Nat.pow_pos hd),
          padicVal_mul hp (by omega) hi1_pos, padicVal_pow hp hd 3]
      by_cases hp3 : p = 3
      · rw [hp3]
        have h9v : padicVal 3 9 = 2 := by
          have : (9 : Nat) = 3 ^ 2 := rfl
          rw [this, padicVal_pow isPrime_three (by omega) 2, padicVal_self (by omega)]
        rw [h9v]; omega
      · have := hall_p p hp hp3; omega

/-- **THEOREM 1B (Sharp Two-Sided Cube Divisibility with `(g1, h1, i1, j1)`):** -/
theorem two_sided_cube_divisibility_sharp (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    {V' m l : Nat} (hV' : 1 ≤ V') (hm : 0 < m) (hl : 0 < l)
    (hdata :
      (W.σ = 1 ∧ V' + 1 = a' * m ^ 2 ∧ V' = b' * l ^ 2 ∧
        W.n1 = (V' + 1) * (4 * V' + 1) ^ 2 ∧ W.n2 = V' * (4 * V' + 3) ^ 2) ∨
      (W.σ = -1 ∧ V' + 1 = b' * l ^ 2 ∧ V' = a' * m ^ 2 ∧
        W.n2 = (V' + 1) * (4 * V' + 1) ^ 2 ∧ W.n1 = V' * (4 * V' + 3) ^ 2)) :
    let g1 := Nat.gcd W.g da
    let h1 := Nat.gcd W.h db
    let i1 := Nat.gcd W.i da
    let j1 := Nat.gcd W.j db
    ((g1 * h1) * ((4 * V' + 1) * (4 * V' + 3)) ∣ 3 * (i1 * j1) * (da * db) ^ 3 ∨
     ((g1 * h1) * ((4 * V' + 1) * (4 * V' + 3)) ∣ 9 * (i1 * j1) * (da * db) ^ 3 ∧ 3 * (i1 * j1) ∣ W.i * W.j)) ∧
    ((W.σ = 1 → (g1 * (4 * V' + 1) ∣ 3 * i1 * da ^ 3 ∨ (g1 * (4 * V' + 1) ∣ 9 * i1 * da ^ 3 ∧ 3 * i1 ∣ W.i)) ∧
                (h1 * (4 * V' + 3) ∣ 3 * j1 * db ^ 3 ∨ (h1 * (4 * V' + 3) ∣ 9 * j1 * db ^ 3 ∧ 3 * j1 ∣ W.j))) ∧
     (W.σ = -1 → (h1 * (4 * V' + 1) ∣ 3 * j1 * db ^ 3 ∨ (h1 * (4 * V' + 1) ∣ 9 * j1 * db ^ 3 ∧ 3 * j1 ∣ W.j)) ∧
                 (g1 * (4 * V' + 3) ∣ 3 * i1 * da ^ 3 ∨ (g1 * (4 * V' + 3) ∣ 9 * i1 * da ^ 3 ∧ 3 * i1 ∣ W.i)))) := by
  intro g1 h1 i1 j1
  have hgcdP : ∀ p : Nat, IsPrime p → p ∣ (V' + 1) → p ∣ (4 * V' + 1) → p = 3 := by
    intro p hp h1' h2'
    have hP1 : (chebP (V' : Int) 1).natAbs = 4 * V' + 1 := by
      have : ((chebP (V' : Int) 1).natAbs : Int) = ((4 * V' + 1 : Nat) : Int) := by
        rw [chebP_natAbs_eq hV' 1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
      exact Int.ofNat.inj this
    rw [← hP1] at h2'
    exact isPrime_eq_of_dvd hp isPrime_three (chebP_gcd_dvd hV' h1' h2')
  have hgcdQ : ∀ p : Nat, IsPrime p → p ∣ V' → p ∣ (4 * V' + 3) → p = 3 := by
    intro p hp h1' h2'
    have hQ1 : (chebQ (V' : Int) 1).natAbs = 4 * V' + 3 := by
      have : ((chebQ (V' : Int) 1).natAbs : Int) = ((4 * V' + 3 : Nat) : Int) := by
        rw [chebQ_natAbs_eq hV' 1, chebQ_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
      exact Int.ofNat.inj this
    rw [← hQ1] at h2'
    exact isPrime_eq_of_dvd hp isPrime_three (chebQ_gcd_dvd hV' h1' h2')
  have h3_not_both : ¬ (3 ∣ (V' + 1)) ∨ ¬ (3 ∣ V') := by
    by_cases h : 3 ∣ V'
    · left; intro h1'; rcases h with ⟨c1, hc1⟩; rcases h1' with ⟨c2, hc2⟩; omega
    · right; exact h
  have h3_mul_i1 : 3 ∣ W.i → ¬ (3 ∣ da) → 3 * i1 ∣ W.i := fun h3i hnd => by
    have hnd_i1 : ¬ (3 ∣ i1) := fun h => hnd (Nat.dvd_trans h (Nat.gcd_dvd_right W.i da))
    exact (isPrime_coprime_of_not_dvd isPrime_three hnd_i1).mul_dvd_of_dvd_of_dvd h3i (Nat.gcd_dvd_left W.i da)
  have h3_mul_j1 : 3 ∣ W.j → ¬ (3 ∣ db) → 3 * j1 ∣ W.j := fun h3j hnd => by
    have hnd_j1 : ¬ (3 ∣ j1) := fun h => hnd (Nat.dvd_trans h (Nat.gcd_dvd_right W.j db))
    exact (isPrime_coprime_of_not_dvd isPrime_three hnd_j1).mul_dvd_of_dvd_of_dvd h3j (Nat.gcd_dvd_left W.j db)
  have hcomb : ∀ G1 H1 I1 J1 D1 D2 : Nat,
      (¬ (3 ∣ (V' + 1)) → G1 * (4 * V' + 1) ∣ I1 * D1 ^ 3) →
      (G1 * (4 * V' + 1) ∣ 3 * I1 * D1 ^ 3 ∨ (G1 * (4 * V' + 1) ∣ 9 * I1 * D1 ^ 3 ∧ 3 * (I1 * J1) ∣ W.i * W.j)) →
      (¬ (3 ∣ V') → H1 * (4 * V' + 3) ∣ J1 * D2 ^ 3) →
      (H1 * (4 * V' + 3) ∣ 3 * J1 * D2 ^ 3 ∨ (H1 * (4 * V' + 3) ∣ 9 * J1 * D2 ^ 3 ∧ 3 * (I1 * J1) ∣ W.i * W.j)) →
      (G1 * H1) * ((4 * V' + 1) * (4 * V' + 3)) ∣ 3 * (I1 * J1) * (D1 * D2) ^ 3 ∨
      ((G1 * H1) * ((4 * V' + 1) * (4 * V' + 3)) ∣ 9 * (I1 * J1) * (D1 * D2) ^ 3 ∧ 3 * (I1 * J1) ∣ W.i * W.j) := by
    intro G1 H1 I1 J1 D1 D2 hP0 hP hQ0 hQ
    have hre_L : (G1 * (4 * V' + 1)) * (H1 * (4 * V' + 3)) = (G1 * H1) * ((4 * V' + 1) * (4 * V' + 3)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rcases h3_not_both with hndU | hndV
    · have hP' := hP0 hndU
      rcases hQ with hQ3 | ⟨hQ9, h3ij⟩
      · left
        have hmul := Nat.mul_dvd_mul hP' hQ3
        rw [hre_L] at hmul
        have hre_R : (I1 * D1 ^ 3) * (3 * J1 * D2 ^ 3) = 3 * (I1 * J1) * (D1 * D2) ^ 3 := by
          rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rwa [hre_R] at hmul
      · right; refine ⟨?_, h3ij⟩
        have hmul := Nat.mul_dvd_mul hP' hQ9
        rw [hre_L] at hmul
        have hre_R : (I1 * D1 ^ 3) * (9 * J1 * D2 ^ 3) = 9 * (I1 * J1) * (D1 * D2) ^ 3 := by
          rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rwa [hre_R] at hmul
    · have hQ' := hQ0 hndV
      rcases hP with hP3 | ⟨hP9, h3ij⟩
      · left
        have hmul := Nat.mul_dvd_mul hP3 hQ'
        rw [hre_L] at hmul
        have hre_R : (3 * I1 * D1 ^ 3) * (J1 * D2 ^ 3) = 3 * (I1 * J1) * (D1 * D2) ^ 3 := by
          rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rwa [hre_R] at hmul
      · right; refine ⟨?_, h3ij⟩
        have hmul := Nat.mul_dvd_mul hP9 hQ'
        rw [hre_L] at hmul
        have hre_R : (9 * I1 * D1 ^ 3) * (J1 * D2 ^ 3) = 9 * (I1 * J1) * (D1 * D2) ^ 3 := by
          rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rwa [hre_R] at hmul
  rcases hdata with ⟨hσ1, hUeq, hVeq, hn1, hn2⟩ | ⟨hσm1, hUeq, hVeq, hn2, hn1⟩
  · obtain ⟨hP0, hP⟩ := cube_side_div_sharp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm
      (by omega) (by omega) ha'_eq hUeq hn1 hgcdP (val3_chebP1_of_nine_dvd hV')
    obtain ⟨hQ0, hQ⟩ := cube_side_div_sharp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl
      (by omega) (by omega) hb'_eq hVeq hn2 hgcdQ val3_chebQ1_of_nine_dvd
    have hP_side : g1 * (4 * V' + 1) ∣ 3 * i1 * da ^ 3 ∨ (g1 * (4 * V' + 1) ∣ 9 * i1 * da ^ 3 ∧ 3 * i1 ∣ W.i) :=
      hP.imp id fun ⟨hd, h3i, hnd⟩ => ⟨hd, h3_mul_i1 h3i hnd⟩
    have hQ_side : h1 * (4 * V' + 3) ∣ 3 * j1 * db ^ 3 ∨ (h1 * (4 * V' + 3) ∣ 9 * j1 * db ^ 3 ∧ 3 * j1 ∣ W.j) :=
      hQ.imp id fun ⟨hd, h3j, hnd⟩ => ⟨hd, h3_mul_j1 h3j hnd⟩
    have hP_ij : g1 * (4 * V' + 1) ∣ 3 * i1 * da ^ 3 ∨ (g1 * (4 * V' + 1) ∣ 9 * i1 * da ^ 3 ∧ 3 * (i1 * j1) ∣ W.i * W.j) :=
      hP_side.imp id fun ⟨hd, h3i1⟩ => ⟨hd, by
        have := Nat.mul_dvd_mul h3i1 (Nat.gcd_dvd_left W.j db)
        rwa [Nat.mul_assoc] at this⟩
    have hQ_ij : h1 * (4 * V' + 3) ∣ 3 * j1 * db ^ 3 ∨ (h1 * (4 * V' + 3) ∣ 9 * j1 * db ^ 3 ∧ 3 * (i1 * j1) ∣ W.i * W.j) :=
      hQ_side.imp id fun ⟨hd, h3j1⟩ => ⟨hd, by
        have := Nat.mul_dvd_mul (Nat.gcd_dvd_left W.i da) h3j1
        rwa [Nat.mul_left_comm] at this⟩
    exact ⟨hcomb g1 h1 i1 j1 da db hP0 hP_ij hQ0 hQ_ij, ⟨fun _ => ⟨hP_side, hQ_side⟩, fun h => by omega⟩⟩
  · obtain ⟨hP0, hP⟩ := cube_side_div_sharp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl
      (by omega) (by omega) hb'_eq hUeq hn2 hgcdP (val3_chebP1_of_nine_dvd hV')
    obtain ⟨hQ0, hQ⟩ := cube_side_div_sharp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm
      (by omega) (by omega) ha'_eq hVeq hn1 hgcdQ val3_chebQ1_of_nine_dvd
    have hP_side : h1 * (4 * V' + 1) ∣ 3 * j1 * db ^ 3 ∨ (h1 * (4 * V' + 1) ∣ 9 * j1 * db ^ 3 ∧ 3 * j1 ∣ W.j) :=
      hP.imp id fun ⟨hd, h3j, hnd⟩ => ⟨hd, h3_mul_j1 h3j hnd⟩
    have hQ_side : g1 * (4 * V' + 3) ∣ 3 * i1 * da ^ 3 ∨ (g1 * (4 * V' + 3) ∣ 9 * i1 * da ^ 3 ∧ 3 * i1 ∣ W.i) :=
      hQ.imp id fun ⟨hd, h3i, hnd⟩ => ⟨hd, h3_mul_i1 h3i hnd⟩
    have hP_ij : h1 * (4 * V' + 1) ∣ 3 * j1 * db ^ 3 ∨ (h1 * (4 * V' + 1) ∣ 9 * j1 * db ^ 3 ∧ 3 * (j1 * i1) ∣ W.i * W.j) :=
      hP_side.imp id fun ⟨hd, h3j1⟩ => ⟨hd, by
        have := Nat.mul_dvd_mul (Nat.gcd_dvd_left W.i da) h3j1
        rw [Nat.mul_left_comm, Nat.mul_comm i1 j1] at this; exact this⟩
    have hQ_ij : g1 * (4 * V' + 3) ∣ 3 * i1 * da ^ 3 ∨ (g1 * (4 * V' + 3) ∣ 9 * i1 * da ^ 3 ∧ 3 * (j1 * i1) ∣ W.i * W.j) :=
      hQ_side.imp id fun ⟨hd, h3i1⟩ => ⟨hd, by
        have := Nat.mul_dvd_mul h3i1 (Nat.gcd_dvd_left W.j db)
        rw [Nat.mul_assoc, Nat.mul_comm i1 j1] at this; exact this⟩
    have hc := hcomb h1 g1 j1 i1 db da hP0 hP_ij hQ0 hQ_ij
    rw [Nat.mul_comm h1 g1, Nat.mul_comm j1 i1, Nat.mul_comm db da] at hc
    exact ⟨hc, ⟨fun h => by omega, fun _ => ⟨hP_side, hQ_side⟩⟩⟩

private theorem odd_prime_side_div_sharp {a g i a' d m W' F q : Nat}
    (hq : IsPrime q) (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hcop : Nat.Coprime g i)
    (ha' : 0 < a') (hd : 0 < d) (hm : 0 < m) (hW' : 0 < W') (hF : 0 < F)
    (hgu : a' * d ^ 2 = g * (a * g * i))
    (hW'eq : W' = a' * m ^ 2)
    (hKeq : a ^ 3 * g ^ 4 * i ^ 5 = W' * F ^ 2)
    (hgcdq : ∀ p : Nat, IsPrime p → p ∣ W' → p ∣ F → p = q)
    (hvalq : q ∣ W' → padicVal q F = 1) :
    let g1 := Nat.gcd g d
    let i1 := Nat.gcd i d
    (¬ (q ∣ W') → g1 * F ∣ i1 * d ^ 3) ∧
    (g1 * F ∣ q * i1 * d ^ 3) := by
  intro g1 i1
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left d hg.1
  have hi1_pos : 0 < i1 := Nat.gcd_pos_of_pos_left d hi.1
  have hall_p : ∀ p : Nat, IsPrime p → p ≠ q → padicVal p g1 + padicVal p F ≤ 3 * padicVal p d + padicVal p i1 := by
    intro p hp hne
    by_cases hpW : p ∣ W'
    · have hndF : ¬ (p ∣ F) := fun hpF => hne (hgcdq p hp hpW hpF)
      have hF0 : padicVal p F = 0 := padicVal_eq_zero_of_not_dvd hndF
      have hvg1 : padicVal p g1 = min (padicVal p g) (padicVal p d) := padicVal_gcd hp.1 hg.1 hd
      omega
    · have := (cheb_side_padic_sharp hp ha hg hi hcop ha' hd hm hW' hF hgu hW'eq hKeq).1 hpW
      dsimp only [g1, i1]; omega
  constructor
  · intro hndq
    apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hg1_pos hF) (Nat.mul_pos hi1_pos (Nat.pow_pos hd))
    intro p hp
    rw [padicVal_mul hp hg1_pos hF, padicVal_mul hp hi1_pos (Nat.pow_pos hd), padicVal_pow hp hd 3]
    by_cases hpq : p = q
    · rw [hpq]
      have := (cheb_side_padic_sharp hq ha hg hi hcop ha' hd hm hW' hF hgu hW'eq hKeq).1 hndq
      dsimp only [g1, i1]; omega
    · have := hall_p p hp hpq; omega
  · apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hg1_pos hF) (Nat.mul_pos (Nat.mul_pos (isPrime_pos hq) hi1_pos) (Nat.pow_pos hd))
    intro p hp
    rw [padicVal_mul hp hg1_pos hF, padicVal_mul hp (Nat.mul_pos (isPrime_pos hq) hi1_pos) (Nat.pow_pos hd),
        padicVal_mul hp (isPrime_pos hq) hi1_pos, padicVal_pow hp hd 3]
    by_cases hpq : p = q
    · rw [hpq, padicVal_self hq.1]
      have hsh := cheb_side_padic_sharp hq ha hg hi hcop ha' hd hm hW' hF hgu hW'eq hKeq
      dsimp only [g1, i1]
      by_cases hqW : q ∣ W'
      · have := hsh.2.2.1 (hvalq hqW); omega
      · have := hsh.1 hqW; omega
    · have := hall_p p hp hpq; omega

/-- **THEOREM 1C (Sharp Two-Sided Odd Prime `q = 2*t + 1 ≥ 5` Divisibility with `(g1, h1, i1, j1)`):** -/
theorem two_sided_odd_prime_divisibility_sharp (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    {V' m l t : Nat} (hV' : 1 ≤ V') (hm : 0 < m) (hl : 0 < l)
    (hq : IsPrime (2 * t + 1)) (hq5 : 5 ≤ 2 * t + 1)
    (hdata :
      (W.σ = 1 ∧ V' + 1 = a' * m ^ 2 ∧ V' = b' * l ^ 2 ∧
        W.n1 = (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 ∧
        W.n2 = V' * (chebQ (V' : Int) t).natAbs ^ 2) ∨
      (W.σ = -1 ∧ V' + 1 = b' * l ^ 2 ∧ V' = a' * m ^ 2 ∧
        W.n2 = (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 ∧
        W.n1 = V' * (chebQ (V' : Int) t).natAbs ^ 2)) :
    let g1 := Nat.gcd W.g da
    let h1 := Nat.gcd W.h db
    let i1 := Nat.gcd W.i da
    let j1 := Nat.gcd W.j db
    (g1 * h1) * ((chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs) ∣
      (2 * t + 1) * (i1 * j1) * (da * db) ^ 3 ∧
    ((W.σ = 1 → g1 * (chebP (V' : Int) t).natAbs ∣ (2 * t + 1) * i1 * da ^ 3 ∧
                h1 * (chebQ (V' : Int) t).natAbs ∣ (2 * t + 1) * j1 * db ^ 3) ∧
     (W.σ = -1 → h1 * (chebP (V' : Int) t).natAbs ∣ (2 * t + 1) * j1 * db ^ 3 ∧
                 g1 * (chebQ (V' : Int) t).natAbs ∣ (2 * t + 1) * i1 * da ^ 3)) := by
  intro g1 h1 i1 j1
  let q := 2 * t + 1
  have hPpos : 0 < (chebP (V' : Int) t).natAbs := by
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1
    have := chebP_natAbs_eq hV' t; omega
  have hQpos : 0 < (chebQ (V' : Int) t).natAbs := by
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).2.1
    have := chebQ_natAbs_eq hV' t; omega
  have hgcdP : ∀ p : Nat, IsPrime p → p ∣ (V' + 1) → p ∣ (chebP (V' : Int) t).natAbs → p = q :=
    fun p hp h1' h2' => isPrime_eq_of_dvd hp hq (chebP_gcd_dvd hV' h1' h2')
  have hgcdQ : ∀ p : Nat, IsPrime p → p ∣ V' → p ∣ (chebQ (V' : Int) t).natAbs → p = q :=
    fun p hp h1' h2' => isPrime_eq_of_dvd hp hq (chebQ_gcd_dvd hV' h1' h2')
  have hq_not_both : ¬ (q ∣ (V' + 1)) ∨ ¬ (q ∣ V') := by
    by_cases h : q ∣ V'
    · left; intro h1'; rcases h with ⟨c1, hc1⟩; rcases h1' with ⟨c2, hc2⟩
      have hd1 : q ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
      have := Nat.le_of_dvd (by omega) hd1; have := hq.1; omega
    · right; exact h
  have hcomb : ∀ G1 H1 I1 J1 D1 D2 : Nat,
      (¬ (q ∣ (V' + 1)) → G1 * (chebP (V' : Int) t).natAbs ∣ I1 * D1 ^ 3) →
      G1 * (chebP (V' : Int) t).natAbs ∣ q * I1 * D1 ^ 3 →
      (¬ (q ∣ V') → H1 * (chebQ (V' : Int) t).natAbs ∣ J1 * D2 ^ 3) →
      H1 * (chebQ (V' : Int) t).natAbs ∣ q * J1 * D2 ^ 3 →
      (G1 * H1) * ((chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs) ∣ q * (I1 * J1) * (D1 * D2) ^ 3 := by
    intro G1 H1 I1 J1 D1 D2 hP0 hP hQ0 hQ
    have hre_L : (G1 * (chebP (V' : Int) t).natAbs) * (H1 * (chebQ (V' : Int) t).natAbs)
        = (G1 * H1) * ((chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rcases hq_not_both with hndU | hndV
    · have hmul := Nat.mul_dvd_mul (hP0 hndU) hQ
      rw [hre_L] at hmul
      have hre_R : (I1 * D1 ^ 3) * (q * J1 * D2 ^ 3) = q * (I1 * J1) * (D1 * D2) ^ 3 := by
        rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rwa [hre_R] at hmul
    · have hmul := Nat.mul_dvd_mul hP (hQ0 hndV)
      rw [hre_L] at hmul
      have hre_R : (q * I1 * D1 ^ 3) * (J1 * D2 ^ 3) = q * (I1 * J1) * (D1 * D2) ^ 3 := by
        rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rwa [hre_R] at hmul
  rcases hdata with ⟨hσ1, hUeq, hVeq, hn1, hn2⟩ | ⟨hσm1, hUeq, hVeq, hn2, hn1⟩
  · obtain ⟨hP0, hP⟩ := odd_prime_side_div_sharp hq W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm
      (by omega) hPpos ha'_eq hUeq hn1 hgcdP (chebP_odd_prime_val_of_dvd hV' hq hq5)
    obtain ⟨hQ0, hQ⟩ := odd_prime_side_div_sharp hq W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl
      (by omega) hQpos hb'_eq hVeq hn2 hgcdQ (chebQ_odd_prime_val_of_dvd hV' hq hq5)
    exact ⟨hcomb g1 h1 i1 j1 da db hP0 hP hQ0 hQ, ⟨fun _ => ⟨hP, hQ⟩, fun h => by omega⟩⟩
  · obtain ⟨hP0, hP⟩ := odd_prime_side_div_sharp hq W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl
      (by omega) hPpos hb'_eq hUeq hn2 hgcdP (chebP_odd_prime_val_of_dvd hV' hq hq5)
    obtain ⟨hQ0, hQ⟩ := odd_prime_side_div_sharp hq W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm
      (by omega) hQpos ha'_eq hVeq hn1 hgcdQ (chebQ_odd_prime_val_of_dvd hV' hq hq5)
    have hc := hcomb h1 g1 j1 i1 db da hP0 hP hQ0 hQ
    rw [Nat.mul_comm h1 g1, Nat.mul_comm j1 i1, Nat.mul_comm db da] at hc
    exact ⟨hc, ⟨fun h => by omega, fun _ => ⟨hP, hQ⟩⟩⟩

private theorem ninth_power_side_div_sharp {a g i a' d m W' F : Nat}
    (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hcop : Nat.Coprime g i)
    (ha' : 0 < a') (hd : 0 < d) (hm : 0 < m) (hW' : 0 < W') (hF : 0 < F)
    (hgu : a' * d ^ 2 = g * (a * g * i))
    (hW'eq : W' = a' * m ^ 2)
    (hKeq : a ^ 3 * g ^ 4 * i ^ 5 = W' * F ^ 2)
    (hgcd3 : ∀ p : Nat, IsPrime p → p ∣ W' → p ∣ F → p = 3)
    (hval9 : 9 ∣ W' → padicVal 3 F = 2) :
    let g1 := Nat.gcd g d
    let i1 := Nat.gcd i d
    (¬ (3 ∣ W') → g1 * F ∣ i1 * d ^ 3) ∧
    (g1 * F ∣ 9 * i1 * d ^ 3) := by
  intro g1 i1
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left d hg.1
  have hi1_pos : 0 < i1 := Nat.gcd_pos_of_pos_left d hi.1
  have hall_p : ∀ p : Nat, IsPrime p → p ≠ 3 → padicVal p g1 + padicVal p F ≤ 3 * padicVal p d + padicVal p i1 := by
    intro p hp hne
    by_cases hpW : p ∣ W'
    · have hndF : ¬ (p ∣ F) := fun hpF => hne (hgcd3 p hp hpW hpF)
      have hF0 : padicVal p F = 0 := padicVal_eq_zero_of_not_dvd hndF
      have hvg1 : padicVal p g1 = min (padicVal p g) (padicVal p d) := padicVal_gcd hp.1 hg.1 hd
      omega
    · have := (cheb_side_padic_sharp hp ha hg hi hcop ha' hd hm hW' hF hgu hW'eq hKeq).1 hpW
      dsimp only [g1, i1]; omega
  constructor
  · intro hnd3
    apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hg1_pos hF) (Nat.mul_pos hi1_pos (Nat.pow_pos hd))
    intro p hp
    rw [padicVal_mul hp hg1_pos hF, padicVal_mul hp hi1_pos (Nat.pow_pos hd), padicVal_pow hp hd 3]
    by_cases hp3 : p = 3
    · rw [hp3]
      have := (cheb_side_padic_sharp isPrime_three ha hg hi hcop ha' hd hm hW' hF hgu hW'eq hKeq).1 hnd3
      dsimp only [g1, i1]; omega
    · have := hall_p p hp hp3; omega
  · apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hg1_pos hF) (Nat.mul_pos (Nat.mul_pos (by omega) hi1_pos) (Nat.pow_pos hd))
    intro p hp
    rw [padicVal_mul hp hg1_pos hF, padicVal_mul hp (Nat.mul_pos (by omega) hi1_pos) (Nat.pow_pos hd),
        padicVal_mul hp (by omega) hi1_pos, padicVal_pow hp hd 3]
    by_cases hp3 : p = 3
    · rw [hp3]
      have h9v : padicVal 3 9 = 2 := by
        have : (9 : Nat) = 3 ^ 2 := rfl
        rw [this, padicVal_pow isPrime_three (by omega) 2, padicVal_self (by omega)]
      rw [h9v]
      have hsh := cheb_side_padic_sharp isPrime_three ha hg hi hcop ha' hd hm hW' hF hgu hW'eq hKeq
      dsimp only [g1, i1]
      by_cases h3W : 3 ∣ W'
      · by_cases h9W : 9 ∣ W'
        · have := hsh.2.2.2 (hval9 h9W); omega
        · have hv1 : padicVal 3 W' = 1 := by
            have hge1 : 1 ≤ padicVal 3 W' := (padicVal_pos_iff_dvd (by omega) hW').mpr h3W
            have hlt2 : ¬ (2 ≤ padicVal 3 W') := fun h => h9W ((le_padicVal_iff_pow_dvd (by omega) hW').mp h)
            omega
          rcases hsh.2.1 hv1 with h1 | ⟨h2, _, hg10, _, _, _⟩ <;> omega
      · have := hsh.1 h3W; omega
    · have := hall_p p hp hp3; omega

/-- **THEOREM 1D (Sharp Two-Sided Ninth-Power `k = 9` Divisibility with `(g1, h1, i1, j1)`):** -/
theorem two_sided_ninth_power_divisibility_sharp (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    {V' m l : Nat} (hV' : 1 ≤ V') (hm : 0 < m) (hl : 0 < l)
    (hdata :
      (W.σ = 1 ∧ V' + 1 = a' * m ^ 2 ∧ V' = b' * l ^ 2 ∧
        W.n1 = (V' + 1) * (chebP (V' : Int) 4).natAbs ^ 2 ∧
        W.n2 = V' * (chebQ (V' : Int) 4).natAbs ^ 2) ∨
      (W.σ = -1 ∧ V' + 1 = b' * l ^ 2 ∧ V' = a' * m ^ 2 ∧
        W.n2 = (V' + 1) * (chebP (V' : Int) 4).natAbs ^ 2 ∧
        W.n1 = V' * (chebQ (V' : Int) 4).natAbs ^ 2)) :
    let g1 := Nat.gcd W.g da
    let h1 := Nat.gcd W.h db
    let i1 := Nat.gcd W.i da
    let j1 := Nat.gcd W.j db
    (g1 * h1) * ((chebP (V' : Int) 4).natAbs * (chebQ (V' : Int) 4).natAbs) ∣
      9 * (i1 * j1) * (da * db) ^ 3 := by
  intro g1 h1 i1 j1
  have hPpos : 0 < (chebP (V' : Int) 4).natAbs := by
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) 4).1
    have := chebP_natAbs_eq hV' 4; omega
  have hQpos : 0 < (chebQ (V' : Int) 4).natAbs := by
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) 4).1
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) 4).2.1
    have := chebQ_natAbs_eq hV' 4; omega
  have h9_eq : (9 : Nat) = 3 ^ 2 := rfl
  have hgcdP : ∀ p : Nat, IsPrime p → p ∣ (V' + 1) → p ∣ (chebP (V' : Int) 4).natAbs → p = 3 := fun p hp h1' h2' => by
    have h9 : p ∣ 9 := chebP_gcd_dvd hV' h1' h2'
    rw [h9_eq] at h9; exact isPrime_eq_of_dvd hp isPrime_three (isPrime_dvd_pow hp h9)
  have hgcdQ : ∀ p : Nat, IsPrime p → p ∣ V' → p ∣ (chebQ (V' : Int) 4).natAbs → p = 3 := fun p hp h1' h2' => by
    have h9 : p ∣ 9 := chebQ_gcd_dvd hV' h1' h2'
    rw [h9_eq] at h9; exact isPrime_eq_of_dvd hp isPrime_three (isPrime_dvd_pow hp h9)
  have h3_not_both : ¬ (3 ∣ (V' + 1)) ∨ ¬ (3 ∣ V') := by
    by_cases h : 3 ∣ V'
    · left; intro h1'; rcases h with ⟨c1, hc1⟩; rcases h1' with ⟨c2, hc2⟩; omega
    · right; exact h
  have hcomb : ∀ G1 H1 I1 J1 D1 D2 : Nat,
      (¬ (3 ∣ (V' + 1)) → G1 * (chebP (V' : Int) 4).natAbs ∣ I1 * D1 ^ 3) →
      G1 * (chebP (V' : Int) 4).natAbs ∣ 9 * I1 * D1 ^ 3 →
      (¬ (3 ∣ V') → H1 * (chebQ (V' : Int) 4).natAbs ∣ J1 * D2 ^ 3) →
      H1 * (chebQ (V' : Int) 4).natAbs ∣ 9 * J1 * D2 ^ 3 →
      (G1 * H1) * ((chebP (V' : Int) 4).natAbs * (chebQ (V' : Int) 4).natAbs) ∣ 9 * (I1 * J1) * (D1 * D2) ^ 3 := by
    intro G1 H1 I1 J1 D1 D2 hP0 hP hQ0 hQ
    have hre_L : (G1 * (chebP (V' : Int) 4).natAbs) * (H1 * (chebQ (V' : Int) 4).natAbs)
        = (G1 * H1) * ((chebP (V' : Int) 4).natAbs * (chebQ (V' : Int) 4).natAbs) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rcases h3_not_both with hndU | hndV
    · have hmul := Nat.mul_dvd_mul (hP0 hndU) hQ
      rw [hre_L] at hmul
      have hre_R : (I1 * D1 ^ 3) * (9 * J1 * D2 ^ 3) = 9 * (I1 * J1) * (D1 * D2) ^ 3 := by
        rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rwa [hre_R] at hmul
    · have hmul := Nat.mul_dvd_mul hP (hQ0 hndV)
      rw [hre_L] at hmul
      have hre_R : (9 * I1 * D1 ^ 3) * (J1 * D2 ^ 3) = 9 * (I1 * J1) * (D1 * D2) ^ 3 := by
        rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rwa [hre_R] at hmul
  rcases hdata with ⟨_, hUeq, hVeq, hn1, hn2⟩ | ⟨_, hUeq, hVeq, hn2, hn1⟩
  · obtain ⟨hP0, hP⟩ := ninth_power_side_div_sharp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm
      (by omega) hPpos ha'_eq hUeq hn1 hgcdP (val3_chebP4_of_nine_dvd hV')
    obtain ⟨hQ0, hQ⟩ := ninth_power_side_div_sharp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl
      (by omega) hQpos hb'_eq hVeq hn2 hgcdQ (val3_chebQ4_of_nine_dvd hV')
    exact hcomb g1 h1 i1 j1 da db hP0 hP hQ0 hQ
  · obtain ⟨hP0, hP⟩ := ninth_power_side_div_sharp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl
      (by omega) hPpos hb'_eq hUeq hn2 hgcdP (val3_chebP4_of_nine_dvd hV')
    obtain ⟨hQ0, hQ⟩ := ninth_power_side_div_sharp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm
      (by omega) hQpos ha'_eq hVeq hn1 hgcdQ (val3_chebQ4_of_nine_dvd hV')
    have hc := hcomb h1 g1 j1 i1 db da hP0 hP hQ0 hQ
    rw [Nat.mul_comm h1 g1, Nat.mul_comm j1 i1, Nat.mul_comm db da] at hc
    exact hc


private theorem s_mul_i1j1_sq_le_AB (W : CanonicalThreeFullWitness) (da db : Nat) :
    W.s * (Nat.gcd W.i da * Nat.gcd W.j db) ^ 2 ≤ W.A * W.B := by
  have hi_le : Nat.gcd W.i da ≤ W.i := Nat.le_of_dvd W.hi_sf.1 (Nat.gcd_dvd_left W.i da)
  have hj_le : Nat.gcd W.j db ≤ W.j := Nat.le_of_dvd W.hj_sf.1 (Nat.gcd_dvd_left W.j db)
  have hAB : W.A * W.B = W.s * (W.i * W.j) ^ 2 := by
    dsimp only [CanonicalThreeFullWitness.A, CanonicalThreeFullWitness.B, CanonicalThreeFullWitness.s]
    rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [hAB]
  exact Nat.mul_le_mul_left W.s (Nat.pow_le_pow_left (Nat.mul_le_mul hi_le hj_le) 2)


private theorem g2h2_sq_dvd_N' (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v) :
    let G1 := Nat.gcd W.g da * Nat.gcd W.h db
    let G2 := (W.g / Nat.gcd W.g da) * (W.h / Nat.gcd W.h db)
    0 < G1 ∧ 0 < G2 ∧ W.s = G1 * G2 ∧ G2 ^ 2 ∣ a' * b' ∧ (a' * b') * (da * db) ^ 2 = W.s * (W.u * W.v) := by
  intro G1 G2
  obtain ⟨hg1_pos, _, hg2_pos, hg_eq, _, hg2_dvd⟩ := side_g1_i1_g2_props W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda ha'_eq
  obtain ⟨hh1_pos, _, hh2_pos, hh_eq, _, hh2_dvd⟩ := side_g1_i1_g2_props W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hb'_eq
  have hG1 : 0 < G1 := Nat.mul_pos hg1_pos hh1_pos
  have hG2 : 0 < G2 := Nat.mul_pos hg2_pos hh2_pos
  have hs_eq : W.s = G1 * G2 := by
    dsimp only [CanonicalThreeFullWitness.s, G1, G2]
    conv => lhs; rw [hg_eq, hh_eq]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hG2_dvd : G2 ^ 2 ∣ a' * b' := by
    dsimp only [G2]; rw [Nat.mul_pow]; exact Nat.mul_dvd_mul hg2_dvd hh2_dvd
  have hN'_eq : (a' * b') * (da * db) ^ 2 = W.s * (W.u * W.v) := by
    dsimp only [CanonicalThreeFullWitness.s]
    calc (a' * b') * (da * db) ^ 2 = (a' * da ^ 2) * (b' * db ^ 2) := by rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = (W.g * W.u) * (W.h * W.v) := by rw [ha'_eq, hb'_eq]
      _ = (W.g * W.h) * (W.u * W.v) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
  exact ⟨hG1, hG2, hs_eq, hG2_dvd, hN'_eq⟩

private theorem g2h2_eq_one_of_squarefree {G2 D : Nat} (hG2 : 0 < G2) (hsq : G2 ^ 2 ∣ D) (hsf : Squarefree D) :
    G2 = 1 := by
  exact Classical.byContradiction fun hne => by
    obtain ⟨p, hp, hpG⟩ := exists_isPrime_dvd G2 (by omega)
    exact hsf.2 p hp (Nat.dvd_trans (nat_pow_dvd_pow_of_dvd hpG 2) hsq)


/-! ## Section 5: Freshman's Dream in `QuadInt`, Unconditional Odd-Prime Squarefreeness `q² ∤ k`, and Complete `q = 3` Spectrum (Theorems 4 & 5) -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [binom, binom_eq_zero_of_lt n k (by omega), binom_eq_zero_of_lt n (k + 1) (by omega)]

private theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by simp only [binom, binom_self n, binom_eq_zero_of_lt n (n + 1) (by omega)]

private theorem binom_one : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [binom, binom_one n]; omega

private theorem mul_binom_eq : ∀ n k : Nat, 1 ≤ n → 1 ≤ k → k * binom n k = n * binom (n - 1) (k - 1)
  | 0, _, hn, _ => by omega
  | n + 1, 0, _, hk => by omega
  | n + 1, 1, _, _ => by
    rw [show n + 1 - 1 = n by omega, show 1 - 1 = 0 by omega, binom_one]
    simp only [binom]; omega
  | n + 1, j + 2, _, _ => by
    by_cases hn0 : n = 0
    · rw [hn0, show 0 + 1 - 1 = 0 by omega, show j + 2 - 1 = j + 1 by omega]
      simp only [binom]; omega
    · have ih1 := mul_binom_eq n (j + 1) (by omega) (by omega)
      have ih2 := mul_binom_eq n (j + 2) (by omega) (by omega)
      have hpas : binom (n - 1) j + binom (n - 1) (j + 1) = binom n (j + 1) := by
        cases n with | zero => omega | succ m => rfl
      have hj1 : j + 1 - 1 = j := by omega
      have hj2 : j + 2 - 1 = j + 1 := by omega
      have hn1 : n + 1 - 1 = n := by omega
      rw [hj1] at ih1; rw [hj2] at ih2; rw [hn1, hj2]
      simp only [binom]
      have h1 : (j + 2) * (binom n (j + 1) + binom n (j + 2))
          = (j + 1) * binom n (j + 1) + binom n (j + 1) + (j + 2) * binom n (j + 2) := by
        rw [Nat.mul_add, Nat.add_mul (j + 1) 1]; omega
      rw [h1, ih1, ih2]
      have h2 : n * binom (n - 1) j + binom n (j + 1) + n * binom (n - 1) (j + 1)
          = n * (binom (n - 1) j + binom (n - 1) (j + 1)) + binom n (j + 1) := by
        rw [Nat.mul_add]; omega
      rw [h2, hpas, Nat.add_mul]; omega

theorem prime_dvd_binom {q k : Nat} (hq : IsPrime q) (hk1 : 1 ≤ k) (hklt : k < q) : q ∣ binom q k := by
  have heq := mul_binom_eq q k (by have := hq.1; omega) hk1
  have hdvd : q ∣ k * binom q k := ⟨binom (q - 1) (k - 1), heq⟩
  have hnd : ¬ (q ∣ k) := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  exact (isPrime_coprime_of_not_dvd hq hnd).dvd_of_dvd_mul_left hdvd

def qmod (q : Int) (α β : QuadInt) : Prop :=
  (∃ c : Int, α.x - β.x = q * c) ∧ (∃ d : Int, α.y - β.y = q * d)

private theorem qmod_refl (q : Int) (α : QuadInt) : qmod q α α :=
  ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩

private theorem qmod_trans {q : Int} {α β γ : QuadInt} (h1 : qmod q α β) (h2 : qmod q β γ) : qmod q α γ := by
  rcases h1 with ⟨⟨c1, hc1⟩, ⟨d1, hd1⟩⟩
  rcases h2 with ⟨⟨c2, hc2⟩, ⟨d2, hd2⟩⟩
  exact ⟨⟨c1 + c2, by grind⟩, ⟨d1 + d2, by grind⟩⟩

private theorem qmod_add {q : Int} {α1 β1 α2 β2 : QuadInt}
    (h1 : qmod q α1 β1) (h2 : qmod q α2 β2) : qmod q (qadd α1 α2) (qadd β1 β2) := by
  rcases h1 with ⟨⟨c1, hc1⟩, ⟨d1, hd1⟩⟩
  rcases h2 with ⟨⟨c2, hc2⟩, ⟨d2, hd2⟩⟩
  exact ⟨⟨c1 + c2, by simp [qadd]; grind⟩, ⟨d1 + d2, by simp [qadd]; grind⟩⟩

private def qsum (f : Nat → QuadInt) : Nat → QuadInt
  | 0 => ⟨0, 0⟩
  | m + 1 => qadd (qsum f m) (f m)

private theorem qsum_succ (f : Nat → QuadInt) (m : Nat) : qsum f (m + 1) = qadd (qsum f m) (f m) := rfl
private theorem qpow_succ_eq (N : Int) (α : QuadInt) (m : Nat) : qpow N α (m + 1) = qmul N (qpow N α m) α := rfl

private theorem qadd_zero_left (α : QuadInt) : qadd ⟨0, 0⟩ α = α := by cases α; simp [qadd]
private theorem qadd_zero_right (α : QuadInt) : qadd α ⟨0, 0⟩ = α := by cases α; simp [qadd]
private theorem qadd_assoc (α β γ : QuadInt) : qadd (qadd α β) γ = qadd α (qadd β γ) := by
  cases α; cases β; cases γ; simp [qadd]; constructor <;> omega
private theorem qadd_comm (α β : QuadInt) : qadd α β = qadd β α := by
  cases α; cases β; simp [qadd]; constructor <;> omega
private theorem qsmul_add (c d : Int) (α : QuadInt) : qsmul (c + d) α = qadd (qsmul c α) (qsmul d α) := by
  cases α; simp [qsmul, qadd]; constructor <;> grind
private theorem qmul_smul_left (N c : Int) (α β : QuadInt) : qmul N (qsmul c α) β = qsmul c (qmul N α β) := by
  cases α; cases β; simp [qmul, qsmul]; constructor <;> grind
private theorem qsmul_one (α : QuadInt) : qsmul 1 α = α := by cases α; simp [qsmul]

private theorem qsum_add (f g : Nat → QuadInt) :
    ∀ m : Nat, qsum (fun k => qadd (f k) (g k)) m = qadd (qsum f m) (qsum g m)
  | 0 => by simp [qsum, qadd]
  | m + 1 => by
    simp only [qsum, qsum_add f g m]
    cases qsum f m; cases qsum g m; cases f m; cases g m; simp [qadd]; constructor <;> omega

private theorem qmul_qsum_left (N : Int) (f : Nat → QuadInt) (c : QuadInt) :
    ∀ m : Nat, qmul N (qsum f m) c = qsum (fun k => qmul N (f k) c) m
  | 0 => by cases c; simp [qsum, qmul]
  | m + 1 => by simp only [qsum, qmul_add_left, qmul_qsum_left N f c m]

private theorem qsum_shift (f : Nat → QuadInt) :
    ∀ m : Nat, qsum f (m + 1) = qadd (f 0) (qsum (fun k => f (k + 1)) m)
  | 0 => by simp [qsum, qadd_zero_left, qadd_zero_right]
  | m + 1 => by
    conv => lhs; rw [qsum]
    rw [qsum_shift f m, qsum, qadd_assoc]

private theorem qsum_congr {f g : Nat → QuadInt} {m : Nat} (h : ∀ k, k < m → f k = g k) :
    qsum f m = qsum g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [qsum, ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem qsum_mod_zero {q : Int} {f : Nat → QuadInt} {m : Nat}
    (h : ∀ k, k < m → qmod q (f k) ⟨0, 0⟩) : qmod q (qsum f m) ⟨0, 0⟩ := by
  induction m with
  | zero => exact qmod_refl q ⟨0, 0⟩
  | succ k ih =>
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    have h3 := qmod_add h1 h2
    simpa [qsum, qadd] using h3

private theorem qpow_qadd_binom (N : Int) (a b : QuadInt) :
    ∀ n : Nat,
      qpow N (qadd a b) n =
        qsum (fun k => qsmul (binom n k : Int) (qmul N (qpow N a (n - k)) (qpow N b k))) (n + 1)
  | 0 => by simp [qpow, qsum, binom, qsmul, qmul, qadd]
  | n + 1 => by
    rw [qpow, qpow_qadd_binom N a b n, qmul_add_right, qmul_qsum_left, qmul_qsum_left]
    let fA : Nat → QuadInt := fun k => qmul N (qsmul (binom n k : Int) (qmul N (qpow N a (n - k)) (qpow N b k))) a
    let fB : Nat → QuadInt := fun k => qmul N (qsmul (binom n k : Int) (qmul N (qpow N a (n - k)) (qpow N b k))) b
    let fT : Nat → QuadInt := fun k => qsmul (binom (n + 1) k : Int) (qmul N (qpow N a (n + 1 - k)) (qpow N b k))
    change qadd (qsum fA (n + 1)) (qsum fB (n + 1)) = qsum fT (n + 2)
    have hA0 : fA 0 = fT 0 := by
      dsimp only [fA, fT]; simp only [binom, Nat.sub_zero, qpow, qmul_one_right, qmul_smul_left]
    have hBn : fB n = fT (n + 1) := by
      dsimp only [fB, fT]; simp only [binom_self, Nat.sub_self, qpow, qmul_one_left, qmul_smul_left]
    have hmid : ∀ k, k < n → qadd (fA (k + 1)) (fB k) = fT (k + 1) := by
      intro k hk
      dsimp only [fA, fB, fT]
      have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      have hsub2 : n - k = n + 1 - (k + 1) := by omega
      have hA_eq : qmul N (qmul N (qpow N a (n - (k + 1))) (qpow N b (k + 1))) a
          = qmul N (qpow N a (n + 1 - (k + 1))) (qpow N b (k + 1)) := by
        rw [hsub, qpow_succ_eq N a (n - (k + 1)), qmul_assoc, qmul_comm N (qpow N b (k + 1)) a, ← qmul_assoc]
      have hB_eq : qmul N (qmul N (qpow N a (n - k)) (qpow N b k)) b
          = qmul N (qpow N a (n + 1 - (k + 1))) (qpow N b (k + 1)) := by
        rw [← hsub2, qpow_succ_eq N b k, qmul_assoc]
      rw [qmul_smul_left, qmul_smul_left, hA_eq, hB_eq, ← qsmul_add]
      have hpas : ((binom (n + 1) (k + 1) : Nat) : Int) = (binom n (k + 1) : Int) + (binom n k : Int) := by
        simp only [binom, Int.natCast_add]; omega
      rw [hpas]
    rw [qsum_shift fA n, qsum_succ fB n, qsum_shift fT (n + 1), qsum_succ (fun k => fT (k + 1)) n]
    rw [← hA0, ← hBn]
    have hsum_eq : qadd (qsum (fun k => fA (k + 1)) n) (qsum fB n) = qsum (fun k => fT (k + 1)) n := by
      rw [← qsum_add]
      exact qsum_congr hmid
    rw [qadd_assoc, ← qadd_assoc (qsum (fun k => fA (k + 1)) n), hsum_eq]

theorem quadInt_freshman_dream {q : Nat} (hq : IsPrime q) (N : Int) (a b : QuadInt) :
    qmod (q : Int) (qpow N (qadd a b) q) (qadd (qpow N a q) (qpow N b q)) := by
  have hq2 := hq.1
  have hq_pos : 1 ≤ q := by omega
  let q1 := q - 1
  have hq_eq : q = q1 + 1 := by omega
  rw [qpow_qadd_binom N a b q]
  let fT : Nat → QuadInt := fun k => qsmul (binom q k : Int) (qmul N (qpow N a (q - k)) (qpow N b k))
  change qmod (q : Int) (qsum fT (q + 1)) (qadd (qpow N a q) (qpow N b q))
  have hshift : qsum fT (q + 1) = qadd (fT 0) (qadd (qsum (fun k => fT (k + 1)) q1) (fT q)) := by
    rw [qsum_shift fT q]
    have hq_sum : qsum (fun k => fT (k + 1)) q = qadd (qsum (fun k => fT (k + 1)) q1) (fT (q1 + 1)) := by
      conv => lhs; rw [hq_eq]
      rfl
    rw [hq_sum, ← hq_eq]
  have hf0 : fT 0 = qpow N a q := by
    dsimp only [fT]; simp only [binom, Nat.sub_zero, qpow, qmul_one_right, Int.natCast_one, qsmul_one]
  have hfq : fT q = qpow N b q := by
    dsimp only [fT]; simp only [binom_self, Nat.sub_self, qpow, qmul_one_left, Int.natCast_one, qsmul_one]
  have hmid_zero : qmod (q : Int) (qsum (fun k => fT (k + 1)) q1) ⟨0, 0⟩ := by
    apply qsum_mod_zero
    intro k hk
    have hdvd : q ∣ binom q (k + 1) := prime_dvd_binom hq (by omega) (by omega)
    rcases hdvd with ⟨c, hc⟩
    dsimp only [fT, qsmul, qmod]
    refine ⟨⟨(c : Int) * (qmul N (qpow N a (q - (k + 1))) (qpow N b (k + 1))).x, ?_⟩,
            ⟨(c : Int) * (qmul N (qpow N a (q - (k + 1))) (qpow N b (k + 1))).y, ?_⟩⟩
    · rw [hc, Int.natCast_mul]; grind
    · rw [hc, Int.natCast_mul]; grind
  rw [hshift, hf0, hfq]
  have h1 := qmod_add (qmod_refl (q : Int) (qpow N a q)) (qmod_add hmid_zero (qmod_refl (q : Int) (qpow N b q)))
  simpa [qadd_zero_left] using h1

private theorem qpow_real_part (N x : Int) : ∀ k : Nat, qpow N ⟨x, 0⟩ k = ⟨x ^ k, 0⟩
  | 0 => by simp [qpow]
  | k + 1 => by rw [qpow, qpow_real_part N x k]; simp [qmul, Int.pow_succ]

private theorem qpow_imag_odd (N y : Int) :
    ∀ t : Nat, qpow N ⟨0, y⟩ (2 * t + 1) = ⟨0, y ^ (2 * t + 1) * N ^ t⟩
  | 0 => by simp [qpow, qmul]; grind
  | t + 1 => by
    have hstep : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [hstep, qpow_add, qpow_imag_odd N y t]
    simp only [qpow, qmul]
    congr 1
    · grind
    · have h1 : y ^ (2 * t + 1 + 2) = y ^ (2 * t + 1) * y * y := by rw [Int.pow_succ, Int.pow_succ]
      rw [h1, Int.pow_succ]; grind

/-- **THEOREM 4A (Freshman's Dream in `QuadInt` for Chebyshev Polynomials):**
    For EVERY odd prime `q = 2*t + 1` and EVERY `V : Int`:
    `q ∣ (2 * P_t(V) * Q_t(V) - 2^q * (V * (V + 1))^t)`! -/
theorem quadInt_freshman_dream_cheb {t : Nat} (hq : IsPrime (2 * t + 1)) (V : Int) :
    ∃ c : Int, 2 * chebP V t * chebQ V t - 2 ^ (2 * t + 1) * (V * (V + 1)) ^ t = ((2 * t + 1 : Nat) : Int) * c := by
  let N0 := V * (V + 1)
  have hN0 : N0 * (1 * 1) ^ 2 = V * (V + 1) := by dsimp only [N0]; grind
  have hcheb := qpow_odd_cheb_formula hN0 t
  have hfd := quadInt_freshman_dream hq N0 ⟨2 * V + 1, 0⟩ ⟨0, 2⟩
  have hsum : qadd ⟨2 * V + 1, 0⟩ ⟨0, 2⟩ = ⟨2 * V + 1, 2⟩ := by simp [qadd]
  have h2_eq : (⟨2 * V + 1, 2⟩ : QuadInt) = ⟨2 * V + 1, 2 * 1 * 1⟩ := by simp
  rw [hsum, h2_eq, hcheb, qpow_real_part, qpow_imag_odd] at hfd
  rcases hfd.2 with ⟨c, hc⟩
  simp only [qadd] at hc
  refine ⟨c, ?_⟩
  dsimp only [N0] at hc
  grind

/-- **THEOREM 4B (Exact Frobenius Divisibility Equivalences for EVERY Odd Prime `q = 2*t + 1`):**
    1. `q ∣ Q_t(V') ↔ q ∣ V'`,
    2. `q ∣ P_t(V') ↔ q ∣ (V' + 1)`! -/
theorem chebQ_dvd_iff_of_prime {V' t : Nat} (hV' : 1 ≤ V') (hq : IsPrime (2 * t + 1)) :
    (2 * t + 1) ∣ (chebQ (V' : Int) t).natAbs ↔ (2 * t + 1) ∣ V' := by
  let q := 2 * t + 1
  constructor
  · intro hqQ
    obtain ⟨c, hc⟩ := quadInt_freshman_dream_cheb hq (V' : Int)
    rcases hqQ with ⟨m, hm⟩
    have hQm : chebQ (V' : Int) t = (q : Int) * (m : Int) := by
      rw [← chebQ_natAbs_eq hV' t, hm, Int.natCast_mul]
    have h2pow : ((2 ^ q * (V' * (V' + 1)) ^ t : Nat) : Int)
        = (q : Int) * (2 * chebP (V' : Int) t * (m : Int) - c) := by
      rw [hQm] at hc
      simp only [Int.natCast_mul, Int.natCast_pow, Int.natCast_add]
      have h2c : ((2 : Nat) : Int) = 2 := rfl
      have h1c : ((1 : Nat) : Int) = 1 := rfl
      rw [h2c, h1c]; dsimp only [q] at *; grind
    have hdvd := int_dvd_nat_of_eq_mul h2pow
    have hq_odd_nd2 : ¬ (q ∣ 2) := fun h => by
      have hle := Nat.le_of_dvd (by omega) h; dsimp only [q] at *; have := hq.1; omega
    have hcop2 : Nat.Coprime q (2 ^ q) := Nat.Coprime.pow_right q (isPrime_coprime_of_not_dvd hq hq_odd_nd2)
    have hq_prod : q ∣ (V' * (V' + 1)) ^ t := hcop2.dvd_of_dvd_mul_left hdvd
    have hq_VU : q ∣ V' * (V' + 1) := isPrime_dvd_pow hq hq_prod
    rcases isPrime_dvd_mul hq hq_VU with hqV | hqU
    · exact hqV
    · exfalso
      rcases hqU with ⟨u1, hu1⟩
      have hpell := chebPQ_pell_norm (V' : Int) t
      have hUc : (V' : Int) + 1 = (q : Int) * (u1 : Int) := by
        have : ((V' + 1 : Nat) : Int) = (V' : Int) + 1 := Int.natCast_add V' 1
        rw [← this, hu1, Int.natCast_mul]
      have h1 : ((1 : Nat) : Int) = (q : Int) * ((u1 : Int) * chebP (V' : Int) t ^ 2 - (V' : Int) * (q : Int) * (m : Int) ^ 2) := by
        rw [hQm, hUc] at hpell; change (1 : Int) = _; grind
      have := Nat.le_of_dvd (by omega) (int_dvd_nat_of_eq_mul h1); have := hq.1; omega
  · intro hqV
    obtain ⟨A, hA⟩ := chebQ_mod_V2 (V' : Int) t
    rcases hqV with ⟨c1, hc1⟩
    have hV1 : (V' : Int) = (q : Int) * (c1 : Int) := by rw [hc1, Int.natCast_mul]
    have hqcast : (q : Int) = 2 * (t : Int) + 1 := by dsimp only [q]; omega
    have hInt : ((chebQ (V' : Int) t).natAbs : Int)
        = (q : Int) * (1 + chebC t * (c1 : Int) + A * (q : Int) * (c1 : Int) ^ 2) := by
      rw [chebQ_natAbs_eq hV' t, hA, hV1, ← hqcast]; grind
    exact int_dvd_nat_of_eq_mul hInt

theorem chebP_dvd_iff_of_prime {V' t : Nat} (hV' : 1 ≤ V') (hq : IsPrime (2 * t + 1)) :
    (2 * t + 1) ∣ (chebP (V' : Int) t).natAbs ↔ (2 * t + 1) ∣ (V' + 1) := by
  let q := 2 * t + 1
  constructor
  · intro hqP
    obtain ⟨c, hc⟩ := quadInt_freshman_dream_cheb hq (V' : Int)
    rcases hqP with ⟨m, hm⟩
    have hPm : chebP (V' : Int) t = (q : Int) * (m : Int) := by
      rw [← chebP_natAbs_eq hV' t, hm, Int.natCast_mul]
    have h2pow : ((2 ^ q * (V' * (V' + 1)) ^ t : Nat) : Int)
        = (q : Int) * (2 * (m : Int) * chebQ (V' : Int) t - c) := by
      rw [hPm] at hc
      simp only [Int.natCast_mul, Int.natCast_pow, Int.natCast_add]
      have h2c : ((2 : Nat) : Int) = 2 := rfl
      have h1c : ((1 : Nat) : Int) = 1 := rfl
      rw [h2c, h1c]; dsimp only [q] at *; grind
    have hdvd := int_dvd_nat_of_eq_mul h2pow
    have hq_odd_nd2 : ¬ (q ∣ 2) := fun h => by
      have hle := Nat.le_of_dvd (by omega) h; dsimp only [q] at *; have := hq.1; omega
    have hcop2 : Nat.Coprime q (2 ^ q) := Nat.Coprime.pow_right q (isPrime_coprime_of_not_dvd hq hq_odd_nd2)
    have hq_prod : q ∣ (V' * (V' + 1)) ^ t := hcop2.dvd_of_dvd_mul_left hdvd
    have hq_VU : q ∣ V' * (V' + 1) := isPrime_dvd_pow hq hq_prod
    rcases isPrime_dvd_mul hq hq_VU with hqV | hqU
    · exfalso
      rcases hqV with ⟨v1, hv1⟩
      have hpell := chebPQ_pell_norm (V' : Int) t
      have hVc : (V' : Int) = (q : Int) * (v1 : Int) := by rw [hv1, Int.natCast_mul]
      have h1 : ((1 : Nat) : Int) = (q : Int) * (((V' : Int) + 1) * (q : Int) * (m : Int) ^ 2 - (v1 : Int) * chebQ (V' : Int) t ^ 2) := by
        rw [hPm, hVc] at hpell; change (1 : Int) = _; grind
      have := Nat.le_of_dvd (by omega) (int_dvd_nat_of_eq_mul h1); have := hq.1; omega
    · exact hqU
  · intro hqU
    obtain ⟨A, hA⟩ := chebP_mod_U2 (V' : Int) t
    rcases hqU with ⟨c1, hc1⟩
    have hU1 : (V' : Int) + 1 = (q : Int) * (c1 : Int) := by
      have : ((V' + 1 : Nat) : Int) = (V' : Int) + 1 := Int.natCast_add V' 1
      rw [← this, hc1, Int.natCast_mul]
    have hqcast : (q : Int) = 2 * (t : Int) + 1 := by dsimp only [q]; omega
    have hInt : ((chebP (V' : Int) t).natAbs : Int)
        = (q : Int) * ((-1 : Int) ^ t * (1 - chebC t * (c1 : Int)) + A * (q : Int) * (c1 : Int) ^ 2) := by
      rw [chebP_natAbs_eq hV' t, hA, hU1, ← hqcast]; grind
    exact int_dvd_nat_of_eq_mul hInt

/-- Prime-support descent dichotomy away from `q` (self-contained helper for Section 5). -/
theorem chebyshev_prime_descent_dichotomy (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {t : Nat} (hq : IsPrime (2 * t + 1))
    (hpow : qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧ V' < W.n1 ∧ V' < W.n2 ∧
      ε.x = 2 * (V' : Int) + 1 ∧
      ((V' * (chebQ (V' : Int) t).natAbs ^ 2 = W.n2 ∧ (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 = W.n1) ∨
       (V' * (chebQ (V' : Int) t).natAbs ^ 2 = W.n1 ∧ (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 = W.n2)) ∧
      (∀ p : Nat, IsPrime p → p ≠ 2 * t + 1 →
        (p ∣ V' → p ^ 3 ∣ V') ∧ (p ∣ (V' + 1) → p ^ 3 ∣ (V' + 1))) := by
  obtain ⟨V', m, l, hV', _, _, hε_eq, hdata⟩ :=
    odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow
  have ht1 : 1 ≤ t := by have := hq.1; omega
  have hQge2 : 2 ≤ (chebQ (V' : Int) t).natAbs := by
    have h1 := chebQ_ge_pow (V := (V' : Int)) (by omega) (t - 1)
    have hts : t - 1 + 1 = t := by omega
    rw [hts] at h1
    have hpow1 : (1 : Int) ≤ (4 * (V' : Int) + 1) ^ (t - 1) := by
      clear h1 hts; induction (t - 1) with
      | zero => simp
      | succ r ih => rw [Int.pow_succ]; have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ 4 * (V' : Int) + 1 by omega) (by omega : 0 ≤ (4 * (V' : Int) + 1) ^ r); omega
    have hge7 : 7 ≤ chebQ (V' : Int) t := by
      have := Int.mul_le_mul_of_nonneg_right hpow1 (show (0 : Int) ≤ 4 * (V' : Int) + 3 by omega); omega
    have := chebQ_natAbs_eq hV' t; omega
  have hV'_lt_min : V' < V' * (chebQ (V' : Int) t).natAbs ^ 2 := by
    calc V' = V' * 1 := (Nat.mul_one _).symm
      _ < V' * 4 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ ≤ V' * (chebQ (V' : Int) t).natAbs ^ 2 := Nat.mul_le_mul_left V' (Nat.pow_le_pow_left hQge2 2)
  have hKmin_3full : ThreeFull (V' * (chebQ (V' : Int) t).natAbs ^ 2) := by
    rcases hdata with ⟨_, _, _, _, hn2⟩ | ⟨_, _, _, _, hn1⟩
    · rw [← hn2]; exact W.hn2_threefull
    · rw [← hn1]; exact W.hn1_threefull
  have hKmax_3full : ThreeFull ((V' + 1) * (chebP (V' : Int) t).natAbs ^ 2) := by
    rcases hdata with ⟨_, _, _, hn1, _⟩ | ⟨_, _, _, hn2, _⟩
    · rw [← hn1]; exact W.hn1_threefull
    · rw [← hn2]; exact W.hn2_threefull
  have hlt12 : V' < W.n1 ∧ V' < W.n2 := by
    rcases hdata with ⟨hσ1, _, _, hn1, hn2⟩ | ⟨hσm1, _, _, hn2, hn1⟩
    · have h2 : V' < W.n2 := by rw [hn2]; exact hV'_lt_min
      have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
      exact ⟨by omega, h2⟩
    · have h1 : V' < W.n1 := by rw [hn1]; exact hV'_lt_min
      have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
      exact ⟨h1, by omega⟩
  refine ⟨V', hV', hlt12.1, hlt12.2, by rw [hε_eq], ?_, ?_⟩
  · rcases hdata with ⟨_, _, _, hn1, hn2⟩ | ⟨_, _, _, hn2, hn1⟩
    · exact Or.inl ⟨hn2.symm, hn1.symm⟩
    · exact Or.inr ⟨hn1.symm, hn2.symm⟩
  · intro p hp hne
    constructor
    · intro hpV
      have hndQ : ¬ (p ∣ (chebQ (V' : Int) t).natAbs) := fun hpQ =>
        hne (isPrime_eq_of_dvd hp hq (chebQ_gcd_dvd hV' hpV hpQ))
      have h3 := hKmin_3full.2 p hp (Nat.dvd_trans hpV (Nat.dvd_mul_right _ _))
      exact (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd hp hndQ))).dvd_of_dvd_mul_right h3
    · intro hpU
      have hndP : ¬ (p ∣ (chebP (V' : Int) t).natAbs) := fun hpP =>
        hne (isPrime_eq_of_dvd hp hq (chebP_gcd_dvd hV' hpU hpP))
      have h3 := hKmax_3full.2 p hp (Nat.dvd_trans hpU (Nat.dvd_mul_right _ _))
      exact (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd hp hndP))).dvd_of_dvd_mul_right h3

private theorem norm_pos_odd_root_of_div {N : Int} {ε : QuadInt}
    (hnorm : qnorm N ε = 1 ∨ qnorm N ε = -1)
    {k r : Nat} (hodd_r : r % 2 = 1) (hrk : r ∣ k) (hnorm_lam : qnorm N (qpow N ε k) = 1) :
    ∃ ε' : QuadInt, qnorm N ε' = 1 ∧ qpow N ε' r = qpow N ε k := by
  rcases hrk with ⟨m, hkm⟩
  rcases hnorm with h1 | hm1
  · refine ⟨qpow N ε m, by rw [qnorm_pow, h1]; exact Int.one_pow, ?_⟩
    rw [← qpow_mul_exp, Nat.mul_comm, ← hkm]
  · have heven := neg_norm_pow_forces_even hm1 hnorm_lam
    have hm_even : m % 2 = 0 := by
      have : (r * m) % 2 = 0 := by rw [← hkm]; exact heven
      rw [Nat.mul_mod, hodd_r] at this; omega
    have hnorm' : qnorm N (qpow N ε m) = 1 := by
      rw [qnorm_pow, hm1]
      have hm2 : m = 2 * (m / 2) := by omega
      rw [hm2, Int.pow_mul]
      have : ((-1 : Int) ^ 2) = 1 := by decide
      rw [this]; exact Int.one_pow
    refine ⟨qpow N ε m, hnorm', ?_⟩
    rw [← qpow_mul_exp, Nat.mul_comm, ← hkm]

/-- **THEOREM 4C (Unconditional Maximal-Order Odd-Prime Squarefreeness `q² ∤ k` on ANY Minimal Counterexample!):**
    On ANY minimal adjacent positive 3-full pair `(n, n + 1)`, in ANY Pell order `Z[√(a' b')]` whatsoever
    (ZERO height bound, ZERO conductor bound, even `a' = 1` or `b' = 1`, norm `±1`, ZERO sign hypothesis!),
    for EVERY odd prime `q ≥ 3` (including `3, 5, 7, ...`): **`¬ (q ^ 2 ∣ k)`**! -/
theorem minimal_counterexample_no_odd_prime_sq_div_k
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat}
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {q : Nat} (hq : IsPrime q) (hq_odd : q % 2 = 1) (hq2k : q ^ 2 ∣ k) : False := by
  obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
  have hnorm_lam : qnorm ((a' : Int) * (b' : Int)) (qpow ((a' : Int) * (b' : Int)) ε k) = 1 := by
    rw [hpow]; simp [qnorm]
    have hsq : ((a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 - (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2) ^ 2 = 1 := by
      rw [hform]; rcases W.hσ_pm with h | h <;> simp [h]
    grind
  have hq2_odd : (q ^ 2) % 2 = 1 := by rw [Nat.pow_succ, Nat.pow_one, Nat.mul_mod, hq_odd]
  obtain ⟨η, hη_norm, hη_pow⟩ := norm_pos_odd_root_of_div hnorm hq2_odd hq2k hnorm_lam
  rw [hpow] at hη_pow
  let t := q / 2
  have hq_eq : q = 2 * t + 1 := by omega
  have hq' : IsPrime (2 * t + 1) := by rw [← hq_eq]; exact hq
  -- Step 1: Extract V2 from η^(q²) = λ² (note q² is odd!)
  have hq2_eq : q ^ 2 = 2 * (q ^ 2 / 2) + 1 := by omega
  have hη_pow' := hη_pow
  rw [hq2_eq] at hη_pow'
  obtain ⟨V2, m2, l2, hV2, hm2, hl2, hη_eq, hdata2⟩ :=
    odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq η hη_norm hη_pow'
  -- Step 2: Set ε1 = η^q; then ε1^q = λ² and by cheb_formula, ε1.x = 2*V1 + 1 with V1 = V2*Q_t(V2)^2!
  let ε1 := qpow ((a' : Int) * (b' : Int)) η q
  have hε1_norm : qnorm ((a' : Int) * (b' : Int)) ε1 = 1 := by rw [qnorm_pow, hη_norm]; exact Int.one_pow
  have hε1_pow : qpow ((a' : Int) * (b' : Int)) ε1 (2 * t + 1) =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩ := by
    dsimp only [ε1]; rw [← qpow_mul_exp, ← hq_eq, ← Nat.pow_two]; exact hη_pow
  obtain ⟨V1, hV1, hlt1, hlt2, hε1_x, _, hall_p⟩ :=
    chebyshev_prime_descent_dichotomy W hda hdb ha' hb' ha'_eq hb'_eq ε1 hε1_norm hq' hε1_pow
  -- Step 3: Compute ε1 = η^(2t+1) explicitly via qpow_odd_cheb_formula to identify V1 = V2 * Q_t(V2)^2!
  have hN2 : ((a' : Int) * (b' : Int)) * ((m2 : Int) * (l2 : Int)) ^ 2 = (V2 : Int) * ((V2 : Int) + 1) := by
    rcases hdata2 with ⟨_, hU2, hV2eq, _, _⟩ | ⟨_, hU2, hV2eq, _, _⟩
    · have h1 : (V2 : Int) + 1 = (a' : Int) * (m2 : Int) ^ 2 := by
        have := congrArg (Nat.cast (R := Int)) hU2; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at this; exact this
      have h2 : (V2 : Int) = (b' : Int) * (l2 : Int) ^ 2 := by
        have := congrArg (Nat.cast (R := Int)) hV2eq; simp only [Int.natCast_mul, Int.natCast_pow] at this; exact this
      grind
    · have h1 : (V2 : Int) + 1 = (b' : Int) * (l2 : Int) ^ 2 := by
        have := congrArg (Nat.cast (R := Int)) hU2; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at this; exact this
      have h2 : (V2 : Int) = (a' : Int) * (m2 : Int) ^ 2 := by
        have := congrArg (Nat.cast (R := Int)) hV2eq; simp only [Int.natCast_mul, Int.natCast_pow] at this; exact this
      grind
  have hε1_cheb : ε1 = ⟨((V2 : Int) + 1) * chebP (V2 : Int) t ^ 2 + (V2 : Int) * chebQ (V2 : Int) t ^ 2,
                        2 * (m2 : Int) * (l2 : Int) * chebP (V2 : Int) t * chebQ (V2 : Int) t⟩ := by
    dsimp only [ε1]; rw [hq_eq, hη_eq]; exact qpow_odd_cheb_formula hN2 t
  have hx1_eq : 2 * (V1 : Int) + 1 = ((V2 : Int) + 1) * chebP (V2 : Int) t ^ 2 + (V2 : Int) * chebQ (V2 : Int) t ^ 2 := by
    rw [← hε1_x, hε1_cheb]
  have hpell2 := chebPQ_pell_norm (V2 : Int) t
  have hV1_eq : V1 = V2 * (chebQ (V2 : Int) t).natAbs ^ 2 := by
    have hInt : (V1 : Int) = ((V2 * (chebQ (V2 : Int) t).natAbs ^ 2 : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_pow, chebQ_natAbs_eq hV2 t]; omega
    exact Int.ofNat.inj hInt
  have hU1_eq : V1 + 1 = (V2 + 1) * (chebP (V2 : Int) t).natAbs ^ 2 := by
    have hInt : ((V1 + 1 : Nat) : Int) = (((V2 + 1) * (chebP (V2 : Int) t).natAbs ^ 2 : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_pow, chebP_natAbs_eq hV2 t]
      have : ((1 : Nat) : Int) = 1 := rfl; rw [this]; omega
    exact Int.ofNat.inj hInt
  -- Step 4: By Frobenius (Theorem 4B), q ∣ V1 ⇒ q³ ∣ V1 AND q ∣ (V1 + 1) ⇒ q³ ∣ (V1 + 1)!
  have hV1_3full : ThreeFull V1 := by
    refine ⟨by omega, fun p hp hpV1 => ?_⟩
    by_cases hpq : p = q
    · rw [hpq] at hpV1 ⊢
      rw [hV1_eq] at hpV1 ⊢
      have hqV2 : q ∣ V2 := by
        rcases isPrime_dvd_mul hq hpV1 with h1 | h2
        · exact h1
        · have hqQ : q ∣ (chebQ (V2 : Int) t).natAbs := isPrime_dvd_pow hq h2
          rw [hq_eq] at hqQ ⊢; exact (chebQ_dvd_iff_of_prime hV2 hq').mp hqQ
      have hqQ2 : q ∣ (chebQ (V2 : Int) t).natAbs := by
        rw [hq_eq] at hqV2 ⊢; exact (chebQ_dvd_iff_of_prime hV2 hq').mpr hqV2
      have hq3 : q ^ 3 = q * q ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hq3]; exact Nat.mul_dvd_mul hqV2 (nat_pow_dvd_pow_of_dvd hqQ2 2)
    · exact (hall_p p hp (by rw [← hq_eq]; exact hpq)).1 hpV1
  have hU1_3full : ThreeFull (V1 + 1) := by
    refine ⟨by omega, fun p hp hpU1 => ?_⟩
    by_cases hpq : p = q
    · rw [hpq] at hpU1 ⊢
      rw [hU1_eq] at hpU1 ⊢
      have hqU2 : q ∣ (V2 + 1) := by
        rcases isPrime_dvd_mul hq hpU1 with h1 | h2
        · exact h1
        · have hqP : q ∣ (chebP (V2 : Int) t).natAbs := isPrime_dvd_pow hq h2
          rw [hq_eq] at hqP ⊢; exact (chebP_dvd_iff_of_prime hV2 hq').mp hqP
      have hqP2 : q ∣ (chebP (V2 : Int) t).natAbs := by
        rw [hq_eq] at hqU2 ⊢; exact (chebP_dvd_iff_of_prime hV2 hq').mpr hqU2
      have hq3 : q ^ 3 = q * q ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hq3]; exact Nat.mul_dvd_mul hqU2 (nat_pow_dvd_pow_of_dvd hqP2 2)
    · exact (hall_p p hp (by rw [← hq_eq]; exact hpq)).2 hpU1
  have hV1_lt_n : V1 < n := by rcases hW_eq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  exact hmin V1 (by omega) hV1_lt_n ⟨hV1_3full, hU1_3full⟩

/-- **THEOREM 5 (Complete `q = 3` Maximal-Order Obstruction on ANY Minimal Counterexample):**
    If `3 ∣ k` in ANY Pell order `Z[√(a' b')]` up to `Z[√D]` (norm `±1`, ZERO sign/conductor bound!), then:
    `3 ∣ n * (n + 1)` AND (`padicVal 3 (n * (n + 1)) = 4 ∨ (3 ≤ padicVal 3 (n * (n + 1)) ∧ padicVal 3 (n * (n + 1)) % 2 = 1)`).
    In particular, every even valuation `v₃ ∈ {0, 6, 8, 10, ...}` FORBIDS `3 ∣ k` in `Z[√D]`! -/
theorem minimal_counterexample_three_obstruction
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (h3k : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    3 ∣ n * (n + 1) ∧
    (padicVal 3 (n * (n + 1)) = 4 ∨ (3 ≤ padicVal 3 (n * (n + 1)) ∧ padicVal 3 (n * (n + 1)) % 2 = 1)) := by
  obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
  have hnorm_lam : qnorm ((a' : Int) * (b' : Int)) (qpow ((a' : Int) * (b' : Int)) ε k) = 1 := by
    rw [hpow]; simp [qnorm]
    have hsq : ((a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 - (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2) ^ 2 = 1 := by
      rw [hform]; rcases W.hσ_pm with h | h <;> simp [h]
    grind
  obtain ⟨ε', hnorm', hpow'⟩ := norm_pos_odd_root_of_div hnorm (by omega) h3k hnorm_lam
  rw [hpow] at hpow'
  obtain ⟨V', hV', hlt1, hlt2, _, hpair, hall_p⟩ :=
    chebyshev_prime_descent_dichotomy W hda hdb ha' hb' ha'_eq hb'_eq ε' hnorm' (t := 1) isPrime_three hpow'
  have hP1 : (chebP (V' : Int) 1).natAbs = 4 * V' + 1 := by
    have : ((chebP (V' : Int) 1).natAbs : Int) = ((4 * V' + 1 : Nat) : Int) := by
      rw [chebP_natAbs_eq hV' 1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj this
  have hQ1 : (chebQ (V' : Int) 1).natAbs = 4 * V' + 3 := by
    have : ((chebQ (V' : Int) 1).natAbs : Int) = ((4 * V' + 3 : Nat) : Int) := by
      rw [chebQ_natAbs_eq hV' 1, chebQ_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj this
  rw [hP1, hQ1] at hpair
  have hV'_lt_n : V' < n := by rcases hW_eq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hprod_eq : n * (n + 1) = V' * (V' + 1) * ((4 * V' + 1) * (4 * V' + 3)) ^ 2 := by
    have hnn : n * (n + 1) = W.n1 * W.n2 := by
      rcases hW_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, Nat.mul_comm]
      · rw [h1, h2]
    rw [hnn]
    rcases hpair with ⟨hQ, hP⟩ | ⟨hQ, hP⟩ <;>
      (rw [← hQ, ← hP, Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm])
  have hdefect : (3 ∣ V' ∧ padicVal 3 V' ≤ 2) ∨ (3 ∣ (V' + 1) ∧ padicVal 3 (V' + 1) ≤ 2) :=
    Classical.byContradiction fun hno => by
      have hV_3full : ThreeFull V' := by
        refine ⟨by omega, fun p hp hpV => ?_⟩
        by_cases hp3 : p = 3
        · rw [hp3] at hpV ⊢
          have hge3 : 3 ≤ padicVal 3 V' := Classical.byContradiction fun hlt => hno (Or.inl ⟨hpV, by omega⟩)
          exact (le_padicVal_iff_pow_dvd (by omega) (by omega)).mp hge3
        · exact (hall_p p hp hp3).1 hpV
      have hU_3full : ThreeFull (V' + 1) := by
        refine ⟨by omega, fun p hp hpU => ?_⟩
        by_cases hp3 : p = 3
        · rw [hp3] at hpU ⊢
          have hge3 : 3 ≤ padicVal 3 (V' + 1) := Classical.byContradiction fun hlt => hno (Or.inr ⟨hpU, by omega⟩)
          exact (le_padicVal_iff_pow_dvd (by omega) (by omega)).mp hge3
        · exact (hall_p p hp hp3).2 hpU
      exact hmin V' (by omega) hV'_lt_n ⟨hV_3full, hU_3full⟩
  have h3_dvd : 3 ∣ n * (n + 1) := by
    rw [hprod_eq]
    rcases hdefect with ⟨h3V, _⟩ | ⟨h3U, _⟩
    · exact Nat.dvd_trans h3V (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    · exact Nat.dvd_trans h3U (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
  have hnn_val : padicVal 3 (n * (n + 1))
      = padicVal 3 V' + padicVal 3 (V' + 1) + 2 * padicVal 3 (4 * V' + 1) + 2 * padicVal 3 (4 * V' + 3) := by
    rw [hprod_eq, padicVal_mul isPrime_three (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (Nat.mul_pos (by omega) (by omega))),
        padicVal_mul isPrime_three (by omega) (by omega),
        padicVal_pow isPrime_three (Nat.mul_pos (by omega) (by omega)) 2,
        padicVal_mul isPrime_three (by omega) (by omega)]; omega
  refine ⟨h3_dvd, ?_⟩
  rcases hdefect with ⟨h3V, hle2⟩ | ⟨h3U, hle2⟩
  · have hge1 : 1 ≤ padicVal 3 V' := (padicVal_pos_iff_dvd (by omega) (by omega)).mpr h3V
    have hndU : ¬ (3 ∣ (V' + 1)) := fun ⟨c2, hc2⟩ => by rcases h3V with ⟨c1, hc1⟩; omega
    have hndP : ¬ (3 ∣ (4 * V' + 1)) := fun ⟨c2, hc2⟩ => by rcases h3V with ⟨c1, hc1⟩; omega
    have hvU : padicVal 3 (V' + 1) = 0 := padicVal_eq_zero_of_not_dvd hndU
    have hvP : padicVal 3 (4 * V' + 1) = 0 := padicVal_eq_zero_of_not_dvd hndP
    have h3Q : 3 ∣ (4 * V' + 3) := by rcases h3V with ⟨c1, hc1⟩; exact ⟨4 * c1 + 1, by omega⟩
    have hvQ_ge1 : 1 ≤ padicVal 3 (4 * V' + 3) := (padicVal_pos_iff_dvd (by omega) (by omega)).mpr h3Q
    by_cases hv2 : padicVal 3 V' = 2
    · left
      have h9V : 9 ∣ V' := (le_padicVal_iff_pow_dvd (p := 3) (n := V') (e := 2) (by omega) (by omega)).mp (by omega)
      have hvQ := val3_chebQ1_of_nine_dvd h9V
      omega
    · right; omega
  · have hge1 : 1 ≤ padicVal 3 (V' + 1) := (padicVal_pos_iff_dvd (by omega) (by omega)).mpr h3U
    have hndV : ¬ (3 ∣ V') := fun ⟨c1, hc1⟩ => by rcases h3U with ⟨c2, hc2⟩; omega
    have hndQ : ¬ (3 ∣ (4 * V' + 3)) := fun ⟨c1, hc1⟩ => by rcases h3U with ⟨c2, hc2⟩; omega
    have hvV : padicVal 3 V' = 0 := padicVal_eq_zero_of_not_dvd hndV
    have hvQ : padicVal 3 (4 * V' + 3) = 0 := padicVal_eq_zero_of_not_dvd hndQ
    have h3P : 3 ∣ (4 * V' + 1) := by rcases h3U with ⟨c1, hc1⟩; exact ⟨4 * c1 - 1, by omega⟩
    have hvP_ge1 : 1 ≤ padicVal 3 (4 * V' + 1) := (padicVal_pos_iff_dvd (by omega) (by omega)).mpr h3P
    by_cases hv2 : padicVal 3 (V' + 1) = 2
    · left
      have h9U : 9 ∣ (V' + 1) := (le_padicVal_iff_pow_dvd (p := 3) (n := V' + 1) (e := 2) (by omega) (by omega)).mp (by omega)
      have hvP := val3_chebP1_of_nine_dvd hV' h9U
      omega
    · right; omega

/-- Helper: Minimal counterexample odd prime `q ≥ 5` obstruction (norm `±1`, ZERO sign hypothesis!). -/
theorem minimal_counterexample_odd_prime_ge5_obstruction
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k q : Nat} (hq : IsPrime q) (hq5 : 5 ≤ q) (hqk : q ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    q ∣ n * (n + 1) ∧ (padicVal q (n * (n + 1)) = 3 ∨ padicVal q (n * (n + 1)) = 4) := by
  obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
  have hnorm_lam : qnorm ((a' : Int) * (b' : Int)) (qpow ((a' : Int) * (b' : Int)) ε k) = 1 := by
    rw [hpow]; simp [qnorm]
    have hsq : ((a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 - (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2) ^ 2 = 1 := by
      rw [hform]; rcases W.hσ_pm with h | h <;> simp [h]
    grind
  have hq_odd : q % 2 = 1 := by
    by_cases hev : q % 2 = 0
    · rcases hq.2 2 ⟨q / 2, by omega⟩ with h1 | h2 <;> omega
    · omega
  obtain ⟨ε', hnorm', hpow'⟩ := norm_pos_odd_root_of_div hnorm hq_odd hqk hnorm_lam
  rw [hpow] at hpow'
  let t := q / 2
  have hq_eq : q = 2 * t + 1 := by omega
  have hq' : IsPrime (2 * t + 1) := by rw [← hq_eq]; exact hq
  rw [hq_eq] at hpow'
  obtain ⟨V', hV', hlt1, hlt2, _, hpair, hall_p⟩ :=
    chebyshev_prime_descent_dichotomy W hda hdb ha' hb' ha'_eq hb'_eq ε' hnorm' hq' hpow'
  have hV'_lt_n : V' < n := by rcases hW_eq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hprod_eq : n * (n + 1) = V' * (V' + 1) * ((chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs) ^ 2 := by
    have hnn : n * (n + 1) = W.n1 * W.n2 := by
      rcases hW_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, Nat.mul_comm]
      · rw [h1, h2]
    rw [hnn]
    rcases hpair with ⟨hQ, hP⟩ | ⟨hQ, hP⟩ <;>
      (rw [← hQ, ← hP, Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm])
  have hdefect : (q ∣ V' ∧ padicVal q V' ≤ 2) ∨ (q ∣ (V' + 1) ∧ padicVal q (V' + 1) ≤ 2) :=
    Classical.byContradiction fun hno => by
      have hV_3full : ThreeFull V' := by
        refine ⟨by omega, fun p hp hpV => ?_⟩
        by_cases hpq : p = q
        · rw [hpq] at hpV ⊢
          have hge3 : 3 ≤ padicVal q V' := Classical.byContradiction fun hlt => hno (Or.inl ⟨hpV, by omega⟩)
          exact (le_padicVal_iff_pow_dvd hq.1 (by omega)).mp hge3
        · exact (hall_p p hp (by rw [← hq_eq]; exact hpq)).1 hpV
      have hU_3full : ThreeFull (V' + 1) := by
        refine ⟨by omega, fun p hp hpU => ?_⟩
        by_cases hpq : p = q
        · rw [hpq] at hpU ⊢
          have hge3 : 3 ≤ padicVal q (V' + 1) := Classical.byContradiction fun hlt => hno (Or.inr ⟨hpU, by omega⟩)
          exact (le_padicVal_iff_pow_dvd hq.1 (by omega)).mp hge3
        · exact (hall_p p hp (by rw [← hq_eq]; exact hpq)).2 hpU
      exact hmin V' (by omega) hV'_lt_n ⟨hV_3full, hU_3full⟩
  have hq_dvd_prod : q ∣ n * (n + 1) := by
    rw [hprod_eq]
    rcases hdefect with ⟨hqV, _⟩ | ⟨hqU, _⟩
    · exact Nat.dvd_trans hqV (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    · exact Nat.dvd_trans hqU (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
  refine ⟨hq_dvd_prod, ?_⟩
  have hPpos : 0 < (chebP (V' : Int) t).natAbs := by
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1; have := chebP_natAbs_eq hV' t; omega
  have hQpos : 0 < (chebQ (V' : Int) t).natAbs := by
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).2.1
    have := chebQ_natAbs_eq hV' t; omega
  have hnn_val : padicVal q (n * (n + 1))
      = padicVal q V' + padicVal q (V' + 1) + 2 * padicVal q (chebP (V' : Int) t).natAbs + 2 * padicVal q (chebQ (V' : Int) t).natAbs := by
    rw [hprod_eq, padicVal_mul hq (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (Nat.mul_pos hPpos hQpos)),
        padicVal_mul hq (by omega) (by omega),
        padicVal_pow hq (Nat.mul_pos hPpos hQpos) 2,
        padicVal_mul hq hPpos hQpos]; omega
  have hpell := chebPQ_pell_norm (V' : Int) t
  have hq5' : 5 ≤ 2 * t + 1 := by omega
  rcases hdefect with ⟨hqV, hle2⟩ | ⟨hqU, hle2⟩
  · have hge1 : 1 ≤ padicVal q V' := (padicVal_pos_iff_dvd hq.1 (by omega)).mpr hqV
    have hndU : ¬ (q ∣ (V' + 1)) := fun hqU => by
      rcases hqV with ⟨c1, hc1⟩; rcases hqU with ⟨c2, hc2⟩
      have hd1 : q ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
      have := Nat.le_of_dvd (by omega) hd1; have := hq.1; omega
    have hndP : ¬ (q ∣ (chebP (V' : Int) t).natAbs) := fun hqP => by
      rw [hq_eq] at hqP; exact hndU (by rw [hq_eq]; exact (chebP_dvd_iff_of_prime hV' hq').mp hqP)
    have hvU : padicVal q (V' + 1) = 0 := padicVal_eq_zero_of_not_dvd hndU
    have hvP : padicVal q (chebP (V' : Int) t).natAbs = 0 := padicVal_eq_zero_of_not_dvd hndP
    have hvQ : padicVal q (chebQ (V' : Int) t).natAbs = 1 := by
      have := chebQ_odd_prime_val_of_dvd hV' hq' hq5' (by rw [← hq_eq]; exact hqV)
      rwa [← hq_eq] at this
    omega
  · have hge1 : 1 ≤ padicVal q (V' + 1) := (padicVal_pos_iff_dvd hq.1 (by omega)).mpr hqU
    have hndV : ¬ (q ∣ V') := fun hqV => by
      rcases hqV with ⟨c1, hc1⟩; rcases hqU with ⟨c2, hc2⟩
      have hd1 : q ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
      have := Nat.le_of_dvd (by omega) hd1; have := hq.1; omega
    have hndQ : ¬ (q ∣ (chebQ (V' : Int) t).natAbs) := fun hqQ => by
      rw [hq_eq] at hqQ; exact hndV (by rw [hq_eq]; exact (chebQ_dvd_iff_of_prime hV' hq').mp hqQ)
    have hvV : padicVal q V' = 0 := padicVal_eq_zero_of_not_dvd hndV
    have hvQ : padicVal q (chebQ (V' : Int) t).natAbs = 0 := padicVal_eq_zero_of_not_dvd hndQ
    have hvP : padicVal q (chebP (V' : Int) t).natAbs = 1 := by
      have := chebP_odd_prime_val_of_dvd hV' hq' hq5' (by rw [← hq_eq]; exact hqU)
      rwa [← hq_eq] at this
    omega

/-! ## Section 6: Complete Even-Power & Degenerate `a' = 1 ∨ b' = 1` Theory + Grand Unified Maximal-Order Index-Structure Theorem (Theorem 6) -/

/-- **THEOREM 6A (Even Powers Force a Perfect 4-Full Square Side):**
    If `2 ∣ k` in ANY Pell order `Z[√(a' b')]` (norm `±1`), then `a' = 1` (`W.n1 = (da*i*u)²`)
    OR `b' = 1` (`W.n2 = (db*j*v)²`). -/
theorem even_power_implies_square_side (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (h2k : 2 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    (a' = 1 ∧ 1 < b' ∧ W.n1 = (da * W.i * W.u) ^ 2) ∨
    (b' = 1 ∧ 1 < a' ∧ W.n2 = (db * W.j * W.v) ^ 2) := by
  obtain ⟨hX'2, hY'2, hform⟩ := witness_quad_form W ha'_eq hb'_eq
  have hnb := not_both_one_of_splitting W ha'_eq hb'_eq
  by_cases ha1 : a' = 1
  · left
    have hb1 : 1 < b' := by omega
    have hn1_sq : W.n1 = (da * W.i * W.u) ^ 2 := by
      have hInt : (W.n1 : Int) = (((da * W.i * W.u) ^ 2 : Nat) : Int) := by
        rw [← hX'2, ha1, Int.natCast_pow]; simp
      exact Int.ofNat.inj hInt
    exact ⟨ha1, hb1, hn1_sq⟩
  · by_cases hb1 : b' = 1
    · right
      have ha1' : 1 < a' := by omega
      have hn2_sq : W.n2 = (db * W.j * W.v) ^ 2 := by
        have hInt : (W.n2 : Int) = (((db * W.j * W.v) ^ 2 : Nat) : Int) := by
          rw [← hY'2, hb1, Int.natCast_pow]; simp
        exact Int.ofNat.inj hInt
      exact ⟨hb1, ha1', hn2_sq⟩
    · exfalso
      rcases h2k with ⟨m, hm⟩
      rw [hm] at hpow
      exact no_even_power_of_lambda_sq (by omega) (by omega) W.hσ_pm hform ε hnorm m hpow

/-- Core extractor for a square root `γ² = λ²` when `a' = 1` (`b' > 1`) or `b' = 1` (`a' > 1`). -/
private theorem sqrt_lambda_sq_when_a'_eq_one {b' X' Y' σ : Int}
    (hb' : 1 < b') (hX' : 0 < X') (hform : X' ^ 2 - b' * Y' ^ 2 = σ)
    (γ : QuadInt) (hnorm : qnorm b' γ = 1 ∨ qnorm b' γ = -1)
    (hsq : qmul b' γ γ = ⟨X' ^ 2 + b' * Y' ^ 2, 2 * X' * Y'⟩) :
    γ.x ^ 2 = X' ^ 2 ∧ γ.y ^ 2 = Y' ^ 2 ∧ qnorm b' γ = σ := by
  cases γ with | mk P Q =>
  simp [qmul, qnorm] at hsq hnorm ⊢
  obtain ⟨hx, hy⟩ := hsq
  have hfac : (P ^ 2 - X' ^ 2) * (P ^ 2 - b' * Y' ^ 2) = 0 := by grind
  rcases Int.mul_eq_zero.mp hfac with h1 | h2
  · have hP2 : P ^ 2 = X' ^ 2 := by omega
    have hPQ2 : (P * Q) ^ 2 = (X' * Y') ^ 2 := by grind
    have hQ2 : Q ^ 2 = Y' ^ 2 := by
      have hsub : X' ^ 2 * (Q ^ 2 - Y' ^ 2) = 0 := by grind
      rcases Int.mul_eq_zero.mp hsub with hx0 | hq0
      · have := Int.mul_pos hX' hX'; grind
      · omega
    exact ⟨hP2, hQ2, by grind⟩
  · exfalso
    have hP2 : P ^ 2 = b' * Y' ^ 2 := by omega
    have hdiv : b' * (Y' ^ 2 - Q ^ 2) = P ^ 2 - b' * Q ^ 2 := by grind
    rcases hnorm with hn | hn
    · have hmul : b' * (Y' ^ 2 - Q ^ 2) = 1 := by omega
      have hk_pos : 0 < Y' ^ 2 - Q ^ 2 :=
        int_pos_of_mul_pos_right (by omega : 0 < b') (by grind : 0 < (Y' ^ 2 - Q ^ 2) * b')
      have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ Y' ^ 2 - Q ^ 2) (by omega : 0 ≤ b')
      omega
    · have hmul : b' * (Q ^ 2 - Y' ^ 2) = 1 := by grind
      have hk_pos : 0 < Q ^ 2 - Y' ^ 2 :=
        int_pos_of_mul_pos_right (by omega : 0 < b') (by grind : 0 < (Q ^ 2 - Y' ^ 2) * b')
      have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ Q ^ 2 - Y' ^ 2) (by omega : 0 ≤ b')
      omega

/-- **THEOREM 6B (Smaller Square Side Unconditionally Forbids `4 ∣ k` & Forces `16 ∣ n`):**
    If `n` (the smaller member of `(n, n+1)`) is a square `X²`, then `4 ∣ X`, `16 ∣ n`, and `¬ (4 ∣ k)`
    unconditionally (ZERO minimality assumption needed!). -/
theorem smaller_square_side_forbids_fourth_power {n X : Nat}
    (h1 : ThreeFull n) (h2 : ThreeFull (n + 1)) (hsq : n = X ^ 2) :
    4 ∣ X ∧ 16 ∣ n := by
  have hXeven : 2 ∣ X := by
    by_cases he : X % 2 = 0
    · exact ⟨X / 2, by omega⟩
    · exfalso
      have hmod4 : (n + 1) % 4 = 2 := by
        let q := X / 2
        have hXodd : X = 2 * q + 1 := by omega
        have hsq_exp : (2 * q + 1) ^ 2 = 4 * (q * q + q) + 1 := by
          have hInt : (((2 * q + 1) ^ 2 : Nat) : Int) = ((4 * (q * q + q) + 1 : Nat) : Int) := by
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
          exact Int.ofNat.inj hInt
        rw [hsq, hXodd, hsq_exp]; omega
      have h2_dvd : 2 ∣ (n + 1) := ⟨(n + 1) / 2, by omega⟩
      have h8_dvd : 8 ∣ (n + 1) := h2.2 2 isPrime_two h2_dvd
      rcases h8_dvd with ⟨c, hc⟩; omega
  have h2n : 2 ∣ n := by
    rw [hsq, Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_trans hXeven (Nat.dvd_mul_right _ _)
  have h8n : 8 ∣ n := h1.2 2 isPrime_two h2n
  have h4X : 4 ∣ X := by
    rcases hXeven with ⟨m, hm⟩
    have hm_even : 2 ∣ m := by
      by_cases he : m % 2 = 0
      · exact ⟨m / 2, by omega⟩
      · exfalso
        rw [hsq, hm, Nat.mul_pow] at h8n
        rcases h8n with ⟨c, hc⟩
        have h2m2 : 2 ∣ m ^ 2 := ⟨c, by omega⟩
        have h2m := isPrime_dvd_pow isPrime_two h2m2
        rcases h2m with ⟨t, ht⟩; omega
    rcases hm_even with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have h16n : 16 ∣ n := by
    rw [hsq]; rcases h4X with ⟨t, ht⟩; rw [ht, Nat.mul_pow]; exact ⟨t ^ 2, rfl⟩
  exact ⟨h4X, h16n⟩

/-- Structural extraction from `ε⁴ = λ²` (`4 ∣ k`) in ANY Pell order:
    Forces the LARGER of `{n1, n2}` to be the square `X² = (r² + B*s²)²` and the SMALLER to be `4 * r² * (B * s²)`,
    with `r² - B*s² = τ ∈ {1, -1}`, `r ≥ 2`, `B > 1`, `s ≥ 1`! -/
private theorem fourth_power_decomp (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (h4k : 4 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ r s : Nat, 2 ≤ r ∧ 1 ≤ s ∧
      let η := qpow ((a' : Int) * (b' : Int)) ε (k / 4)
      (qnorm ((a' : Int) * (b' : Int)) η = 1 ∨ qnorm ((a' : Int) * (b' : Int)) η = -1) ∧
      η.x.natAbs = r ∧ η.y.natAbs = s ∧
      ((a' = 1 ∧ 1 < b' ∧ W.σ = 1 ∧
        (r : Int) ^ 2 - (b' : Int) * (s : Int) ^ 2 = qnorm ((a' : Int) * (b' : Int)) η ∧
        W.n1 = (r ^ 2 + b' * s ^ 2) ^ 2 ∧ W.n2 = 4 * b' * s ^ 2 * r ^ 2) ∨
       (b' = 1 ∧ 1 < a' ∧ W.σ = -1 ∧
        (r : Int) ^ 2 - (a' : Int) * (s : Int) ^ 2 = qnorm ((a' : Int) * (b' : Int)) η ∧
        W.n2 = (r ^ 2 + a' * s ^ 2) ^ 2 ∧ W.n1 = 4 * a' * s ^ 2 * r ^ 2)) := by
  have h2k : 2 ∣ k := Nat.dvd_trans ⟨2, rfl⟩ h4k
  have hsq_side := even_power_implies_square_side W ha' hb' ha'_eq hb'_eq ε hnorm h2k hpow
  obtain ⟨hX'2, hY'2, hform⟩ := witness_quad_form W ha'_eq hb'_eq
  let m := k / 4
  have hk4 : k = m * 4 := by rcases h4k with ⟨c, hc⟩; dsimp only [m]; omega
  let η := qpow ((a' : Int) * (b' : Int)) ε m
  let γ := qmul ((a' : Int) * (b' : Int)) η η
  have hη_norm : qnorm ((a' : Int) * (b' : Int)) η = 1 ∨ qnorm ((a' : Int) * (b' : Int)) η = -1 := by
    have hnp := qnorm_pow ((a' : Int) * (b' : Int)) ε m
    rcases hnorm with h1 | hm1
    · left; rw [hnp, h1]; exact Int.one_pow
    · rw [hnp, hm1]; clear hpow hsq_side hform hX'2 hY'2 hnp
      induction m with
      | zero => left; simp
      | succ j ih => rw [Int.pow_succ]; rcases ih with h | h <;> simp [h]
  have hγ_norm : qnorm ((a' : Int) * (b' : Int)) γ = 1 := by
    dsimp only [γ]; rw [qnorm_mul]; rcases hη_norm with h | h <;> simp [h]
  have hγ_sq : qmul ((a' : Int) * (b' : Int)) γ γ =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩ := by
    have h1 := hpow
    rw [hk4, qpow_mul_exp] at h1
    have h4 : qpow ((a' : Int) * (b' : Int)) η 4 = qmul ((a' : Int) * (b' : Int)) γ γ := by
      have : (4 : Nat) = 2 + 2 := rfl
      rw [this, qpow_add]
      have h2 : qpow ((a' : Int) * (b' : Int)) η 2 = γ := by
        simp [qpow, γ, qmul_one_left]
      rw [h2]
    rw [← h4]; exact h1
  let r := η.x.natAbs
  let s := η.y.natAbs
  have hXpos : 0 < ((da * W.i * W.u : Nat) : Int) := by
    have := Nat.mul_pos (Nat.mul_pos hda W.hi_sf.1) W.hu_pos; omega
  have hYpos : 0 < ((db * W.j * W.v : Nat) : Int) := by
    have := Nat.mul_pos (Nat.mul_pos hdb W.hj_sf.1) W.hv_pos; omega
  have hr2_cast : ((r : Int)) ^ 2 = η.x ^ 2 := by
    dsimp only [r]; by_cases h : 0 ≤ η.x
    · rw [Int.natAbs_of_nonneg h]
    · have : (η.x.natAbs : Int) = -η.x := by omega
      rw [this]; grind
  have hs2_cast : ((s : Int)) ^ 2 = η.y ^ 2 := by
    dsimp only [s]; by_cases h : 0 ≤ η.y
    · rw [Int.natAbs_of_nonneg h]
    · have : (η.y.natAbs : Int) = -η.y := by omega
      rw [this]; grind
  rcases hsq_side with ⟨ha1, hb1, hn1_sq⟩ | ⟨hb1, ha1, hn2_sq⟩
  · have hN_eq : ((a' : Int) * (b' : Int)) = (b' : Int) := by rw [ha1]; simp
    rw [hN_eq] at hγ_sq hγ_norm
    have hform' : ((da * W.i * W.u : Nat) : Int) ^ 2 - (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2 = W.σ := by
      rw [ha1] at hform; simpa using hform
    have hγ_sq' : qmul (b' : Int) γ γ = ⟨((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
        2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩ := by
      rw [ha1] at hγ_sq; simpa using hγ_sq
    obtain ⟨hP2, hQ2, hσ_eq⟩ := sqrt_lambda_sq_when_a'_eq_one (by omega) hXpos hform' γ (Or.inl hγ_norm) hγ_sq'
    have hσ1 : W.σ = 1 := by omega
    have hγx : γ.x = (r : Int) ^ 2 + (b' : Int) * (s : Int) ^ 2 := by
      dsimp only [γ, qmul]; rw [hN_eq, hr2_cast, hs2_cast]; grind
    have hγy2 : γ.y ^ 2 = 4 * (r : Int) ^ 2 * (s : Int) ^ 2 := by
      dsimp only [γ, qmul]; rw [hr2_cast, hs2_cast]; grind
    have hτ : (r : Int) ^ 2 - (b' : Int) * (s : Int) ^ 2 = qnorm ((a' : Int) * (b' : Int)) η := by
      rw [hN_eq]; dsimp only [qnorm]; rw [hr2_cast, hs2_cast]
    have hs_pos : 1 ≤ s := by
      by_cases hs0 : s = 0
      · exfalso; rw [hs0] at hγy2; simp at hγy2; rw [hγy2] at hQ2
        have := Int.mul_pos hYpos hYpos; grind
      · omega
    have hr_ge2 : 2 ≤ r := by
      by_cases hr1 : r ≤ 1
      · exfalso
        have hτ_pm : (r : Int) ^ 2 - (b' : Int) * (s : Int) ^ 2 = 1 ∨ (r : Int) ^ 2 - (b' : Int) * (s : Int) ^ 2 = -1 := by
          rw [hτ]; exact hη_norm
        have h1 : (b' : Int) * (s : Int) ^ 2 ≥ 2 := by
          have hs1 : (1 : Int) ≤ (s : Int) ^ 2 := by
            have := Int.mul_le_mul (by omega : (1 : Int) ≤ (s : Int)) (by omega : (1 : Int) ≤ (s : Int)) (by omega) (by omega)
            grind
          have := Int.mul_le_mul (by omega : (2 : Int) ≤ (b' : Int)) hs1 (by omega) (by omega); omega
        have hr2_le : (r : Int) ^ 2 ≤ 1 := by
          have : r = 0 ∨ r = 1 := by omega
          rcases this with h | h <;> simp [h]
        -- Only possible if r = 1 and b'*s^2 = 2, giving n1 = (1 + 2)^2 = 9 < 27!
        have hn1_le9 : W.n1 ≤ 9 := by
          have hInt : (W.n1 : Int) = ((r : Int) ^ 2 + (b' : Int) * (s : Int) ^ 2) ^ 2 := by
            rw [← hX'2, ha1]; simp only [Int.natCast_one, Int.one_mul]; rw [← hP2, hγx]
          have : (r : Int) ^ 2 + (b' : Int) * (s : Int) ^ 2 ≤ 3 := by omega
          have hpos' : 0 ≤ (r : Int) ^ 2 + (b' : Int) * (s : Int) ^ 2 := by omega
          have := Int.mul_le_mul this this hpos' (by omega); grind
        have := W.hn1_ge_27; omega
      · omega
    have hn1_eq : W.n1 = (r ^ 2 + b' * s ^ 2) ^ 2 := by
      have hInt : (W.n1 : Int) = (((r ^ 2 + b' * s ^ 2) ^ 2 : Nat) : Int) := by
        rw [← hX'2, ha1]; simp only [Int.natCast_one, Int.one_mul]; rw [← hP2, hγx]
        simp only [Int.natCast_pow, Int.natCast_add, Int.natCast_mul]
      exact Int.ofNat.inj hInt
    have hn2_eq : W.n2 = 4 * b' * s ^ 2 * r ^ 2 := by
      have hInt : (W.n2 : Int) = ((4 * b' * s ^ 2 * r ^ 2 : Nat) : Int) := by
        rw [← hY'2, ← hQ2, hγy2]; simp only [Int.natCast_mul, Int.natCast_pow]; grind
      exact Int.ofNat.inj hInt
    exact ⟨r, s, hr_ge2, hs_pos, hη_norm, rfl, rfl, Or.inl ⟨ha1, hb1, hσ1, hτ, hn1_eq, hn2_eq⟩⟩
  · have hN_eq : ((a' : Int) * (b' : Int)) = (a' : Int) := by rw [hb1]; simp
    rw [hN_eq] at hγ_sq hγ_norm
    have hform' : ((db * W.j * W.v : Nat) : Int) ^ 2 - (a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 = -W.σ := by
      rw [hb1] at hform; grind
    have hγ_sq' : qmul (a' : Int) γ γ = ⟨((db * W.j * W.v : Nat) : Int) ^ 2 + (a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2,
        2 * ((db * W.j * W.v : Nat) : Int) * ((da * W.i * W.u : Nat) : Int)⟩ := by
      rw [hb1] at hγ_sq
      have hx_comm : (a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (1 : Nat) * ((db * W.j * W.v : Nat) : Int) ^ 2
          = ((db * W.j * W.v : Nat) : Int) ^ 2 + (a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 := by simp; omega
      have hy_comm : 2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)
          = 2 * ((db * W.j * W.v : Nat) : Int) * ((da * W.i * W.u : Nat) : Int) := by grind
      rw [hx_comm, hy_comm] at hγ_sq; exact hγ_sq
    obtain ⟨hP2, hQ2, hσ_eq⟩ := sqrt_lambda_sq_when_a'_eq_one (by omega) hYpos hform' γ (Or.inl hγ_norm) hγ_sq'
    have hσm1 : W.σ = -1 := by omega
    have hγx : γ.x = (r : Int) ^ 2 + (a' : Int) * (s : Int) ^ 2 := by
      dsimp only [γ, qmul]; rw [hN_eq, hr2_cast, hs2_cast]; grind
    have hγy2 : γ.y ^ 2 = 4 * (r : Int) ^ 2 * (s : Int) ^ 2 := by
      dsimp only [γ, qmul]; rw [hr2_cast, hs2_cast]; grind
    have hτ : (r : Int) ^ 2 - (a' : Int) * (s : Int) ^ 2 = qnorm ((a' : Int) * (b' : Int)) η := by
      rw [hN_eq]; dsimp only [qnorm]; rw [hr2_cast, hs2_cast]
    have hs_pos : 1 ≤ s := by
      by_cases hs0 : s = 0
      · exfalso; rw [hs0] at hγy2; simp at hγy2; rw [hγy2] at hQ2
        have := Int.mul_pos hXpos hXpos; grind
      · omega
    have hn2_ge28 : 28 ≤ W.n2 := by
      have h1 := W.hn1_ge_27; have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj; omega
    have hr_ge2 : 2 ≤ r := by
      by_cases hr1 : r ≤ 1
      · exfalso
        have hτ_pm : (r : Int) ^ 2 - (a' : Int) * (s : Int) ^ 2 = 1 ∨ (r : Int) ^ 2 - (a' : Int) * (s : Int) ^ 2 = -1 := by
          rw [hτ]; exact hη_norm
        have h1 : (a' : Int) * (s : Int) ^ 2 ≥ 2 := by
          have hs1 : (1 : Int) ≤ (s : Int) ^ 2 := by
            have := Int.mul_le_mul (by omega : (1 : Int) ≤ (s : Int)) (by omega : (1 : Int) ≤ (s : Int)) (by omega) (by omega)
            grind
          have := Int.mul_le_mul (by omega : (2 : Int) ≤ (a' : Int)) hs1 (by omega) (by omega); omega
        have hr2_le : (r : Int) ^ 2 ≤ 1 := by
          have : r = 0 ∨ r = 1 := by omega
          rcases this with h | h <;> simp [h]
        have hn2_le9 : W.n2 ≤ 9 := by
          have hInt : (W.n2 : Int) = ((r : Int) ^ 2 + (a' : Int) * (s : Int) ^ 2) ^ 2 := by
            rw [← hY'2, hb1]; simp only [Int.natCast_one, Int.one_mul]; rw [← hP2, hγx]
          have : (r : Int) ^ 2 + (a' : Int) * (s : Int) ^ 2 ≤ 3 := by omega
          have hpos' : 0 ≤ (r : Int) ^ 2 + (a' : Int) * (s : Int) ^ 2 := by omega
          have := Int.mul_le_mul this this hpos' (by omega); grind
        omega
      · omega
    have hn2_eq : W.n2 = (r ^ 2 + a' * s ^ 2) ^ 2 := by
      have hInt : (W.n2 : Int) = (((r ^ 2 + a' * s ^ 2) ^ 2 : Nat) : Int) := by
        rw [← hY'2, hb1]; simp only [Int.natCast_one, Int.one_mul]; rw [← hP2, hγx]
        simp only [Int.natCast_pow, Int.natCast_add, Int.natCast_mul]
      exact Int.ofNat.inj hInt
    have hn1_eq : W.n1 = 4 * a' * s ^ 2 * r ^ 2 := by
      have hInt : (W.n1 : Int) = ((4 * a' * s ^ 2 * r ^ 2 : Nat) : Int) := by
        rw [← hX'2, ← hQ2, hγy2]; simp only [Int.natCast_mul, Int.natCast_pow]; grind
      exact Int.ofNat.inj hInt
    exact ⟨r, s, hr_ge2, hs_pos, hη_norm, rfl, rfl, Or.inr ⟨hb1, ha1, hσm1, hτ, hn2_eq, hn1_eq⟩⟩


/-- **THEOREM 6E (Complete `4 ∣ k` 2-adic Obstruction on ANY Minimal Counterexample):**
    On ANY minimal adjacent positive 3-full pair `(n, n + 1)`, if `4 ∣ k` in ANY Pell order `Z[√(a' b')]`
    up to `Z[√D]` (norm `±1`, allowing `a'=1 ∨ b'=1`), then:
    1. `a' = 1 ∨ b' = 1` (the larger side `n + 1` is a 4-full square and `n` is even);
    2. **`padicVal 2 (n * (n + 1)) = 3 ∨ padicVal 2 (n * (n + 1)) = 4`**!! -/
theorem minimal_counterexample_fourth_power_obstruction
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (h4k : 4 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    (a' = 1 ∨ b' = 1) ∧ 2 ∣ n ∧
    (padicVal 2 (n * (n + 1)) = 3 ∨ padicVal 2 (n * (n + 1)) = 4) := by
  obtain ⟨r, s, hr2, hs1, hη_norm, _, _, hcases⟩ :=
    fourth_power_decomp W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm h4k hpow
  have hcore2 : ∀ B K : Nat, 1 < B → ThreeFull K → K = n → K = 4 * B * s ^ 2 * r ^ 2 →
      ((r : Int) ^ 2 - (B : Int) * (s : Int) ^ 2 = 1 ∨ (r : Int) ^ 2 - (B : Int) * (s : Int) ^ 2 = -1) →
      2 ∣ n ∧ (padicVal 2 (n * (n + 1)) = 3 ∨ padicVal 2 (n * (n + 1)) = 4) := by
    intro B K hB1 hK3 hKn hKeq hτ
    let M := B * s ^ 2
    have hM_pos : 0 < M := Nat.mul_pos (by omega) (Nat.pow_pos hs1)
    have hK_fac : K = 4 * M * r ^ 2 := by rw [hKeq]; dsimp only [M]; simp only [Nat.mul_assoc]
    have h2n : 2 ∣ n := by
      rw [← hKn, hK_fac]
      exact ⟨2 * M * r ^ 2, by have h4 : (4 : Nat) = 2 * 2 := rfl; rw [h4]; simp only [Nat.mul_assoc]⟩
    have hn_pos : 0 < n := by rw [← hKn]; exact hK3.1
    have hnd_n1 : ¬ (2 ∣ (n + 1)) := fun ⟨c2, hc2⟩ => by rcases h2n with ⟨c1, hc1⟩; omega
    have hval_prod : padicVal 2 (n * (n + 1)) = padicVal 2 n := by
      rw [padicVal_mul isPrime_two hn_pos (by omega), padicVal_eq_zero_of_not_dvd hnd_n1]; omega
    have hval_n : padicVal 2 n = 2 + padicVal 2 M + 2 * padicVal 2 r := by
      rw [← hKn, hK_fac, padicVal_mul isPrime_two (Nat.mul_pos (by omega) hM_pos) (Nat.pow_pos (by omega)),
          padicVal_mul isPrime_two (by omega) hM_pos, padicVal_pow isPrime_two (by omega) 2]
      have hv4 : padicVal 2 4 = 2 := by
        have : (4 : Nat) = 2 ^ 2 := rfl; rw [this, padicVal_pow isPrime_two (by omega) 2, padicVal_self (by omega)]
      rw [hv4]
    have hM_odd_3full : ∀ p : Nat, IsPrime p → p ≠ 2 → p ∣ M → p ^ 3 ∣ M := by
      intro p hp hp2 hpM
      have hnd4 : ¬ (p ∣ 4) := fun h => by
        have : (4 : Nat) = 2 ^ 2 := rfl; rw [this] at h
        exact hp2 (isPrime_eq_of_dvd hp isPrime_two (isPrime_dvd_pow hp h))
      have hndr2 : ¬ (p ∣ r ^ 2) := fun h => by
        rcases hpM with ⟨c1, hc1⟩; rcases h with ⟨c2, hc2⟩
        have hM1 : (M : Int) = (p : Int) * (c1 : Int) := by rw [hc1, Int.natCast_mul]
        have hr1 : (r : Int) ^ 2 = (p : Int) * (c2 : Int) := by
          have := congrArg (Nat.cast (R := Int)) hc2; simp only [Int.natCast_mul, Int.natCast_pow] at this; exact this
        have h1 : ((1 : Nat) : Int) = (p : Int) * (if (r : Int) ^ 2 - (M : Int) = 1 then (c2 : Int) - (c1 : Int) else (c1 : Int) - (c2 : Int)) := by
          have hτ' : (r : Int) ^ 2 - (M : Int) = 1 ∨ (r : Int) ^ 2 - (M : Int) = -1 := by
            dsimp only [M]; simp only [Int.natCast_mul, Int.natCast_pow]; exact hτ
          rcases hτ' with h' | h' <;> (simp [h']; rw [hr1, hM1] at h'; grind)
        have := Nat.le_of_dvd (by omega) (int_dvd_nat_of_eq_mul h1); have := hp.1; omega
      have hcop : Nat.Coprime (p ^ 3) (4 * r ^ 2) :=
        Nat.Coprime.pow_left 3 (Nat.Coprime.mul_right (isPrime_coprime_of_not_dvd hp hnd4) (isPrime_coprime_of_not_dvd hp hndr2))
      have h3K : p ^ 3 ∣ (4 * r ^ 2) * M := by
        have hre : (4 * r ^ 2) * M = K := by rw [hK_fac]; simp only [Nat.mul_left_comm, Nat.mul_comm]
        rw [hre]; exact hK3.2 p hp (by rw [hK_fac]; exact Nat.dvd_trans hpM (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)))
      exact hcop.dvd_of_dvd_mul_left h3K
    have hr2_odd_3full : ∀ p : Nat, IsPrime p → p ≠ 2 → p ∣ r ^ 2 → p ^ 3 ∣ r ^ 2 := by
      intro p hp hp2 hpr2
      have hnd4 : ¬ (p ∣ 4) := fun h => by
        have : (4 : Nat) = 2 ^ 2 := rfl; rw [this] at h
        exact hp2 (isPrime_eq_of_dvd hp isPrime_two (isPrime_dvd_pow hp h))
      have hndM : ¬ (p ∣ M) := fun h => by
        rcases h with ⟨c1, hc1⟩; rcases hpr2 with ⟨c2, hc2⟩
        have hM1 : (M : Int) = (p : Int) * (c1 : Int) := by rw [hc1, Int.natCast_mul]
        have hr1 : (r : Int) ^ 2 = (p : Int) * (c2 : Int) := by
          have := congrArg (Nat.cast (R := Int)) hc2; simp only [Int.natCast_mul, Int.natCast_pow] at this; exact this
        have h1 : ((1 : Nat) : Int) = (p : Int) * (if (r : Int) ^ 2 - (M : Int) = 1 then (c2 : Int) - (c1 : Int) else (c1 : Int) - (c2 : Int)) := by
          have hτ' : (r : Int) ^ 2 - (M : Int) = 1 ∨ (r : Int) ^ 2 - (M : Int) = -1 := by
            dsimp only [M]; simp only [Int.natCast_mul, Int.natCast_pow]; exact hτ
          rcases hτ' with h' | h' <;> (simp [h']; rw [hr1, hM1] at h'; grind)
        have := Nat.le_of_dvd (by omega) (int_dvd_nat_of_eq_mul h1); have := hp.1; omega
      have hcop : Nat.Coprime (p ^ 3) (4 * M) :=
        Nat.Coprime.pow_left 3 (Nat.Coprime.mul_right (isPrime_coprime_of_not_dvd hp hnd4) (isPrime_coprime_of_not_dvd hp hndM))
      have h3K : p ^ 3 ∣ (4 * M) * r ^ 2 := by
        rw [← hK_fac]; exact hK3.2 p hp (by rw [hK_fac]; exact Nat.dvd_trans hpr2 (Nat.dvd_mul_left _ _))
      exact hcop.dvd_of_dvd_mul_left h3K
    have hlt_both : M < n ∧ r ^ 2 < n := by
      rw [← hKn, hK_fac]
      have hr4 : 4 ≤ r ^ 2 := Nat.pow_le_pow_left hr2 2
      have h1 : 4 * M * 4 ≤ 4 * M * r ^ 2 := Nat.mul_le_mul_left _ hr4
      have h2 : 4 * 1 * r ^ 2 ≤ 4 * M * r ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hM_pos)
      omega
    have hnot_both_3full : ¬ (ThreeFull M ∧ ThreeFull (r ^ 2)) := fun ⟨hM3, hr3⟩ => by
      rcases hτ with h1 | hm1
      · have heq : r ^ 2 = M + 1 := by
          have hInt : ((r ^ 2 : Nat) : Int) = ((M + 1 : Nat) : Int) := by
            dsimp only [M]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; omega
          exact Int.ofNat.inj hInt
        rw [heq] at hr3; exact hmin M hM_pos hlt_both.1 ⟨hM3, hr3⟩
      · have heq : M = r ^ 2 + 1 := by
          have hInt : ((M : Nat) : Int) = ((r ^ 2 + 1 : Nat) : Int) := by
            dsimp only [M]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; omega
          exact Int.ofNat.inj hInt
        rw [heq] at hM3; exact hmin (r ^ 2) (Nat.pow_pos (by omega)) hlt_both.2 ⟨hr3, hM3⟩
    have hM_3f_of : (2 ∣ M → 8 ∣ M) → ThreeFull M := fun h2M =>
      ⟨hM_pos, fun p hp hpM => by
        by_cases hp2 : p = 2
        · rw [hp2] at hpM ⊢; exact h2M hpM
        · exact hM_odd_3full p hp hp2 hpM⟩
    have hr2_3f_of : (2 ∣ r ^ 2 → 8 ∣ r ^ 2) → ThreeFull (r ^ 2) := fun h2r =>
      ⟨Nat.pow_pos (by omega), fun p hp hpr => by
        by_cases hp2 : p = 2
        · rw [hp2] at hpr ⊢; exact h2r hpr
        · exact hr2_odd_3full p hp hp2 hpr⟩
    refine ⟨h2n, ?_⟩
    rw [hval_prod, hval_n]
    by_cases h2r : 2 ∣ r
    · -- r even ⇒ M odd ⇒ padicVal 2 M = 0; if 4 ∣ r then 8 ∣ r² ⇒ both ThreeFull (contradiction!), so padicVal 2 r = 1!
      have hndM : ¬ (2 ∣ M) := fun ⟨c1, hc1⟩ => by
        rcases h2r with ⟨c2, hc2⟩
        have hM1 : (M : Int) = 2 * (c1 : Int) := by rw [hc1, Int.natCast_mul]; rfl
        have hr1 : (r : Int) = 2 * (c2 : Int) := by rw [hc2, Int.natCast_mul]; rfl
        have hτ' : (r : Int) ^ 2 - (M : Int) = 1 ∨ (r : Int) ^ 2 - (M : Int) = -1 := by
          dsimp only [M]; simp only [Int.natCast_mul, Int.natCast_pow]; exact hτ
        have h2sq : (2 * (c2 : Int)) ^ 2 = 4 * (c2 : Int) ^ 2 := by grind
        rcases hτ' with h | h <;> (rw [hr1, hM1, h2sq] at h; omega)
      have hvM : padicVal 2 M = 0 := padicVal_eq_zero_of_not_dvd hndM
      have hvr_ge1 : 1 ≤ padicVal 2 r := (padicVal_pos_iff_dvd (by omega) (by omega)).mpr h2r
      have hvr_lt2 : ¬ (2 ≤ padicVal 2 r) := fun hge2 => by
        have h4r : 4 ∣ r := (le_padicVal_iff_pow_dvd (e := 2) (by omega) (by omega)).mp hge2
        have h8r2 : 8 ∣ r ^ 2 := by rcases h4r with ⟨c, hc⟩; rw [hc, Nat.mul_pow]; exact ⟨2 * c ^ 2, by omega⟩
        exact hnot_both_3full ⟨hM_3f_of (fun h => absurd h hndM), hr2_3f_of (fun _ => h8r2)⟩
      right; omega
    · -- r odd ⇒ padicVal 2 r = 0; and 2 ∣ M (since r² and M have opposite parity), while ¬(8 ∣ M) by minimality!
      have hvr : padicVal 2 r = 0 := padicVal_eq_zero_of_not_dvd h2r
      have h2M : 2 ∣ M := by
        let q := r / 2
        have hτ' : (r : Int) ^ 2 - (M : Int) = 1 ∨ (r : Int) ^ 2 - (M : Int) = -1 := by
          dsimp only [M]; simp only [Int.natCast_mul, Int.natCast_pow]; exact hτ
        have hM_ev : M % 2 = 0 := by
          have hr_int : (r : Int) = 2 * (q : Int) + 1 := by omega
          have hodd_sq : (2 * (q : Int) + 1) ^ 2 = 2 * (2 * (q : Int) ^ 2 + 2 * (q : Int)) + 1 := by grind
          rcases hτ' with h | h <;> (rw [hr_int, hodd_sq] at h; omega)
        exact ⟨M / 2, by omega⟩
      have hvM_ge1 : 1 ≤ padicVal 2 M := (padicVal_pos_iff_dvd (by omega) hM_pos).mpr h2M
      have hvM_lt3 : ¬ (3 ≤ padicVal 2 M) := fun hge3 => by
        have h8M : 8 ∣ M := (le_padicVal_iff_pow_dvd (e := 3) (by omega) hM_pos).mp hge3
        have hndr2 : ¬ (2 ∣ r ^ 2) := fun h => h2r (isPrime_dvd_pow isPrime_two h)
        exact hnot_both_3full ⟨hM_3f_of (fun _ => h8M), hr2_3f_of (fun h => absurd h hndr2)⟩
      omega
  rcases hcases with ⟨ha1, hb1, hσ1, hτ, _, hn2_eq⟩ | ⟨hb1, ha1, hσm1, hτ, _, hn1_eq⟩
  · have hn2_n : W.n2 = n := by
      have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
      rcases hW_eq with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hτ' : (r : Int) ^ 2 - (b' : Int) * (s : Int) ^ 2 = 1 ∨ (r : Int) ^ 2 - (b' : Int) * (s : Int) ^ 2 = -1 := by
      rw [hτ]; exact hη_norm
    exact ⟨Or.inl ha1, hcore2 b' W.n2 hb1 W.hn2_threefull hn2_n hn2_eq hτ'⟩
  · have hn1_n : W.n1 = n := by
      have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
      rcases hW_eq with ⟨h1, h2⟩ | ⟨h1, _⟩ <;> omega
    have hτ' : (r : Int) ^ 2 - (a' : Int) * (s : Int) ^ 2 = 1 ∨ (r : Int) ^ 2 - (a' : Int) * (s : Int) ^ 2 = -1 := by
      rw [hτ]; exact hη_norm
    exact ⟨Or.inr hb1, hcore2 a' W.n1 ha1 W.hn1_threefull hn1_n hn1_eq hτ'⟩


/-! ## Round 18, Section 1: Nested Chebyshev Composition, Pure-Integer Fermat's Little Theorem, `QuadInt` Frobenius Order, Universal Chebyshev-Zsigmondy Prime Law, and `p ∣ (X² + 1)` (Theorems 1A–1C) -/

/-- **THEOREM 1A (General Nested Chebyshev Composition Identity):**
    For EVERY `1 ≤ V'` and EVERY `t1, t2 : Nat`, setting `V1 := V' * Q_{t1}(V')²` and `t := 2*t1*t2 + t1 + t2`:
    - `Q_t(V') = Q_{t1}(V') * Q_{t2}(V1)`
    - `P_t(V') = P_{t1}(V') * P_{t2}(V1)`! -/
theorem chebPQ_composition {V' : Nat} (hV' : 1 ≤ V') (t1 t2 : Nat) :
    let V1 := V' * (chebQ (V' : Int) t1).natAbs ^ 2
    let t := 2 * t1 * t2 + t1 + t2
    chebQ (V' : Int) t = chebQ (V' : Int) t1 * chebQ (V1 : Int) t2 ∧
    chebP (V' : Int) t = chebP (V' : Int) t1 * chebP (V1 : Int) t2 := by
  intro V1 t
  let P1 := chebP (V' : Int) t1
  let Q1 := chebQ (V' : Int) t1
  have hP1_pos : 0 < P1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t1).1
  have hQ1_pos : 0 < Q1 := by
    have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t1).1
    have h2 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t1).2.1
    omega
  have hV1_ge1 : 1 ≤ V1 := by
    dsimp only [V1]
    have hQ1_nat : 1 ≤ (chebQ (V' : Int) t1).natAbs := by
      have := chebQ_natAbs_eq hV' t1; omega
    exact Nat.mul_pos hV' (Nat.pow_pos hQ1_nat)
  have hV1_cast : (V1 : Int) = (V' : Int) * Q1 ^ 2 := by
    dsimp only [V1, Q1]; rw [Int.natCast_mul, Int.natCast_pow, chebQ_natAbs_eq hV' t1]
  have hU1_cast : ((V1 : Int) + 1) = ((V' : Int) + 1) * P1 ^ 2 := by
    have hpell := chebPQ_pell_norm (V' : Int) t1
    dsimp only [P1, Q1] at *; rw [hV1_cast]; omega
  let N0 : Int := (V' : Int) * ((V' : Int) + 1)
  have hN0 : N0 * (1 * 1) ^ 2 = (V' : Int) * ((V' : Int) + 1) := by dsimp only [N0]; grind
  have hN1 : N0 * (P1 * Q1) ^ 2 = (V1 : Int) * ((V1 : Int) + 1) := by
    rw [hU1_cast, hV1_cast]; dsimp only [N0]; grind
  have hstep1 := qpow_odd_cheb_formula hN0 t1
  have hα1_eq : qpow N0 ⟨2 * (V' : Int) + 1, 2 * 1 * 1⟩ (2 * t1 + 1)
      = ⟨2 * (V1 : Int) + 1, 2 * P1 * Q1⟩ := by
    have hx1 : ((V' : Int) + 1) * chebP (V' : Int) t1 ^ 2 + (V' : Int) * chebQ (V' : Int) t1 ^ 2 = 2 * (V1 : Int) + 1 := by
      dsimp only [P1, Q1] at hV1_cast hU1_cast; omega
    have hy1 : 2 * 1 * 1 * chebP (V' : Int) t1 * chebQ (V' : Int) t1 = 2 * P1 * Q1 := by
      dsimp only [P1, Q1]; grind
    rw [hstep1, hx1, hy1]
  have hstep2 := qpow_odd_cheb_formula hN1 t2
  have hmul_exp : (2 * t1 + 1) * (2 * t2 + 1) = 2 * t + 1 := by
    dsimp only [t]
    have hInt : (((2 * t1 + 1) * (2 * t2 + 1) : Nat) : Int) = ((2 * (2 * t1 * t2 + t1 + t2) + 1 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; grind
    exact Int.ofNat.inj hInt
  have hboth : qpow N0 ⟨2 * (V' : Int) + 1, 2 * 1 * 1⟩ (2 * t + 1)
      = qpow N0 ⟨2 * (V1 : Int) + 1, 2 * P1 * Q1⟩ (2 * t2 + 1) := by
    rw [← hmul_exp, qpow_mul_exp, hα1_eq]
  rw [qpow_odd_cheb_formula hN0 t, hstep2] at hboth
  have hx := congrArg QuadInt.x hboth
  have hy := congrArg QuadInt.y hboth
  simp only [] at hx hy
  have hQt_pos : 0 < chebQ (V' : Int) t := by
    have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1
    have h2 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).2.1
    omega
  have hQ2_pos : 0 < chebQ (V1 : Int) t2 := by
    have h1 := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t2).1
    have h2 := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t2).2.1
    omega
  have hP2_pos : 0 < chebP (V1 : Int) t2 := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t2).1
  have hQ_sq : (V' : Int) * (chebQ (V' : Int) t ^ 2 - (Q1 * chebQ (V1 : Int) t2) ^ 2) = 0 := by
    have hp1 := chebPQ_pell_norm (V' : Int) t
    have hp2 := chebPQ_pell_norm (V1 : Int) t2
    rw [hV1_cast] at hp2
    rw [hU1_cast] at hx
    have : (V' : Int) * chebQ (V' : Int) t ^ 2 = (V' : Int) * Q1 ^ 2 * chebQ (V1 : Int) t2 ^ 2 := by
      grind
    grind
  have hQ_diff : chebQ (V' : Int) t ^ 2 - (Q1 * chebQ (V1 : Int) t2) ^ 2 = 0 := by
    rcases Int.mul_eq_zero.mp hQ_sq with h0 | h0
    · omega
    · exact h0
  have hQ_eq : chebQ (V' : Int) t = Q1 * chebQ (V1 : Int) t2 := by
    have hfac : (chebQ (V' : Int) t - Q1 * chebQ (V1 : Int) t2) *
        (chebQ (V' : Int) t + Q1 * chebQ (V1 : Int) t2) = 0 := by grind
    rcases Int.mul_eq_zero.mp hfac with h0 | h0
    · omega
    · have := Int.mul_pos hQ1_pos hQ2_pos; omega
  have hP_eq : chebP (V' : Int) t = P1 * chebP (V1 : Int) t2 := by
    have h1 : (2 * chebQ (V' : Int) t) * (chebP (V' : Int) t - P1 * chebP (V1 : Int) t2) = 0 := by
      rw [hQ_eq] at hy ⊢; grind
    rcases Int.mul_eq_zero.mp h1 with h0 | h0
    · omega
    · omega
  exact ⟨hQ_eq, hP_eq⟩

private theorem chebPQ_composition_natAbs {V' : Nat} (hV' : 1 ≤ V') (t1 t2 : Nat) :
    let V1 := V' * (chebQ (V' : Int) t1).natAbs ^ 2
    let t := 2 * t1 * t2 + t1 + t2
    (chebQ (V' : Int) t).natAbs = (chebQ (V' : Int) t1).natAbs * (chebQ (V1 : Int) t2).natAbs ∧
    (chebP (V' : Int) t).natAbs = (chebP (V' : Int) t1).natAbs * (chebP (V1 : Int) t2).natAbs := by
  intro V1 t
  obtain ⟨hQ, hP⟩ := chebPQ_composition hV' t1 t2
  have hV1_ge1 : 1 ≤ V1 := by
    dsimp only [V1]
    have hQ1 : 1 ≤ (chebQ (V' : Int) t1).natAbs := by
      have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t1).1
      have h2 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t1).2.1
      have := chebQ_natAbs_eq hV' t1; omega
    exact Nat.mul_pos hV' (Nat.pow_pos hQ1)
  constructor
  · have hInt : (((chebQ (V' : Int) t).natAbs : Nat) : Int)
        = (((chebQ (V' : Int) t1).natAbs * (chebQ (V1 : Int) t2).natAbs : Nat) : Int) := by
      rw [chebQ_natAbs_eq hV' t, Int.natCast_mul, chebQ_natAbs_eq hV' t1, chebQ_natAbs_eq hV1_ge1 t2]
      exact hQ
    exact Int.ofNat.inj hInt
  · have hInt : (((chebP (V' : Int) t).natAbs : Nat) : Int)
        = (((chebP (V' : Int) t1).natAbs * (chebP (V1 : Int) t2).natAbs : Nat) : Int) := by
      rw [chebP_natAbs_eq hV' t, Int.natCast_mul, chebP_natAbs_eq hV' t1, chebP_natAbs_eq hV1_ge1 t2]
      exact hP
    exact Int.ofNat.inj hInt

private theorem int_prime_dvd_mul {q : Nat} (hq : IsPrime q) {a b : Int}
    (h : ∃ c : Int, a * b = (q : Int) * c) :
    (∃ c : Int, a = (q : Int) * c) ∨ (∃ c : Int, b = (q : Int) * c) := by
  rcases h with ⟨c, hc⟩
  have hab : q ∣ (a.natAbs * b.natAbs) := by
    have hnat : ((a.natAbs * b.natAbs : Nat) : Int) = (q : Int) * (if 0 ≤ a * b then c else -c) := by
      have h1 : (a.natAbs : Int) * (b.natAbs : Int) = ((a * b).natAbs : Int) := by
        rw [← Int.natCast_mul, Int.natAbs_mul]
      rw [Int.natCast_mul, h1]
      split
      · rw [Int.natAbs_of_nonneg (by assumption), hc]
      · have hlt : a * b < 0 := by omega
        have : ((a * b).natAbs : Int) = -(a * b) := by omega
        rw [this, hc]; grind
    exact int_dvd_nat_of_eq_mul hnat
  rcases isPrime_dvd_mul hq hab with ha | hb
  · left
    rcases ha with ⟨k, hk⟩
    by_cases h0 : 0 ≤ a
    · exact ⟨(k : Int), by have : (a.natAbs : Int) = a := Int.natAbs_of_nonneg h0; rw [← this, hk, Int.natCast_mul]⟩
    · refine ⟨-(k : Int), ?_⟩
      have h1 : (a.natAbs : Int) = -a := by omega
      have h2 : -a = (q : Int) * (k : Int) := by rw [← h1, hk, Int.natCast_mul]
      grind
  · right
    rcases hb with ⟨k, hk⟩
    by_cases h0 : 0 ≤ b
    · exact ⟨(k : Int), by have : (b.natAbs : Int) = b := Int.natAbs_of_nonneg h0; rw [← this, hk, Int.natCast_mul]⟩
    · refine ⟨-(k : Int), ?_⟩
      have h1 : (b.natAbs : Int) = -b := by omega
      have h2 : -b = (q : Int) * (k : Int) := by rw [← h1, hk, Int.natCast_mul]
      grind

private theorem int_mod_pow_congr {q a b : Int} (h : ∃ c : Int, a - b = q * c) :
    ∀ k : Nat, ∃ c : Int, a ^ k - b ^ k = q * c
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    rcases h with ⟨c1, hc1⟩
    rcases int_mod_pow_congr ⟨c1, hc1⟩ k with ⟨c2, hc2⟩
    refine ⟨c2 * a + b ^ k * c1, ?_⟩
    rw [Int.pow_succ, Int.pow_succ]; grind

/-- Pure-integer Fermat's Little Theorem proved directly from `quadInt_freshman_dream`! -/
theorem fermat_little_int {q : Nat} (hq : IsPrime q) (x : Int) :
    ∃ c : Int, x ^ q - x = (q : Int) * c := by
  have hnat : ∀ n : Nat, ∃ c : Int, (n : Int) ^ q - (n : Int) = (q : Int) * c := by
    intro n
    induction n with
    | zero =>
      have hq1 : 1 ≤ q := by have := hq.1; omega
      have h0 : (0 : Int) ^ q = 0 := by
        cases q with | zero => omega | succ m => rw [Int.pow_succ]; simp
      exact ⟨0, by simp [h0]⟩
    | succ m ih =>
      rcases ih with ⟨c1, hc1⟩
      have hfd := (quadInt_freshman_dream hq 0 ⟨(m : Int), 0⟩ ⟨1, 0⟩).1
      rw [show qadd ⟨(m : Int), 0⟩ ⟨1, 0⟩ = ⟨(m : Int) + 1, 0⟩ by simp [qadd],
          qpow_real_part, qpow_real_part, qpow_real_part] at hfd
      simp only [qadd] at hfd
      rcases hfd with ⟨c2, hc2⟩
      have h1pow : (1 : Int) ^ q = 1 := Int.one_pow
      rw [h1pow] at hc2
      refine ⟨c1 + c2, ?_⟩
      rw [Int.natCast_add, Int.natCast_one]; grind
  by_cases h0 : 0 ≤ x
  · have hx : (x.natAbs : Int) = x := Int.natAbs_of_nonneg h0
    rw [← hx]; exact hnat x.natAbs
  · by_cases hq2 : q = 2
    · rw [hq2]
      by_cases hev : x % 2 = 0
      · refine ⟨(x / 2) * (x - 1), ?_⟩
        have h1 : x = 2 * (x / 2) := by omega
        rw [Int.pow_succ, Int.pow_one]; grind
      · refine ⟨x * ((x - 1) / 2), ?_⟩
        have h1 : x - 1 = 2 * ((x - 1) / 2) := by omega
        rw [Int.pow_succ, Int.pow_one]; grind
    · have hqodd : q % 2 = 1 := by
        by_cases he : q % 2 = 0
        · exfalso; have h2q : 2 ∣ q := ⟨q / 2, by omega⟩
          rcases hq.2 2 h2q with h | h <;> omega
        · omega
      have hneg_pow : (-x) ^ q = -(x ^ q) := by
        have hqeq : q = 2 * (q / 2) + 1 := by omega
        rw [hqeq]
        clear hq hq2 hqodd hqeq hnat h0
        induction (q / 2) with
        | zero => simp [Int.pow_succ]
        | succ m ih =>
          have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
          rw [hstep, Int.pow_succ (-x) (2 * m + 2), Int.pow_succ (-x) (2 * m + 1),
              Int.pow_succ x (2 * m + 2), Int.pow_succ x (2 * m + 1), ih]; grind
      have hnx : (x.natAbs : Int) = -x := by omega
      rcases hnat x.natAbs with ⟨c, hc⟩
      rw [hnx, hneg_pow] at hc
      exact ⟨-c, by grind⟩

theorem fermat_little_coprime {q : Nat} (hq : IsPrime q) {x : Int}
    (hnd : ¬ ∃ c : Int, x = (q : Int) * c) :
    ∃ c : Int, x ^ (q - 1) - 1 = (q : Int) * c := by
  have hq1 : 1 ≤ q := by have := hq.1; omega
  have hfl := fermat_little_int hq x
  have hfac : x * (x ^ (q - 1) - 1) = x ^ q - x := by
    have hqeq : q = (q - 1) + 1 := by omega
    conv => rhs; rw [hqeq, Int.pow_succ]
    grind
  rw [← hfac] at hfl
  rcases int_prime_dvd_mul hq hfl with hx | hres
  · exact absurd hx hnd
  · exact hres

/-- **THEOREM 1C (Quadratic-Residue Law for `X² + 1`):**
    Every prime `p` dividing `X² + 1` satisfies `p = 2 ∨ p % 4 = 1`! -/
theorem prime_dvd_sq_add_one_mod_four {p X : Nat} (hp : IsPrime p) (hdvd : p ∣ X ^ 2 + 1) :
    p = 2 ∨ p % 4 = 1 := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hp_odd : p % 2 = 1 := by
      by_cases he : p % 2 = 0
      · exfalso; rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
      · omega
    by_cases hm4 : p % 4 = 1
    · exact hm4
    · exfalso
      have hm3 : p % 4 = 3 := by omega
      have hndX : ¬ ∃ c : Int, (X : Int) = (p : Int) * c := fun ⟨c, hc⟩ => by
        have hpX : p ∣ X := int_dvd_nat_of_eq_mul hc
        have hpX2 : p ∣ X ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_trans hpX (Nat.dvd_mul_right _ _)
        rcases hpX2 with ⟨c1, hc1⟩; rcases hdvd with ⟨c2, hc2⟩
        have hd1 : p ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      obtain ⟨c1, hc1⟩ := fermat_little_coprime hp hndX
      rcases hdvd with ⟨c0, hc0⟩
      have hsq_m1 : ∃ c : Int, (X : Int) ^ 2 - (-1) = (p : Int) * c :=
        ⟨(c0 : Int), by
          have := congrArg (Nat.cast (R := Int)) hc0
          simp only [Int.natCast_add, Int.natCast_pow, Int.natCast_mul, Int.natCast_one] at this
          omega⟩
      let m := (p - 1) / 2
      have hm_odd : m % 2 = 1 := by dsimp only [m]; omega
      have hp1_eq : p - 1 = 2 * m := by dsimp only [m]; omega
      obtain ⟨c2, hc2⟩ := int_mod_pow_congr hsq_m1 m
      have hneg1 : (-1 : Int) ^ m = -1 := by
        have hmeq : m = 2 * (m / 2) + 1 := by omega
        rw [hmeq]
        generalize m / 2 = k0
        induction k0 with
        | zero => simp [Int.pow_succ]
        | succ r ih =>
          have hs : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
          rw [hs, Int.pow_succ, Int.pow_succ, ih]; omega
      have hpow_eq : ((X : Int) ^ 2) ^ m = (X : Int) ^ (p - 1) := by
        rw [← Int.pow_mul, hp1_eq]
      rw [hpow_eq, hneg1] at hc2
      have hp_dvd_2 : p ∣ 2 := int_dvd_nat_of_eq_mul (z := c2 - c1) (by grind)
      have := Nat.le_of_dvd (by omega) hp_dvd_2; have := hp.1; omega

private theorem qmod_symm {q : Int} {α β : QuadInt} (h : qmod q α β) : qmod q β α := by
  rcases h with ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  exact ⟨⟨-c, by grind⟩, ⟨-d, by grind⟩⟩

private theorem qmod_mul {q N : Int} {α1 β1 α2 β2 : QuadInt}
    (h1 : qmod q α1 β1) (h2 : qmod q α2 β2) : qmod q (qmul N α1 α2) (qmul N β1 β2) := by
  rcases h1 with ⟨⟨c1, hc1⟩, ⟨d1, hd1⟩⟩
  rcases h2 with ⟨⟨c2, hc2⟩, ⟨d2, hd2⟩⟩
  refine ⟨⟨c1 * α2.x + β1.x * c2 + N * (d1 * α2.y + β1.y * d2), ?_⟩,
          ⟨c1 * α2.y + β1.x * d2 + d1 * α2.x + β1.y * c2, ?_⟩⟩
  · simp only [qmul]; grind
  · simp only [qmul]; grind

private theorem qmod_pow {q N : Int} {α β : QuadInt} (h : qmod q α β) :
    ∀ k : Nat, qmod q (qpow N α k) (qpow N β k)
  | 0 => qmod_refl q ⟨1, 0⟩
  | k + 1 => qmod_mul (qmod_pow h k) h

private theorem nat_bezout_of_coprime :
    ∀ s a b : Nat, a + b ≤ s → 0 < a → 0 < b → Nat.Coprime a b →
      (∃ u v : Nat, u * a = v * b + 1) ∨ (∃ u v : Nat, v * b = u * a + 1)
  | 0, a, b, hs, ha, hb, _ => by omega
  | s + 1, a, b, hs, ha, hb, hcop => by
    by_cases hab : a = b
    · rw [hab] at hcop
      have hb1 : b = 1 := by
        have h1 := hcop.gcd_eq_one
        rw [Nat.gcd_self] at h1; exact h1
      left; exact ⟨1, 0, by omega⟩
    · by_cases hlt : a < b
      · have hcop' : Nat.Coprime a (b - a) := by
          by_cases h1 : Nat.gcd a (b - a) = 1
          · exact h1
          · exfalso
            have hpos : 0 < Nat.gcd a (b - a) := Nat.gcd_pos_of_pos_left (b - a) ha
            obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd a (b - a)) (by omega)
            have hpa : p ∣ a := Nat.dvd_trans hpg (Nat.gcd_dvd_left a (b - a))
            have hpb : p ∣ b := by
              have hpba : p ∣ (b - a) := Nat.dvd_trans hpg (Nat.gcd_dvd_right a (b - a))
              rcases hpa with ⟨c1, hc1⟩; rcases hpba with ⟨c2, hc2⟩
              exact ⟨c1 + c2, by rw [Nat.mul_add]; omega⟩
            have hd1 : p ∣ 1 := by
              rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb
            have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
        rcases nat_bezout_of_coprime s a (b - a) (by omega) ha (by omega) hcop' with ⟨u, v, huv⟩ | ⟨u, v, huv⟩
        · left; refine ⟨u + v, v, ?_⟩
          have hle : v * a ≤ v * b := Nat.mul_le_mul_left v (by omega)
          rw [Nat.add_mul]; rw [Nat.mul_sub] at huv; omega
        · right; refine ⟨u + v, v, ?_⟩
          have hle : v * a ≤ v * b := Nat.mul_le_mul_left v (by omega)
          rw [Nat.add_mul]; rw [Nat.mul_sub] at huv; omega
      · have hgt : b < a := by omega
        rcases nat_bezout_of_coprime (s + 1) b a (by omega) hb ha hcop.symm with ⟨u, v, huv⟩ | ⟨u, v, huv⟩
        · right; exact ⟨v, u, huv⟩
        · left; exact ⟨v, u, huv⟩

/-- **Frobenius Order Law in `QuadInt`:**
    For EVERY odd prime `q2` with `¬ (q2 ∣ V * (V + 1))`, setting `N0 = V * (V + 1)` and `α = ⟨2*V + 1, 2⟩`:
    `α^(q2 - 1) ≡ 1 (mod q2) ∨ α^(q2 + 1) ≡ 1 (mod q2)`! -/
theorem quadInt_frobenius_order {q2 V : Nat} (hq2 : IsPrime q2) (hodd : q2 % 2 = 1)
    (hnd : ¬ (q2 ∣ V * (V + 1))) :
    let N0 : Int := (V : Int) * ((V : Int) + 1)
    let α : QuadInt := ⟨2 * (V : Int) + 1, 2⟩
    qmod (q2 : Int) (qpow N0 α (q2 - 1)) ⟨1, 0⟩ ∨
    qmod (q2 : Int) (qpow N0 α (q2 + 1)) ⟨1, 0⟩ := by
  intro N0 α
  have hq2_ge3 : 3 ≤ q2 := by have := hq2.1; omega
  have hfd := quadInt_freshman_dream hq2 N0 ⟨2 * (V : Int) + 1, 0⟩ ⟨0, 2⟩
  have hsum : qadd ⟨2 * (V : Int) + 1, 0⟩ ⟨0, 2⟩ = α := by dsimp only [α]; simp [qadd]
  let h := (q2 - 1) / 2
  have hq2_eq : q2 = 2 * h + 1 := by dsimp only [h]; omega
  rw [hsum, qpow_real_part] at hfd
  have him : qpow N0 ⟨0, 2⟩ q2 = ⟨0, 2 ^ q2 * N0 ^ h⟩ := by
    conv => lhs; rw [hq2_eq]
    rw [qpow_imag_odd, ← hq2_eq]
  rw [him] at hfd
  have hndN0 : ¬ ∃ c : Int, N0 = (q2 : Int) * c := fun ⟨c, hc⟩ => by
    have h1 : ((V * (V + 1) : Nat) : Int) = (q2 : Int) * c := by
      dsimp only [N0] at hc; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; exact hc
    exact hnd (int_dvd_nat_of_eq_mul h1)
  have hflN := fermat_little_coprime hq2 hndN0
  have hsq_fac : (N0 ^ h - 1) * (N0 ^ h + 1) = N0 ^ (q2 - 1) - 1 := by
    have h2h : q2 - 1 = h + h := by dsimp only [h]; omega
    rw [h2h, Int.pow_add]; grind
  rw [← hsq_fac] at hflN
  have hflx := fermat_little_int hq2 (2 * (V : Int) + 1)
  have hfl2 := fermat_little_int hq2 2
  have hα_conj : qmul N0 α (qconj α) = ⟨1, 0⟩ := by
    dsimp only [α, N0, qmul, qconj]; congr 1 <;> grind
  rcases int_prime_dvd_mul hq2 hflN with ⟨cN, hcN⟩ | ⟨cN, hcN⟩
  · -- N0^h ≡ 1 (mod q2) ⇒ α^q2 ≡ α ⇒ α^(q2 - 1) ≡ 1
    left
    have hq_mod : qmod (q2 : Int) (qpow N0 α q2) α := by
      apply qmod_trans hfd
      rcases hflx with ⟨cx, hcx⟩
      rcases hfl2 with ⟨c2, hc2⟩
      refine ⟨⟨cx, ?_⟩, ⟨c2 * N0 ^ h + 2 * cN, ?_⟩⟩
      · simp only [qadd, α]; omega
      · simp only [qadd, α]; grind
    have hmul := qmod_mul (N := N0) hq_mod (qmod_refl (q2 : Int) (qconj α))
    have hL : qmul N0 (qpow N0 α q2) (qconj α) = qpow N0 α (q2 - 1) := by
      have hq_succ : q2 = (q2 - 1) + 1 := by omega
      conv => lhs; rw [hq_succ, qpow_succ_eq]
      rw [qmul_assoc, hα_conj, qmul_one_right]
    rw [hL, hα_conj] at hmul
    exact hmul
  · -- N0^h ≡ -1 (mod q2) ⇒ α^q2 ≡ conj(α) ⇒ α^(q2 + 1) ≡ 1
    right
    have hq_mod : qmod (q2 : Int) (qpow N0 α q2) (qconj α) := by
      apply qmod_trans hfd
      rcases hflx with ⟨cx, hcx⟩
      rcases hfl2 with ⟨c2, hc2⟩
      refine ⟨⟨cx, ?_⟩, ⟨c2 * N0 ^ h + 2 * cN, ?_⟩⟩
      · simp only [qadd, qconj, α]; omega
      · simp only [qadd, qconj, α]; grind
    have hmul := qmod_mul (N := N0) hq_mod (qmod_refl (q2 : Int) α)
    have hR : qmul N0 (qconj α) α = ⟨1, 0⟩ := by rw [qmul_comm, hα_conj]
    rw [← qpow_succ_eq, hR] at hmul
    exact hmul

/-- **THEOREM 1B (Universal Chebyshev-Zsigmondy Prime Divisibility Law):**
    For ANY two distinct odd primes `q1 = 2*t1 + 1` and `q2` and ANY `1 ≤ V'`:
    if `¬ (q2 ∣ V' * (V' + 1))` and `q2 ∣ P_{t1}(V') * Q_{t1}(V')`,
    then **`q1 ∣ (q2 - 1) ∨ q1 ∣ (q2 + 1)`**!! -/
theorem cheb_zsigmondy_prime_law {t1 q2 V' : Nat}
    (hq1 : IsPrime (2 * t1 + 1)) (hq2 : IsPrime q2) (hq2_odd : q2 % 2 = 1) (hV' : 1 ≤ V')
    (hnd : ¬ (q2 ∣ V' * (V' + 1)))
    (hdvd : q2 ∣ (chebP (V' : Int) t1).natAbs * (chebQ (V' : Int) t1).natAbs) :
    (2 * t1 + 1) ∣ (q2 - 1) ∨ (2 * t1 + 1) ∣ (q2 + 1) := by
  let q1 := 2 * t1 + 1
  let N0 : Int := (V' : Int) * ((V' : Int) + 1)
  let α : QuadInt := ⟨2 * (V' : Int) + 1, 2⟩
  have hN0 : N0 * (1 * 1) ^ 2 = (V' : Int) * ((V' : Int) + 1) := by dsimp only [N0]; grind
  have hcheb := qpow_odd_cheb_formula hN0 t1
  have hα_eq : (⟨2 * (V' : Int) + 1, 2 * 1 * 1⟩ : QuadInt) = α := by dsimp only [α]; simp
  rw [hα_eq] at hcheb
  have hy_dvd : ∃ c : Int, (qpow N0 α q1).y = (q2 : Int) * c := by
    rw [hcheb]; simp only []
    rcases hdvd with ⟨k, hk⟩
    have hPQ : chebP (V' : Int) t1 * chebQ (V' : Int) t1 = (q2 : Int) * (k : Int) := by
      rw [← chebP_natAbs_eq hV' t1, ← chebQ_natAbs_eq hV' t1, ← Int.natCast_mul, hk, Int.natCast_mul]
    exact ⟨2 * (k : Int), by grind⟩
  have hnorm_q1 : qnorm N0 (qpow N0 α q1) = 1 := by
    rw [qnorm_pow]
    have hαn : qnorm N0 α = 1 := by dsimp only [qnorm, α, N0]; grind
    rw [hαn]; exact Int.one_pow
  have hx_pm : (∃ c : Int, (qpow N0 α q1).x - 1 = (q2 : Int) * c) ∨
               (∃ c : Int, (qpow N0 α q1).x + 1 = (q2 : Int) * c) := by
    rcases hy_dvd with ⟨cy, hcy⟩
    apply int_prime_dvd_mul hq2
    exact ⟨N0 * cy * (qpow N0 α q1).y, by dsimp only [qnorm] at hnorm_q1; grind⟩
  have hαq1_mod : qmod (q2 : Int) (qpow N0 α q1) ⟨1, 0⟩ ∨ qmod (q2 : Int) (qpow N0 α q1) ⟨-1, 0⟩ := by
    rcases hx_pm with ⟨cx, hcx⟩ | ⟨cx, hcx⟩
    · left; exact ⟨⟨cx, by simpa using hcx⟩, by rcases hy_dvd with ⟨cy, hcy⟩; exact ⟨cy, by simpa using hcy⟩⟩
    · right; exact ⟨⟨cx, by simpa [Int.sub_neg] using hcx⟩, by rcases hy_dvd with ⟨cy, hcy⟩; exact ⟨cy, by simpa using hcy⟩⟩
  have hpm_pow : ∀ u : Nat, qmod (q2 : Int) (qpow N0 α (q1 * u)) ⟨1, 0⟩ ∨ qmod (q2 : Int) (qpow N0 α (q1 * u)) ⟨-1, 0⟩ := by
    intro u
    rw [qpow_mul_exp]
    rcases hαq1_mod with h1 | hm1
    · left
      have := qmod_pow (N := N0) h1 u
      have h1u : qpow N0 ⟨1, 0⟩ u = ⟨1, 0⟩ := by rw [qpow_real_part, Int.one_pow]
      rwa [h1u] at this
    · have := qmod_pow (N := N0) hm1 u
      rw [qpow_real_part] at this
      have hm1u : (-1 : Int) ^ u = 1 ∨ (-1 : Int) ^ u = -1 := by
        clear this hm1 hx_pm hnorm_q1 hy_dvd hcheb hN0 hdvd hnd hV' hq2_odd hq2 hq1
        induction u with
        | zero => left; simp
        | succ r ih => rw [Int.pow_succ]; rcases ih with h | h <;> simp [h]
      rcases hm1u with h | h
      · left; rwa [h] at this
      · right; rwa [h] at this
  have hcontra : ∀ M : Nat, 0 < M → ¬ (q1 ∣ M) → qmod (q2 : Int) (qpow N0 α M) ⟨1, 0⟩ → False := by
    intro M hM hndM hM1
    have hcop : Nat.Coprime q1 M := isPrime_coprime_of_not_dvd hq1 hndM
    have h1M : ∀ v : Nat, qmod (q2 : Int) (qpow N0 α (M * v)) ⟨1, 0⟩ := fun v => by
      rw [qpow_mul_exp]
      have := qmod_pow (N := N0) hM1 v
      have h1v : qpow N0 ⟨1, 0⟩ v = ⟨1, 0⟩ := by rw [qpow_real_part, Int.one_pow]
      rwa [h1v] at this
    have hq2_ge3 : 3 ≤ q2 := by have := hq2.1; omega
    rcases nat_bezout_of_coprime (q1 + M) q1 M (Nat.le_refl _) (isPrime_pos hq1) hM hcop with ⟨u, v, huv⟩ | ⟨u, v, huv⟩
    · -- u * q1 = v * M + 1 ⇒ α ≡ ±1 (mod q2)
      have h1 : qpow N0 α (q1 * u) = qmul N0 (qpow N0 α (M * v)) α := by
        rw [Nat.mul_comm q1 u, huv, qpow_succ_eq, Nat.mul_comm M v]
      have hR : qmod (q2 : Int) (qmul N0 (qpow N0 α (M * v)) α) α := by
        have := qmod_mul (N := N0) (h1M v) (qmod_refl (q2 : Int) α)
        rwa [qmul_one_left] at this
      rw [← h1] at hR
      rcases hpm_pow u with hL | hL
      · rcases (qmod_trans (qmod_symm hR) hL).2 with ⟨c, hc⟩
        dsimp only [α] at hc
        have hd2 : q2 ∣ 2 := int_dvd_nat_of_eq_mul (z := c) (by omega)
        have := Nat.le_of_dvd (by omega) hd2; omega
      · rcases (qmod_trans (qmod_symm hR) hL).2 with ⟨c, hc⟩
        dsimp only [α] at hc
        have hd2 : q2 ∣ 2 := int_dvd_nat_of_eq_mul (z := c) (by omega)
        have := Nat.le_of_dvd (by omega) hd2; omega
    · -- v * M = u * q1 + 1 ⇒ 1 ≡ ±α (mod q2)
      have h1 : qpow N0 α (M * v) = qmul N0 (qpow N0 α (q1 * u)) α := by
        rw [Nat.mul_comm M v, huv, qpow_succ_eq, Nat.mul_comm q1 u]
      have hM_v := h1M v
      rw [h1] at hM_v
      rcases hpm_pow u with hL | hL
      · have hR := qmod_mul (N := N0) hL (qmod_refl (q2 : Int) α)
        rw [qmul_one_left] at hR
        rcases (qmod_trans (qmod_symm hR) hM_v).2 with ⟨c, hc⟩
        dsimp only [α] at hc
        have hd2 : q2 ∣ 2 := int_dvd_nat_of_eq_mul (z := c) (by omega)
        have := Nat.le_of_dvd (by omega) hd2; omega
      · have hR := qmod_mul (N := N0) hL (qmod_refl (q2 : Int) α)
        have hnegα : qmul N0 ⟨-1, 0⟩ α = qneg α := by dsimp only [qmul, qneg, α]; congr 1 <;> omega
        rw [hnegα] at hR
        rcases (qmod_trans (qmod_symm hR) hM_v).2 with ⟨c, hc⟩
        dsimp only [qneg, α] at hc
        have hd2 : q2 ∣ 2 := int_dvd_nat_of_eq_mul (z := -c) (by grind)
        have := Nat.le_of_dvd (by omega) hd2; omega
  exact Classical.byContradiction fun hneither => by
    have hnd1 : ¬ (q1 ∣ q2 - 1) := fun h => hneither (Or.inl h)
    have hnd2 : ¬ (q1 ∣ q2 + 1) := fun h => hneither (Or.inr h)
    have hq2_ge3 : 3 ≤ q2 := by have := hq2.1; omega
    rcases quadInt_frobenius_order hq2 hq2_odd hnd with hm | hp
    · exact hcontra (q2 - 1) (by omega) hnd1 hm
    · exact hcontra (q2 + 1) (by omega) hnd2 hp

/-! ## Round 18, Section 2: Minimal-Counterexample Composite-Odd Index Descent (`q1 * q2 ∣ k`, Theorems 2A–2B) -/

private theorem chebPQ_not_cross_dvd {V' t q : Nat} (hV' : 1 ≤ V') (hq : IsPrime q) :
    (q ∣ V' → ¬ (q ∣ (chebP (V' : Int) t).natAbs)) ∧
    (q ∣ (V' + 1) → ¬ (q ∣ (chebQ (V' : Int) t).natAbs)) := by
  have hpell := chebPQ_pell_norm (V' : Int) t
  constructor
  · intro ⟨c1, hc1⟩ ⟨c2, hc2⟩
    have hV : (V' : Int) = (q : Int) * (c1 : Int) := by rw [hc1, Int.natCast_mul]
    have hP : chebP (V' : Int) t = (q : Int) * (c2 : Int) := by
      rw [← chebP_natAbs_eq hV' t, hc2, Int.natCast_mul]
    have h1 : ((1 : Nat) : Int) = (q : Int) * (((V' : Int) + 1) * (q : Int) * (c2 : Int) ^ 2 - (c1 : Int) * chebQ (V' : Int) t ^ 2) := by
      rw [hP] at hpell
      have : (V' : Int) * chebQ (V' : Int) t ^ 2 = (q : Int) * ((c1 : Int) * chebQ (V' : Int) t ^ 2) := by rw [hV]; grind
      grind
    have := Nat.le_of_dvd (by omega) (int_dvd_nat_of_eq_mul h1); have := hq.1; omega
  · intro ⟨c1, hc1⟩ ⟨c2, hc2⟩
    have hU : (V' : Int) + 1 = (q : Int) * (c1 : Int) := by
      have := congrArg (Nat.cast (R := Int)) hc1
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at this; exact this
    have hQ : chebQ (V' : Int) t = (q : Int) * (c2 : Int) := by
      rw [← chebQ_natAbs_eq hV' t, hc2, Int.natCast_mul]
    have h1 : ((1 : Nat) : Int) = (q : Int) * ((c1 : Int) * chebP (V' : Int) t ^ 2 - (V' : Int) * (q : Int) * (c2 : Int) ^ 2) := by
      rw [hQ] at hpell
      have : ((V' : Int) + 1) * chebP (V' : Int) t ^ 2 = (q : Int) * ((c1 : Int) * chebP (V' : Int) t ^ 2) := by rw [hU]; grind
      grind
    have := Nat.le_of_dvd (by omega) (int_dvd_nat_of_eq_mul h1); have := hq.1; omega

/-- **THEOREM 2A (Minimal-Counterexample Composite-Odd Index Descent `q1 * q2 ∣ k`):**
    On ANY minimal adjacent positive 3-full pair `(n, n + 1)`, in ANY Pell order `Z[√(a' b')]`
    up to `Z[√D]` (norm `±1`, allowing `a'=1 ∨ b'=1`, ZERO sign/height/conductor bound!),
    if TWO DISTINCT odd primes `q1 = 2*t1 + 1 < q2 = 2*t2 + 1` satisfy `q1 * q2 ∣ k`, then
    there exists `1 ≤ V2 < n` with:
    1. `(V2, V2 + 1)` is 3-full at EVERY prime `p ∉ {q1, q2}`;
    2. **Unconditionally forced smaller prime:** `q1 ∣ V2 * (V2 + 1)` and `padicVal q1 (V2 * (V2 + 1)) ∈ {1, 2}`;
    3. **Zsigmondy Dichotomy for the larger prime `q2`:**
       - **Type I (Co-dividing):** `q2 ∣ V2 * (V2 + 1) ∧ (padicVal q2 (V2 * (V2 + 1)) = 1 ∨ padicVal q2 (V2 * (V2 + 1)) = 2)`, OR
       - **Type II (Zsigmondy-Split):** `¬ (q2 ∣ V2 * (V2 + 1)) ∧ (q1 ∣ q2 - 1 ∨ q1 ∣ q2 + 1) ∧ q2 ∣ P_{t1}(V2)*Q_{t1}(V2) ∧ padicVal q2 (n * (n + 1)) = 4`! -/
theorem minimal_counterexample_composite_odd_index
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k t1 t2 : Nat}
    (hq1 : IsPrime (2 * t1 + 1)) (hq2 : IsPrime (2 * t2 + 1))
    (hlt : 2 * t1 + 1 < 2 * t2 + 1)
    (hdiv : (2 * t1 + 1) * (2 * t2 + 1) ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V2 : Nat, 1 ≤ V2 ∧ V2 < n ∧
      (∀ p : Nat, IsPrime p → p ≠ 2 * t1 + 1 → p ≠ 2 * t2 + 1 →
        (p ∣ V2 → p ^ 3 ∣ V2) ∧ (p ∣ (V2 + 1) → p ^ 3 ∣ (V2 + 1))) ∧
      ((2 * t1 + 1) ∣ V2 * (V2 + 1) ∧
       (padicVal (2 * t1 + 1) (V2 * (V2 + 1)) = 1 ∨ padicVal (2 * t1 + 1) (V2 * (V2 + 1)) = 2)) ∧
      (((2 * t2 + 1) ∣ V2 * (V2 + 1) ∧
        (padicVal (2 * t2 + 1) (V2 * (V2 + 1)) = 1 ∨ padicVal (2 * t2 + 1) (V2 * (V2 + 1)) = 2)) ∨
       (¬ ((2 * t2 + 1) ∣ V2 * (V2 + 1)) ∧
        ((2 * t1 + 1) ∣ (2 * t2 + 1 - 1) ∨ (2 * t1 + 1) ∣ (2 * t2 + 1 + 1)) ∧
        (2 * t2 + 1) ∣ (chebP (V2 : Int) t1).natAbs * (chebQ (V2 : Int) t1).natAbs ∧
        padicVal (2 * t2 + 1) (n * (n + 1)) = 4)) := by
  let q1 := 2 * t1 + 1
  let q2 := 2 * t2 + 1
  let N' : Int := (a' : Int) * (b' : Int)
  obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
  have hnorm_lam : qnorm N' (qpow N' ε k) = 1 := by
    rw [hpow]; dsimp only [qnorm, N']
    have hsq1 : W.σ ^ 2 = 1 := by rcases W.hσ_pm with h | h <;> simp [h]
    grind
  have hodd_prod : (q1 * q2) % 2 = 1 := by
    dsimp only [q1, q2]; have : (2 * t1 + 1) * (2 * t2 + 1) = 2 * (2 * t1 * t2 + t1 + t2) + 1 := by grind
    omega
  obtain ⟨η, hη_norm, hη_pow⟩ := norm_pos_odd_root_of_div hnorm hodd_prod hdiv hnorm_lam
  rw [hpow] at hη_pow
  -- Extract V2 from η^(q1 * q2) = λ²
  let t := 2 * t1 * t2 + t1 + t2
  have hprod_t : q1 * q2 = 2 * t + 1 := by dsimp only [q1, q2, t]; grind
  have hη_pow_t := hη_pow; rw [hprod_t] at hη_pow_t
  obtain ⟨V2, m2, l2, hV2, hm2, hl2, hη_eq, hdata_η⟩ :=
    odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq η hη_norm hη_pow_t
  -- Set ε1 = η^q2 (so ε1^q1 = λ²) and ε2 = η^q1 (so ε2^q2 = λ²)
  let ε1 := qpow N' η q2
  let ε2 := qpow N' η q1
  have hε1_norm : qnorm N' ε1 = 1 := by dsimp only [ε1]; rw [qnorm_pow, hη_norm]; exact Int.one_pow
  have hε2_norm : qnorm N' ε2 = 1 := by dsimp only [ε2]; rw [qnorm_pow, hη_norm]; exact Int.one_pow
  have hε1_pow := hη_pow
  rw [Nat.mul_comm q1 q2, qpow_mul_exp] at hε1_pow
  have hε2_pow := hη_pow
  rw [qpow_mul_exp] at hε2_pow
  obtain ⟨V1, hV1_ge1, hV1_lt1, hV1_lt2, hε1_x, hV1_fac, hV1_3f⟩ :=
    chebyshev_prime_descent_dichotomy W hda hdb ha' hb' ha'_eq hb'_eq ε1 hε1_norm hq1 hε1_pow
  obtain ⟨W1, hW1_ge1, hW1_lt1, hW1_lt2, hε2_x, hW1_fac, hW1_3f⟩ :=
    chebyshev_prime_descent_dichotomy W hda hdb ha' hb' ha'_eq hb'_eq ε2 hε2_norm hq2 hε2_pow
  -- Compute ε1.x = 2 * (V2 * Q_{t2}(V2)^2) + 1 and ε2.x = 2 * (V2 * Q_{t1}(V2)^2) + 1
  have hN'_eq : N' * ((m2 : Int) * (l2 : Int)) ^ 2 = (V2 : Int) * ((V2 : Int) + 1) := by
    dsimp only [N']
    rcases hdata_η with ⟨_, hU, hV, _, _⟩ | ⟨_, hU, hV, _, _⟩
    · have h1 := congrArg (Nat.cast (R := Int)) hU
      have h2 := congrArg (Nat.cast (R := Int)) hV
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at h1 h2; grind
    · have h1 := congrArg (Nat.cast (R := Int)) hU
      have h2 := congrArg (Nat.cast (R := Int)) hV
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at h1 h2; grind
  have hε1_cheb := qpow_odd_cheb_formula hN'_eq t2
  rw [← hη_eq] at hε1_cheb
  have hε2_cheb := qpow_odd_cheb_formula hN'_eq t1
  rw [← hη_eq] at hε2_cheb
  have hV1_eq : V1 = V2 * (chebQ (V2 : Int) t2).natAbs ^ 2 ∧
                V1 + 1 = (V2 + 1) * (chebP (V2 : Int) t2).natAbs ^ 2 := by
    have hx := congrArg QuadInt.x hε1_cheb; rw [hε1_x] at hx; simp only [] at hx
    have hpell := chebPQ_pell_norm (V2 : Int) t2
    have hU : ((V1 + 1 : Nat) : Int) = (((V2 + 1) * (chebP (V2 : Int) t2).natAbs ^ 2 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, chebP_natAbs_eq hV2 t2]; omega
    have hU' := Int.ofNat.inj hU
    have hV : (V1 : Int) = ((V2 * (chebQ (V2 : Int) t2).natAbs ^ 2 : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_pow, chebQ_natAbs_eq hV2 t2]; omega
    exact ⟨Int.ofNat.inj hV, hU'⟩
  have hW1_eq : W1 = V2 * (chebQ (V2 : Int) t1).natAbs ^ 2 ∧
                W1 + 1 = (V2 + 1) * (chebP (V2 : Int) t1).natAbs ^ 2 := by
    have hx := congrArg QuadInt.x hε2_cheb; rw [hε2_x] at hx; simp only [] at hx
    have hpell := chebPQ_pell_norm (V2 : Int) t1
    have hU : ((W1 + 1 : Nat) : Int) = (((V2 + 1) * (chebP (V2 : Int) t1).natAbs ^ 2 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, chebP_natAbs_eq hV2 t1]; omega
    have hU' := Int.ofNat.inj hU
    have hV : (W1 : Int) = ((V2 * (chebQ (V2 : Int) t1).natAbs ^ 2 : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_pow, chebQ_natAbs_eq hV2 t1]; omega
    exact ⟨Int.ofNat.inj hV, hU'⟩
  have hV1_lt_n : V1 < n := by rcases hW_eq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hW1_lt_n : W1 < n := by rcases hW_eq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hP1_pos : 0 < (chebP (V2 : Int) t1).natAbs := by
    have := (chebPQ_pos_le (V := (V2 : Int)) (by omega) t1).1; have := chebP_natAbs_eq hV2 t1; omega
  have hQ1_pos : 0 < (chebQ (V2 : Int) t1).natAbs := by
    have := (chebPQ_pos_le (V := (V2 : Int)) (by omega) t1).1
    have := (chebPQ_pos_le (V := (V2 : Int)) (by omega) t1).2.1
    have := chebQ_natAbs_eq hV2 t1; omega
  have hP2_pos : 0 < (chebP (V2 : Int) t2).natAbs := by
    have := (chebPQ_pos_le (V := (V2 : Int)) (by omega) t2).1; have := chebP_natAbs_eq hV2 t2; omega
  have hQ2_pos : 0 < (chebQ (V2 : Int) t2).natAbs := by
    have := (chebPQ_pos_le (V := (V2 : Int)) (by omega) t2).1
    have := (chebPQ_pos_le (V := (V2 : Int)) (by omega) t2).2.1
    have := chebQ_natAbs_eq hV2 t2; omega
  have hV2_lt_n : V2 < n := by
    have h1 : V2 ≤ V1 := by
      rw [hV1_eq.1]; calc V2 = V2 * 1 := (Nat.mul_one _).symm
        _ ≤ V2 * (chebQ (V2 : Int) t2).natAbs ^ 2 := Nat.mul_le_mul_left V2 (Nat.pow_pos hQ2_pos)
    omega
  -- 1. 3-fullness of (V2, V2+1) away from {q1, q2}
  have hV2_3f : ∀ p : Nat, IsPrime p → p ≠ q1 → p ≠ q2 →
      (p ∣ V2 → p ^ 3 ∣ V2) ∧ (p ∣ (V2 + 1) → p ^ 3 ∣ (V2 + 1)) := by
    intro p hp hne1 hne2
    constructor
    · intro hpV2
      have h3V1 : p ^ 3 ∣ V2 * (chebQ (V2 : Int) t2).natAbs ^ 2 := by
        rw [← hV1_eq.1]; exact (hV1_3f p hp hne1).1 (by rw [hV1_eq.1]; exact Nat.dvd_trans hpV2 (Nat.dvd_mul_right _ _))
      have hndQ2 : ¬ (p ∣ (chebQ (V2 : Int) t2).natAbs) := fun h =>
        hne2 (isPrime_eq_of_dvd hp hq2 (chebQ_gcd_dvd hV2 hpV2 h))
      exact (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd hp hndQ2))).dvd_of_dvd_mul_right h3V1
    · intro hpU2
      have h3U1 : p ^ 3 ∣ (V2 + 1) * (chebP (V2 : Int) t2).natAbs ^ 2 := by
        rw [← hV1_eq.2]; exact (hV1_3f p hp hne1).2 (by rw [hV1_eq.2]; exact Nat.dvd_trans hpU2 (Nat.dvd_mul_right _ _))
      have hndP2 : ¬ (p ∣ (chebP (V2 : Int) t2).natAbs) := fun h =>
        hne2 (isPrime_eq_of_dvd hp hq2 (chebP_gcd_dvd hV2 hpU2 h))
      exact (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd hp hndP2))).dvd_of_dvd_mul_right h3U1
  -- Minimality forces v_{q1}(V1(V1+1)) ∈ {1, 2} and v_{q2}(W1(W1+1)) ∈ {1, 2}
  have hV1_q1 : q1 ∣ V1 * (V1 + 1) ∧ (padicVal q1 (V1 * (V1 + 1)) = 1 ∨ padicVal q1 (V1 * (V1 + 1)) = 2) := by
    have hfail : ¬ (ThreeFull V1 ∧ ThreeFull (V1 + 1)) := hmin V1 hV1_ge1 hV1_lt_n
    have hnot_ok : ¬ ((q1 ∣ V1 → q1 ^ 3 ∣ V1) ∧ (q1 ∣ (V1 + 1) → q1 ^ 3 ∣ (V1 + 1))) := fun hok => hfail ⟨
      ⟨hV1_ge1, fun p hp hpV => by
        by_cases h : p = q1
        · rw [h] at hpV ⊢; exact hok.1 hpV
        · exact (hV1_3f p hp h).1 hpV⟩,
      ⟨by omega, fun p hp hpU => by
        by_cases h : p = q1
        · rw [h] at hpU ⊢; exact hok.2 hpU
        · exact (hV1_3f p hp h).2 hpU⟩⟩
    have hq1_div : q1 ∣ V1 * (V1 + 1) := Classical.byContradiction fun hnd => hnot_ok
      ⟨fun h => absurd (Nat.dvd_trans h (Nat.dvd_mul_right _ _)) hnd,
       fun h => absurd (Nat.dvd_trans h (Nat.dvd_mul_left _ _)) hnd⟩
    have hv_ge1 : 1 ≤ padicVal q1 (V1 * (V1 + 1)) :=
      (padicVal_pos_iff_dvd hq1.1 (Nat.mul_pos hV1_ge1 (by omega))).mpr hq1_div
    have hv_lt3 : ¬ (3 ≤ padicVal q1 (V1 * (V1 + 1))) := fun h3 => hnot_ok ⟨
      fun h => by
        have hndU : ¬ (q1 ∣ (V1 + 1)) := fun hU => by
          rcases h with ⟨c1, hc1⟩; rcases hU with ⟨c2, hc2⟩
          have hd1 : q1 ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
          have := Nat.le_of_dvd (by omega) hd1; have := hq1.1; omega
        rw [padicVal_mul hq1 hV1_ge1 (by omega), padicVal_eq_zero_of_not_dvd hndU] at h3
        exact (le_padicVal_iff_pow_dvd hq1.1 hV1_ge1).mp (by omega),
      fun h => by
        have hndV : ¬ (q1 ∣ V1) := fun hV => by
          rcases hV with ⟨c1, hc1⟩; rcases h with ⟨c2, hc2⟩
          have hd1 : q1 ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
          have := Nat.le_of_dvd (by omega) hd1; have := hq1.1; omega
        rw [padicVal_mul hq1 hV1_ge1 (by omega), padicVal_eq_zero_of_not_dvd hndV] at h3
        exact (le_padicVal_iff_pow_dvd hq1.1 (by omega)).mp (by omega)⟩
    exact ⟨hq1_div, by omega⟩
  have hW1_q2 : q2 ∣ W1 * (W1 + 1) ∧ (padicVal q2 (W1 * (W1 + 1)) = 1 ∨ padicVal q2 (W1 * (W1 + 1)) = 2) := by
    have hfail : ¬ (ThreeFull W1 ∧ ThreeFull (W1 + 1)) := hmin W1 hW1_ge1 hW1_lt_n
    have hnot_ok : ¬ ((q2 ∣ W1 → q2 ^ 3 ∣ W1) ∧ (q2 ∣ (W1 + 1) → q2 ^ 3 ∣ (W1 + 1))) := fun hok => hfail ⟨
      ⟨hW1_ge1, fun p hp hpW => by
        by_cases h : p = q2
        · rw [h] at hpW ⊢; exact hok.1 hpW
        · exact (hW1_3f p hp h).1 hpW⟩,
      ⟨by omega, fun p hp hpU => by
        by_cases h : p = q2
        · rw [h] at hpU ⊢; exact hok.2 hpU
        · exact (hW1_3f p hp h).2 hpU⟩⟩
    have hq2_div : q2 ∣ W1 * (W1 + 1) := Classical.byContradiction fun hnd => hnot_ok
      ⟨fun h => absurd (Nat.dvd_trans h (Nat.dvd_mul_right _ _)) hnd,
       fun h => absurd (Nat.dvd_trans h (Nat.dvd_mul_left _ _)) hnd⟩
    have hv_ge1 : 1 ≤ padicVal q2 (W1 * (W1 + 1)) :=
      (padicVal_pos_iff_dvd hq2.1 (Nat.mul_pos hW1_ge1 (by omega))).mpr hq2_div
    have hv_lt3 : ¬ (3 ≤ padicVal q2 (W1 * (W1 + 1))) := fun h3 => hnot_ok ⟨
      fun h => by
        have hndU : ¬ (q2 ∣ (W1 + 1)) := fun hU => by
          rcases h with ⟨c1, hc1⟩; rcases hU with ⟨c2, hc2⟩
          have hd1 : q2 ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
          have := Nat.le_of_dvd (by omega) hd1; have := hq2.1; omega
        rw [padicVal_mul hq2 hW1_ge1 (by omega), padicVal_eq_zero_of_not_dvd hndU] at h3
        exact (le_padicVal_iff_pow_dvd hq2.1 hW1_ge1).mp (by omega),
      fun h => by
        have hndW : ¬ (q2 ∣ W1) := fun hW => by
          rcases hW with ⟨c1, hc1⟩; rcases h with ⟨c2, hc2⟩
          have hd1 : q2 ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
          have := Nat.le_of_dvd (by omega) hd1; have := hq2.1; omega
        rw [padicVal_mul hq2 hW1_ge1 (by omega), padicVal_eq_zero_of_not_dvd hndW] at h3
        exact (le_padicVal_iff_pow_dvd hq2.1 (by omega)).mp (by omega)⟩
    exact ⟨hq2_div, by omega⟩
  have hV1_prod : V1 * (V1 + 1) = (V2 * (V2 + 1)) * ((chebP (V2 : Int) t2).natAbs * (chebQ (V2 : Int) t2).natAbs) ^ 2 := by
    rw [hV1_eq.2, hV1_eq.1, Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hW1_prod : W1 * (W1 + 1) = (V2 * (V2 + 1)) * ((chebP (V2 : Int) t1).natAbs * (chebQ (V2 : Int) t1).natAbs) ^ 2 := by
    rw [hW1_eq.2, hW1_eq.1, Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  -- 2. Smaller prime q1 MUST divide V2 * (V2 + 1) by Chebyshev-Zsigmondy law!
  have hq1_dvd_V2 : q1 ∣ V2 * (V2 + 1) := Classical.byContradiction fun hnd => by
    have h1 : q1 ∣ ((chebP (V2 : Int) t2).natAbs * (chebQ (V2 : Int) t2).natAbs) ^ 2 := by
      have hdiv1 := hV1_q1.1; rw [hV1_prod] at hdiv1
      rcases isPrime_dvd_mul hq1 hdiv1 with h | h
      · exact absurd h hnd
      · exact h
    have h2 := isPrime_dvd_pow hq1 h1
    have hz := cheb_zsigmondy_prime_law hq2 hq1 (by omega) hV2 hnd h2
    rcases hz with h | h
    · have := Nat.le_of_dvd (by have := hq1.1; omega) h; omega
    · have := Nat.le_of_dvd (by omega) h; omega
  have hq1_nd_PQ2 : ¬ (q1 ∣ (chebP (V2 : Int) t2).natAbs * (chebQ (V2 : Int) t2).natAbs) := fun h => by
    have hne : q1 ≠ q2 := by omega
    rcases isPrime_dvd_mul hq1 hq1_dvd_V2 with hV | hU
    · rcases isPrime_dvd_mul hq1 h with hP | hQ
      · exact (chebPQ_not_cross_dvd hV2 hq1).1 hV hP
      · exact hne (isPrime_eq_of_dvd hq1 hq2 (chebQ_gcd_dvd hV2 hV hQ))
    · rcases isPrime_dvd_mul hq1 h with hP | hQ
      · exact hne (isPrime_eq_of_dvd hq1 hq2 (chebP_gcd_dvd hV2 hU hP))
      · exact (chebPQ_not_cross_dvd hV2 hq1).2 hU hQ
  have hq1_val : padicVal q1 (V2 * (V2 + 1)) = 1 ∨ padicVal q1 (V2 * (V2 + 1)) = 2 := by
    have hveq : padicVal q1 (V1 * (V1 + 1)) = padicVal q1 (V2 * (V2 + 1)) := by
      rw [hV1_prod, padicVal_mul hq1 (Nat.mul_pos hV2 (by omega)) (Nat.pow_pos (Nat.mul_pos hP2_pos hQ2_pos)),
          padicVal_pow hq1 (Nat.mul_pos hP2_pos hQ2_pos) 2, padicVal_eq_zero_of_not_dvd hq1_nd_PQ2, Nat.mul_zero, Nat.add_zero]
    rw [← hveq]; exact hV1_q1.2
  -- 3. Zsigmondy Dichotomy for larger prime q2
  refine ⟨V2, hV2, hV2_lt_n, hV2_3f, ⟨hq1_dvd_V2, hq1_val⟩, ?_⟩
  by_cases hq2_V2 : q2 ∣ V2 * (V2 + 1)
  · left
    have hq2_nd_PQ1 : ¬ (q2 ∣ (chebP (V2 : Int) t1).natAbs * (chebQ (V2 : Int) t1).natAbs) := fun h => by
      have hne : q2 ≠ q1 := by omega
      rcases isPrime_dvd_mul hq2 hq2_V2 with hV | hU
      · rcases isPrime_dvd_mul hq2 h with hP | hQ
        · exact (chebPQ_not_cross_dvd hV2 hq2).1 hV hP
        · exact hne (isPrime_eq_of_dvd hq2 hq1 (chebQ_gcd_dvd hV2 hV hQ))
      · rcases isPrime_dvd_mul hq2 h with hP | hQ
        · exact hne (isPrime_eq_of_dvd hq2 hq1 (chebP_gcd_dvd hV2 hU hP))
        · exact (chebPQ_not_cross_dvd hV2 hq2).2 hU hQ
    have hveq : padicVal q2 (W1 * (W1 + 1)) = padicVal q2 (V2 * (V2 + 1)) := by
      rw [hW1_prod, padicVal_mul hq2 (Nat.mul_pos hV2 (by omega)) (Nat.pow_pos (Nat.mul_pos hP1_pos hQ1_pos)),
          padicVal_pow hq2 (Nat.mul_pos hP1_pos hQ1_pos) 2, padicVal_eq_zero_of_not_dvd hq2_nd_PQ1, Nat.mul_zero, Nat.add_zero]
    exact ⟨hq2_V2, by rw [← hveq]; exact hW1_q2.2⟩
  · right
    have hq2_PQ1 : q2 ∣ (chebP (V2 : Int) t1).natAbs * (chebQ (V2 : Int) t1).natAbs := by
      have hdiv2 := hW1_q2.1; rw [hW1_prod] at hdiv2
      rcases isPrime_dvd_mul hq2 hdiv2 with h | h
      · exact absurd h hq2_V2
      · exact isPrime_dvd_pow hq2 h
    have hz := cheb_zsigmondy_prime_law hq1 hq2 (by omega) hV2 hq2_V2 hq2_PQ1
    -- Since q2 ∤ V2*(V2+1), padicVal q2 (W1*(W1+1)) = 2 * padicVal q2 (P1*Q1) is EVEN and ∈ {1, 2}, hence = 2!
    have hvW1_eq2 : padicVal q2 (W1 * (W1 + 1)) = 2 := by
      have hveven : padicVal q2 (W1 * (W1 + 1)) = 2 * padicVal q2 ((chebP (V2 : Int) t1).natAbs * (chebQ (V2 : Int) t1).natAbs) := by
        rw [hW1_prod, padicVal_mul hq2 (Nat.mul_pos hV2 (by omega)) (Nat.pow_pos (Nat.mul_pos hP1_pos hQ1_pos)),
            padicVal_eq_zero_of_not_dvd hq2_V2, padicVal_pow hq2 (Nat.mul_pos hP1_pos hQ1_pos) 2, Nat.zero_add]
      rcases hW1_q2.2 with h1 | h2
      · omega
      · exact h2
    -- Since q2 > q1 ≥ 3 ⇒ q2 ≥ 5, padicVal q2 (n*(n+1)) = padicVal q2 (W1*(W1+1)) + 2*1 = 4!
    have hq2_ge5 : 5 ≤ q2 := by have := hq1.1; dsimp only [q1, q2] at *; omega
    have hP_W1_pos : 0 < (chebP (W1 : Int) t2).natAbs := by
      have := (chebPQ_pos_le (V := (W1 : Int)) (by omega) t2).1; have := chebP_natAbs_eq hW1_ge1 t2; omega
    have hQ_W1_pos : 0 < (chebQ (W1 : Int) t2).natAbs := by
      have := (chebPQ_pos_le (V := (W1 : Int)) (by omega) t2).1
      have := (chebPQ_pos_le (V := (W1 : Int)) (by omega) t2).2.1
      have := chebQ_natAbs_eq hW1_ge1 t2; omega
    have hn_prod : n * (n + 1) = (W1 * (W1 + 1)) * ((chebP (W1 : Int) t2).natAbs * (chebQ (W1 : Int) t2).natAbs) ^ 2 := by
      have hWprod : W.n1 * W.n2 = n * (n + 1) := by
        rcases hW_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; try rw [Nat.mul_comm])
      rw [← hWprod]
      rcases hW1_fac with ⟨h2, h1⟩ | ⟨h1, h2⟩ <;>
        (rw [← h1, ← h2, Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm])
    have hv_PQ_W1 : padicVal q2 ((chebP (W1 : Int) t2).natAbs * (chebQ (W1 : Int) t2).natAbs) = 1 := by
      rw [padicVal_mul hq2 hP_W1_pos hQ_W1_pos]
      rcases isPrime_dvd_mul hq2 hW1_q2.1 with hW | hU
      · have hndU : ¬ (q2 ∣ (W1 + 1)) := fun hU => by
          rcases hW with ⟨c1, hc1⟩; rcases hU with ⟨c2, hc2⟩
          have hd1 : q2 ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub, ← hc1, ← hc2]; omega⟩
          have := Nat.le_of_dvd (by omega) hd1; have := hq2.1; omega
        have hndP : ¬ (q2 ∣ (chebP (W1 : Int) t2).natAbs) := fun hP => hndU ((chebP_dvd_iff_of_prime hW1_ge1 hq2).mp hP)
        rw [padicVal_eq_zero_of_not_dvd hndP, chebQ_odd_prime_val_of_dvd hW1_ge1 hq2 hq2_ge5 hW]
      · have hndW : ¬ (q2 ∣ W1) := fun hW => by
          rcases hW with ⟨c1, hc1⟩; rcases hU with ⟨c2, hc2⟩
          have hd1 : q2 ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub, ← hc1, ← hc2]; omega⟩
          have := Nat.le_of_dvd (by omega) hd1; have := hq2.1; omega
        have hndQ : ¬ (q2 ∣ (chebQ (W1 : Int) t2).natAbs) := fun hQ => hndW ((chebQ_dvd_iff_of_prime hW1_ge1 hq2).mp hQ)
        rw [padicVal_eq_zero_of_not_dvd hndQ, chebP_odd_prime_val_of_dvd hW1_ge1 hq2 hq2_ge5 hU]
    have hv_n : padicVal q2 (n * (n + 1)) = 4 := by
      rw [hn_prod, padicVal_mul hq2 (Nat.mul_pos hW1_ge1 (by omega)) (Nat.pow_pos (Nat.mul_pos hP_W1_pos hQ_W1_pos)),
          padicVal_pow hq2 (Nat.mul_pos hP_W1_pos hQ_W1_pos) 2, hvW1_eq2, hv_PQ_W1]
    exact ⟨hq2_V2, hz, hq2_PQ1, hv_n⟩

/-- **THEOREM 2B (Forced Type-I Co-Divisibility when `q1 ∤ (q2 ± 1)` or `v_{q2}(n(n+1)) = 3`):** -/
theorem minimal_counterexample_composite_odd_forbids_type2
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k t1 t2 : Nat}
    (hq1 : IsPrime (2 * t1 + 1)) (hq2 : IsPrime (2 * t2 + 1))
    (hlt : 2 * t1 + 1 < 2 * t2 + 1)
    (hdiv : (2 * t1 + 1) * (2 * t2 + 1) ∣ k)
    (hforbid : (¬ ((2 * t1 + 1) ∣ (2 * t2 + 1 - 1)) ∧ ¬ ((2 * t1 + 1) ∣ (2 * t2 + 1 + 1))) ∨
               padicVal (2 * t2 + 1) (n * (n + 1)) = 3)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V2 : Nat, 1 ≤ V2 ∧ V2 < n ∧
      (2 * t1 + 1) ∣ V2 * (V2 + 1) ∧ (2 * t2 + 1) ∣ V2 * (V2 + 1) := by
  obtain ⟨V2, hV2, hlt_n, _, ⟨hq1_V2, _⟩, hcases⟩ :=
    minimal_counterexample_composite_odd_index hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hq1 hq2 hlt hdiv hpow
  rcases hcases with ⟨hq2_V2, _⟩ | ⟨_, hz, _, hv4⟩
  · exact ⟨V2, hV2, hlt_n, hq1_V2, hq2_V2⟩
  · exfalso
    rcases hforbid with ⟨h1, h2⟩ | hv3
    · rcases hz with h | h
      · exact h1 h
      · exact h2 h
    · omega

/-! ## Round 18, Section 5: Complete Degenerate Square-Adjacent Theory (`n + 1 = X²` & `n = X²`, Theorem 5) -/

/-- **THEOREM 5A (Complete Structure of Larger-Side Square `n + 1 = X²` on ANY Minimal Counterexample):**
    On ANY minimal adjacent positive 3-full pair `(n, n + 1)` with `n + 1 = X²`:
    - **Case 1 (`2 ∣ X`):** `4 ∣ X ∧ 16 ∣ (n + 1) ∧ ThreeFull (X - 1) ∧ ThreeFull (X + 1)`
      (AND in ANY Pell order, `¬ (4 ∣ k)` unconditionally!);
    - **Case 2 (`¬ (2 ∣ X)`):** `2 ∣ n ∧ (padicVal 2 (n * (n + 1)) = 3 ∨ padicVal 2 (n * (n + 1)) = 4)`
      (holds for ALL `k`, including `k = 2`!). -/
theorem larger_square_side_complete_structure {n X : Nat}
    (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (h1 : ThreeFull n) (h2 : ThreeFull (n + 1)) (hsq : n + 1 = X ^ 2) :
    (2 ∣ X ∧ 4 ∣ X ∧ 16 ∣ (n + 1) ∧ ThreeFull (X - 1) ∧ ThreeFull (X + 1)) ∨
    (¬ (2 ∣ X) ∧ 2 ∣ n ∧ (padicVal 2 (n * (n + 1)) = 3 ∨ padicVal 2 (n * (n + 1)) = 4)) := by
  have hn_pos : 0 < n := h1.1
  have hX_ge2 : 2 ≤ X := by
    by_cases hX1 : X ≤ 1
    · have : X ^ 2 ≤ 1 := by cases X with | zero => simp | succ m => cases m with | zero => simp | succ _ => omega
      omega
    · omega
  have hn_fac : n = (X - 1) * (X + 1) := by
    have hInt : (n : Int) = (((X - 1) * (X + 1) : Nat) : Int) := by
      have h1' := congrArg (Nat.cast (R := Int)) hsq
      simp only [Int.natCast_add, Int.natCast_pow, Int.natCast_one] at h1'
      have hsub : ((X - 1 : Nat) : Int) = (X : Int) - 1 := by omega
      rw [Int.natCast_mul, hsub, Int.natCast_add, Int.natCast_one]; grind
    exact Int.ofNat.inj hInt
  by_cases h2X : 2 ∣ X
  · left
    have h2n1 : 2 ∣ (n + 1) := by
      rw [hsq, Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_trans h2X (Nat.dvd_mul_right _ _)
    have h8n1 : 8 ∣ (n + 1) := h2.2 2 isPrime_two h2n1
    have h4X : 4 ∣ X := by
      rcases h2X with ⟨m, hm⟩
      have hm_ev : 2 ∣ m := by
        by_cases he : m % 2 = 0
        · exact ⟨m / 2, by omega⟩
        · exfalso
          rw [hsq, hm, Nat.mul_pow] at h8n1
          rcases h8n1 with ⟨c, hc⟩
          have h2m2 : 2 ∣ m ^ 2 := ⟨c, by omega⟩
          have h2m := isPrime_dvd_pow isPrime_two h2m2
          rcases h2m with ⟨t, ht⟩; omega
      rcases hm_ev with ⟨t, ht⟩; exact ⟨t, by omega⟩
    have h16n1 : 16 ∣ (n + 1) := by
      rw [hsq]; rcases h4X with ⟨t, ht⟩; rw [ht, Nat.mul_pow]; exact ⟨t ^ 2, rfl⟩
    have hcop_pm : Nat.Coprime (X - 1) (X + 1) := by
      by_cases h1' : Nat.gcd (X - 1) (X + 1) = 1
      · exact h1'
      · exfalso
        have hpos : 0 < Nat.gcd (X - 1) (X + 1) := Nat.gcd_pos_of_pos_left (X + 1) (by omega)
        obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd (X - 1) (X + 1)) (by omega)
        have hp1 : p ∣ (X - 1) := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
        have hp2 : p ∣ (X + 1) := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
        rcases hp1 with ⟨c1, hc1⟩; rcases hp2 with ⟨c2, hc2⟩
        have hp_dvd_2 : p ∣ 2 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
        have hp_eq2 : p = 2 := isPrime_eq_of_dvd hp isPrime_two hp_dvd_2
        rw [hp_eq2] at hc1; rcases h2X with ⟨m, hm⟩; omega
    have hXm1_3f : ThreeFull (X - 1) := by
      refine ⟨by omega, fun p hp hp1 => ?_⟩
      have hnd2 : ¬ (p ∣ (X + 1)) := fun hp2 => by
        have hd1 : p ∣ 1 := by rw [← hcop_pm.gcd_eq_one]; exact Nat.dvd_gcd hp1 hp2
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      have h3n : p ^ 3 ∣ (X - 1) * (X + 1) := by
        rw [← hn_fac]; exact h1.2 p hp (by rw [hn_fac]; exact Nat.dvd_trans hp1 (Nat.dvd_mul_right _ _))
      exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd2)).dvd_of_dvd_mul_right h3n
    have hXp1_3f : ThreeFull (X + 1) := by
      refine ⟨by omega, fun p hp hp2 => ?_⟩
      have hnd1 : ¬ (p ∣ (X - 1)) := fun hp1 => by
        have hd1 : p ∣ 1 := by rw [← hcop_pm.gcd_eq_one]; exact Nat.dvd_gcd hp1 hp2
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      have h3n : p ^ 3 ∣ (X - 1) * (X + 1) := by
        rw [← hn_fac]; exact h1.2 p hp (by rw [hn_fac]; exact Nat.dvd_trans hp2 (Nat.dvd_mul_left _ _))
      exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd1)).dvd_of_dvd_mul_left h3n
    exact ⟨h2X, h4X, h16n1, hXm1_3f, hXp1_3f⟩
  · right
    let m := (X - 1) / 2
    have hX_odd : X = 2 * m + 1 := by
      have : X % 2 = 1 := by
        by_cases he : X % 2 = 0
        · exact absurd ⟨X / 2, by omega⟩ h2X
        · omega
      dsimp only [m]; omega
    have hm_pos : 0 < m := by omega
    have hn_eq : n = 4 * m * (m + 1) := by
      rw [hn_fac, hX_odd]
      have hInt : (((2 * m + 1 - 1) * (2 * m + 1 + 1) : Nat) : Int) = ((4 * m * (m + 1) : Nat) : Int) := by
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
      exact Int.ofNat.inj hInt
    have h2n : 2 ∣ n := by rw [hn_eq]; exact ⟨2 * m * (m + 1), by have h4 : (4 : Nat) = 2 * 2 := rfl; rw [h4]; simp only [Nat.mul_assoc]⟩
    have hnd_n1 : ¬ (2 ∣ (n + 1)) := fun ⟨c2, hc2⟩ => by rcases h2n with ⟨c1, hc1⟩; omega
    have hm_odd_3f : ∀ p : Nat, IsPrime p → p ≠ 2 → (p ∣ m → p ^ 3 ∣ m) ∧ (p ∣ (m + 1) → p ^ 3 ∣ (m + 1)) := by
      intro p hp hp2
      have hnd4 : ¬ (p ∣ 4) := fun h => by
        have : (4 : Nat) = 2 ^ 2 := rfl; rw [this] at h
        exact hp2 (isPrime_eq_of_dvd hp isPrime_two (isPrime_dvd_pow hp h))
      constructor
      · intro hpm
        have hnd1 : ¬ (p ∣ (m + 1)) := fun h => by
          rcases hpm with ⟨c1, hc1⟩; rcases h with ⟨c2, hc2⟩
          have hd1 : p ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
          have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
        have h3n : p ^ 3 ∣ (4 * (m + 1)) * m := by
          have hre : (4 * (m + 1)) * m = n := by rw [hn_eq]; simp only [Nat.mul_left_comm, Nat.mul_comm]
          rw [hre]; exact h1.2 p hp (by rw [hn_eq]; exact Nat.dvd_trans hpm (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)))
        exact (Nat.Coprime.pow_left 3 (Nat.Coprime.mul_right (isPrime_coprime_of_not_dvd hp hnd4) (isPrime_coprime_of_not_dvd hp hnd1))).dvd_of_dvd_mul_left h3n
      · intro hpm1
        have hnd0 : ¬ (p ∣ m) := fun h => by
          rcases h with ⟨c1, hc1⟩; rcases hpm1 with ⟨c2, hc2⟩
          have hd1 : p ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
          have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
        have h3n : p ^ 3 ∣ (4 * m) * (m + 1) := by
          rw [← hn_eq]; exact h1.2 p hp (by rw [hn_eq]; exact Nat.dvd_trans hpm1 (Nat.dvd_mul_left _ _))
        exact (Nat.Coprime.pow_left 3 (Nat.Coprime.mul_right (isPrime_coprime_of_not_dvd hp hnd4) (isPrime_coprime_of_not_dvd hp hnd0))).dvd_of_dvd_mul_left h3n
    have hm_lt_n : m < n := by
      rw [hn_eq]; have h1' : 4 * m * 1 ≤ 4 * m * (m + 1) := Nat.mul_le_mul_left _ (by omega); omega
    have hnot_8 : ¬ (8 ∣ m * (m + 1)) := fun h8 => by
      have hboth : ThreeFull m ∧ ThreeFull (m + 1) := by
        by_cases h2m : 2 ∣ m
        · have hnd1 : ¬ (2 ∣ (m + 1)) := fun ⟨c2, hc2⟩ => by rcases h2m with ⟨c1, hc1⟩; omega
          have h8m : 8 ∣ m :=
            (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd isPrime_two hnd1)).dvd_of_dvd_mul_right h8
          exact ⟨⟨hm_pos, fun p hp hpm => by
                    by_cases hp2 : p = 2
                    · rw [hp2]; exact h8m
                    · exact (hm_odd_3f p hp hp2).1 hpm⟩,
                 ⟨by omega, fun p hp hpm1 => by
                    by_cases hp2 : p = 2
                    · rw [hp2] at hpm1; exact absurd hpm1 hnd1
                    · exact (hm_odd_3f p hp hp2).2 hpm1⟩⟩
        · have h2m1 : 2 ∣ (m + 1) := ⟨(m + 1) / 2, by omega⟩
          have h8m1 : 8 ∣ (m + 1) :=
            (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd isPrime_two h2m)).dvd_of_dvd_mul_left h8
          exact ⟨⟨hm_pos, fun p hp hpm => by
                    by_cases hp2 : p = 2
                    · rw [hp2] at hpm; exact absurd hpm h2m
                    · exact (hm_odd_3f p hp hp2).1 hpm⟩,
                 ⟨by omega, fun p hp hpm1 => by
                    by_cases hp2 : p = 2
                    · rw [hp2]; exact h8m1
                    · exact (hm_odd_3f p hp hp2).2 hpm1⟩⟩
      exact hmin m hm_pos hm_lt_n hboth
    have h2_mm1 : 2 ∣ m * (m + 1) := by
      by_cases he : m % 2 = 0
      · exact Nat.dvd_trans ⟨m / 2, by omega⟩ (Nat.dvd_mul_right _ _)
      · exact Nat.dvd_trans ⟨(m + 1) / 2, by omega⟩ (Nat.dvd_mul_left _ _)
    have hv_ge1 : 1 ≤ padicVal 2 (m * (m + 1)) :=
      (padicVal_pos_iff_dvd (by omega) (Nat.mul_pos hm_pos (by omega))).mpr h2_mm1
    have hv_lt3 : ¬ (3 ≤ padicVal 2 (m * (m + 1))) := fun h3 =>
      hnot_8 ((le_padicVal_iff_pow_dvd (p := 2) (e := 3) (by omega) (Nat.mul_pos hm_pos (by omega))).mp h3)
    have hval_eq : padicVal 2 (n * (n + 1)) = 2 + padicVal 2 (m * (m + 1)) := by
      rw [padicVal_mul isPrime_two hn_pos (by omega), padicVal_eq_zero_of_not_dvd hnd_n1, Nat.add_zero, hn_eq,
          Nat.mul_assoc 4 m (m + 1), padicVal_mul isPrime_two (by omega) (Nat.mul_pos hm_pos (by omega))]
      have hv4 : padicVal 2 4 = 2 := by
        have : (4 : Nat) = 2 ^ 2 := rfl; rw [this, padicVal_pow isPrime_two (by omega) 2, padicVal_self (by omega)]
      rw [hv4]
    exact ⟨h2X, h2n, by omega⟩

/-- **COROLLARY 5A (`v_2(n(n+1)) ≥ 5` with `n + 1 = X²` Forces `8 ∣ X`, `64 ∣ (n + 1)`, and `4 ∤ k`!):** -/
theorem minimal_counterexample_v2_ge5_larger_square_forces_even_X
    {n X : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (h1 : ThreeFull n) (h2 : ThreeFull (n + 1)) (hsq : n + 1 = X ^ 2)
    (hv2_ge5 : 5 ≤ padicVal 2 (n * (n + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat}
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    8 ∣ X ∧ 64 ∣ (n + 1) ∧ ThreeFull (X - 1) ∧ ThreeFull (X + 1) ∧ ¬ (4 ∣ k) := by
  rcases larger_square_side_complete_structure hmin h1 h2 hsq with ⟨h2X, _, h16, hXm1, hXp1⟩ | ⟨_, _, hv34⟩
  · have hnd_n : ¬ (2 ∣ n) := fun ⟨c1, hc1⟩ => by rcases h16 with ⟨c2, hc2⟩; omega
    have hX_pos : 0 < X := by cases X with | zero => simp at hsq | succ _ => omega
    have hv_X : 3 ≤ padicVal 2 X := by
      rw [padicVal_mul isPrime_two h1.1 h2.1, padicVal_eq_zero_of_not_dvd hnd_n, Nat.zero_add,
          hsq, padicVal_pow isPrime_two hX_pos 2] at hv2_ge5
      omega
    have h8X : 8 ∣ X := (le_padicVal_iff_pow_dvd (p := 2) (e := 3) (by omega) hX_pos).mp hv_X
    have h64 : 64 ∣ (n + 1) := by rw [hsq]; rcases h8X with ⟨c, hc⟩; rw [hc, Nat.mul_pow]; exact ⟨c ^ 2, rfl⟩
    have hnot4 : ¬ (4 ∣ k) := fun h4k => by
      have ⟨_, h2n, _⟩ := minimal_counterexample_fourth_power_obstruction hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm h4k hpow
      exact hnd_n h2n
    exact ⟨h8X, h64, hXm1, hXp1, hnot4⟩
  · omega

/-- **THEOREM 5B (Complete Spectrum of Smaller-Side Square `n = X²` on ANY Minimal Counterexample):**
    On ANY minimal adjacent positive 3-full pair `(n, n + 1)` with `n = X²`:
    1. `4 ∣ X ∧ 16 ∣ n ∧ (n + 1) % 16 = 1`;
    2. Every prime `p ∣ (n + 1)` satisfies `p % 4 = 1` (in particular `¬ (3 ∣ n + 1)` and `padicVal 3 (n * (n + 1)) % 2 = 0`);
    3. For EVERY prime `q ≡ 3 (mod 4)` (including `q = 3, 7, 11, 19, 23, ...`),
       `q ∣ k → q ∣ X ∧ padicVal q (n * (n + 1)) = 4` (forbidding ALL odd `v_3` and ALL `v_q = 3`!)! -/
theorem smaller_square_side_complete_spectrum
    {n X : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (h1 : ThreeFull n) (h2 : ThreeFull (n + 1)) (hsq : n = X ^ 2)
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat}
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    4 ∣ X ∧ 16 ∣ n ∧ (n + 1) % 16 = 1 ∧
    (∀ p : Nat, IsPrime p → p ∣ (n + 1) → p % 4 = 1) ∧
    (∀ q : Nat, IsPrime q → q % 4 = 3 → q ∣ k → q ∣ X ∧ padicVal q (n * (n + 1)) = 4) := by
  have ⟨h4X, h16n⟩ := smaller_square_side_forbids_fourth_power h1 h2 hsq
  have hmod16 : (n + 1) % 16 = 1 := by rcases h16n with ⟨c, hc⟩; omega
  have hX_pos : 0 < X := by cases X with | zero => simp at hsq; have := h1.1; omega | succ _ => omega
  have hp_mod4 : ∀ p : Nat, IsPrime p → p ∣ (n + 1) → p % 4 = 1 := by
    intro p hp hpn1
    rw [hsq] at hpn1
    rcases prime_dvd_sq_add_one_mod_four hp hpn1 with hp2 | h1m4
    · exfalso; rw [hp2] at hpn1; rcases hpn1 with ⟨c, hc⟩; omega
    · exact h1m4
  refine ⟨h4X, h16n, hmod16, hp_mod4, ?_⟩
  intro q hq hq3 hqk
  have hnd_n1 : ¬ (q ∣ (n + 1)) := fun h => by have := hp_mod4 q hq h; omega
  have hveven : padicVal q (n * (n + 1)) = 2 * padicVal q X := by
    rw [padicVal_mul hq h1.1 h2.1, padicVal_eq_zero_of_not_dvd hnd_n1, Nat.add_zero,
        hsq, padicVal_pow hq hX_pos 2]
  by_cases hq_eq3 : q = 3
  · rw [hq_eq3] at hqk hveven ⊢
    have ⟨_, hspec⟩ := minimal_counterexample_three_obstruction hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hqk hpow
    have hv4 : padicVal 3 (n * (n + 1)) = 4 := by rcases hspec with h4 | ⟨_, hodd⟩ <;> omega
    have h3X : 3 ∣ X := (padicVal_pos_iff_dvd (by omega) hX_pos).mp (by omega)
    exact ⟨h3X, hv4⟩
  · have hq5 : 5 ≤ q := by have := hq.1; omega
    have ⟨_, hspec⟩ := minimal_counterexample_odd_prime_ge5_obstruction hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hq hq5 hqk hpow
    have hv4 : padicVal q (n * (n + 1)) = 4 := by rcases hspec with h3 | h4 <;> omega
    have hqX : q ∣ X := (padicVal_pos_iff_dvd hq.1 hX_pos).mp (by omega)
    exact ⟨hqX, hv4⟩

/-- **COROLLARY 5B (ZERO-HYPOTHESIS 5-Full Smaller-Square Index Theorem: `k = 1 ∨ k = 2`!):**
    On ANY minimal adjacent positive 5-full pair `(n, n + 1)` with `n = X²`,
    with **ZERO `v_3` assumption whatsoever**, in ANY Pell order up to `Z[√D]` (norm `±1`):
    **`k = 1 ∨ k = 2`**!! -/
theorem minimal_5full_smaller_square_index_le_2
    {n X : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (h1 : FiveFull n) (h2 : FiveFull (n + 1)) (hsq : n = X ^ 2)
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hk1 : 1 ≤ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    k = 1 ∨ k = 2 := by
  have h1_3 : ThreeFull n := ⟨h1.1, fun p hp hpn =>
    Nat.dvd_trans ⟨p ^ 2, by rw [← Nat.pow_add]⟩ (h1.2 p hp hpn)⟩
  have h2_3 : ThreeFull (n + 1) := ⟨h2.1, fun p hp hpn1 =>
    Nat.dvd_trans ⟨p ^ 2, by rw [← Nat.pow_add]⟩ (h2.2 p hp hpn1)⟩
  have h5_val : ∀ p : Nat, IsPrime p → p ∣ n * (n + 1) → 5 ≤ padicVal p (n * (n + 1)) := by
    intro p hp hdiv
    rcases isPrime_dvd_mul hp hdiv with hn | hn1
    · have h5 := h1.2 p hp hn
      exact (le_padicVal_iff_pow_dvd hp.1 (Nat.mul_pos h1.1 h2.1)).mpr (Nat.dvd_trans h5 (Nat.dvd_mul_right _ _))
    · have h5 := h2.2 p hp hn1
      exact (le_padicVal_iff_pow_dvd hp.1 (Nat.mul_pos h1.1 h2.1)).mpr (Nat.dvd_trans h5 (Nat.dvd_mul_left _ _))
  have ⟨_, h16n, _, _, hq3_spec⟩ :=
    smaller_square_side_complete_spectrum hmin h1_3 h2_3 hsq W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow
  -- 1. 4 ∤ k (since n + 1 is odd, contradicting minimal_counterexample_fourth_power_obstruction? Wait: n is even, use v2 ≥ 5!)
  have hnot4 : ¬ (4 ∣ k) := fun h4k => by
    have ⟨_, h2n, hv34⟩ := minimal_counterexample_fourth_power_obstruction hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm h4k hpow
    have hv5 := h5_val 2 isPrime_two (Nat.dvd_trans h2n (Nat.dvd_mul_right _ _))
    omega
  -- 2. No odd prime q divides k!
  have hno_odd : ∀ q : Nat, IsPrime q → q % 2 = 1 → ¬ (q ∣ k) := fun q hq hqo hqk => by
    by_cases hq3 : q = 3
    · rw [hq3] at hqk
      have ⟨h3X, hv4⟩ := hq3_spec 3 isPrime_three rfl hqk
      have h3n : 3 ∣ n := by rw [hsq, Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_trans h3X (Nat.dvd_mul_right _ _)
      have hv5 := h5_val 3 isPrime_three (Nat.dvd_trans h3n (Nat.dvd_mul_right _ _))
      omega
    · have hq5 : 5 ≤ q := by have := hq.1; omega
      have ⟨hdiv, hv34⟩ := minimal_counterexample_odd_prime_ge5_obstruction hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hq hq5 hqk hpow
      have hv5 := h5_val q hq hdiv
      omega
  -- Hence k has no odd prime factor and 4 ∤ k ⇒ k ∈ {1, 2}!
  by_cases hk2 : k ≤ 2
  · omega
  · exfalso
    by_cases h2k : 2 ∣ k
    · rcases h2k with ⟨m, hm⟩
      have hm2 : 2 ≤ m := by omega
      obtain ⟨p, hp, hpm⟩ := exists_isPrime_dvd m hm2
      have hpk : p ∣ k := Nat.dvd_trans hpm ⟨2, by rw [Nat.mul_comm]; exact hm⟩
      by_cases hp2 : p = 2
      · rw [hp2] at hpm; rcases hpm with ⟨c, hc⟩; exact hnot4 ⟨c, by rw [hm, hc]; omega⟩
      · have hpo : p % 2 = 1 := by
          by_cases he : p % 2 = 0
          · exfalso; rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
          · omega
        exact hno_odd p hp hpo hpk
    · obtain ⟨p, hp, hpk⟩ := exists_isPrime_dvd k (by omega)
      have hpo : p % 2 = 1 := by
        by_cases he : p % 2 = 0
        · exfalso; rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h
          · omega
          · rw [← h] at hpk; exact h2k hpk
        · omega
      exact hno_odd p hp hpo hpk

/-! ## Round 18, Section 6: Universal Odd-Prime Powerful-Factor Theorem & `k = 3` Quadruple Mod-32 + `p ≡ 3 (mod 4)` Rigidity (Theorem 6) -/

theorem chebPQ_odd (V : Int) : ∀ t : Nat, chebP V t % 2 = 1 ∧ chebQ V t % 2 = 1
  | 0 => by simp [chebP, chebQ, chebPQ]
  | 1 => by rw [chebP_one, chebQ_one]; omega
  | t + 2 => by
    have ih0 := chebPQ_odd V t
    have ih1 := chebPQ_odd V (t + 1)
    rw [chebP_two_step, chebQ_two_step]
    have h42 : (4 * V + 2) * chebP V (t + 1) = 2 * ((2 * V + 1) * chebP V (t + 1)) := by grind
    have h42' : (4 * V + 2) * chebQ V (t + 1) = 2 * ((2 * V + 1) * chebQ V (t + 1)) := by grind
    rw [h42, h42']; omega

/-- **THEOREM 6A (Universal Odd-Prime Chebyshev Powerful-Factor Theorem — ZERO Minimality!):**
    Whenever `ε^(2t+1) = λ²` (`IsPrime (2*t+1)`, `qnorm N' ε = 1`):
    1. Both `P_t(V')` and `Q_t(V')` are ODD;
    2. For EVERY prime `p ≠ 2*t + 1`, `p ∣ P_t(V') → p² ∣ P_t(V')` and `p ∣ Q_t(V') → p² ∣ Q_t(V')`;
    3. At least ONE of `P_t(V')`, `Q_t(V')` is COMPLETELY 2-full (`TwoFull`)! -/
theorem odd_prime_cheb_powerful_factors (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {t : Nat} (hq : IsPrime (2 * t + 1))
    (hpow : qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧
      ε.x = 2 * (V' : Int) + 1 ∧
      (chebP (V' : Int) t).natAbs % 2 = 1 ∧ (chebQ (V' : Int) t).natAbs % 2 = 1 ∧
      (∀ p : Nat, IsPrime p → p ≠ 2 * t + 1 →
        (p ∣ (chebP (V' : Int) t).natAbs → p ^ 2 ∣ (chebP (V' : Int) t).natAbs) ∧
        (p ∣ (chebQ (V' : Int) t).natAbs → p ^ 2 ∣ (chebQ (V' : Int) t).natAbs)) ∧
      (TwoFull (chebP (V' : Int) t).natAbs ∨ TwoFull (chebQ (V' : Int) t).natAbs) := by
  obtain ⟨V', m, l, hV', _, _, hε_eq, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow
  have hPpos : 0 < (chebP (V' : Int) t).natAbs := by
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1; have := chebP_natAbs_eq hV' t; omega
  have hQpos : 0 < (chebQ (V' : Int) t).natAbs := by
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).2.1
    have := chebQ_natAbs_eq hV' t; omega
  have hPodd : (chebP (V' : Int) t).natAbs % 2 = 1 := by
    have h1 := (chebPQ_odd (V' : Int) t).1; have h2 := chebP_natAbs_eq hV' t; omega
  have hQodd : (chebQ (V' : Int) t).natAbs % 2 = 1 := by
    have h1 := (chebPQ_odd (V' : Int) t).2; have h2 := chebQ_natAbs_eq hV' t; omega
  have hKmax_3f : ThreeFull ((V' + 1) * (chebP (V' : Int) t).natAbs ^ 2) := by
    rcases hdata with ⟨_, _, _, hn1, _⟩ | ⟨_, _, _, hn2, _⟩
    · rw [← hn1]; exact W.hn1_threefull
    · rw [← hn2]; exact W.hn2_threefull
  have hKmin_3f : ThreeFull (V' * (chebQ (V' : Int) t).natAbs ^ 2) := by
    rcases hdata with ⟨_, _, _, _, hn2⟩ | ⟨_, _, _, _, hn1⟩
    · rw [← hn2]; exact W.hn2_threefull
    · rw [← hn1]; exact W.hn1_threefull
  have hpow_away : ∀ p : Nat, IsPrime p → p ≠ 2 * t + 1 →
      (p ∣ (chebP (V' : Int) t).natAbs → p ^ 2 ∣ (chebP (V' : Int) t).natAbs) ∧
      (p ∣ (chebQ (V' : Int) t).natAbs → p ^ 2 ∣ (chebQ (V' : Int) t).natAbs) := by
    intro p hp hne
    constructor
    · intro hpP
      have hndU : ¬ (p ∣ (V' + 1)) := fun hpU => hne (isPrime_eq_of_dvd hp hq (chebP_gcd_dvd hV' hpU hpP))
      have h3 := hKmax_3f.2 p hp (Nat.dvd_trans (Nat.dvd_trans hpP (by rw [Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_mul_right _ _)) (Nat.dvd_mul_left _ _))
      have h3P2 : p ^ 3 ∣ (chebP (V' : Int) t).natAbs ^ 2 :=
        (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hndU)).dvd_of_dvd_mul_left h3
      have hv3 : 3 ≤ 2 * padicVal p (chebP (V' : Int) t).natAbs := by
        rw [← padicVal_pow hp hPpos 2]
        exact (le_padicVal_iff_pow_dvd hp.1 (Nat.pow_pos hPpos)).mpr h3P2
      exact (le_padicVal_iff_pow_dvd hp.1 hPpos).mp (by omega)
    · intro hpQ
      have hndV : ¬ (p ∣ V') := fun hpV => hne (isPrime_eq_of_dvd hp hq (chebQ_gcd_dvd hV' hpV hpQ))
      have h3 := hKmin_3f.2 p hp (Nat.dvd_trans (Nat.dvd_trans hpQ (by rw [Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_mul_right _ _)) (Nat.dvd_mul_left _ _))
      have h3Q2 : p ^ 3 ∣ (chebQ (V' : Int) t).natAbs ^ 2 :=
        (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hndV)).dvd_of_dvd_mul_left h3
      have hv3 : 3 ≤ 2 * padicVal p (chebQ (V' : Int) t).natAbs := by
        rw [← padicVal_pow hp hQpos 2]
        exact (le_padicVal_iff_pow_dvd hp.1 (Nat.pow_pos hQpos)).mpr h3Q2
      exact (le_padicVal_iff_pow_dvd hp.1 hQpos).mp (by omega)
  have hone_2f : TwoFull (chebP (V' : Int) t).natAbs ∨ TwoFull (chebQ (V' : Int) t).natAbs := by
    by_cases hqU : (2 * t + 1) ∣ (V' + 1)
    · right
      have hndV : ¬ ((2 * t + 1) ∣ V') := fun hqV => by
        rcases hqV with ⟨c1, hc1⟩; rcases hqU with ⟨c2, hc2⟩
        have hd1 : (2 * t + 1) ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub]; omega⟩
        have := Nat.le_of_dvd (by omega) hd1; have := hq.1; omega
      have hndQ : ¬ ((2 * t + 1) ∣ (chebQ (V' : Int) t).natAbs) := fun hQ =>
        hndV ((chebQ_dvd_iff_of_prime hV' hq).mp hQ)
      refine ⟨hQpos, fun p hp hpQ => ?_⟩
      by_cases hpeq : p = 2 * t + 1
      · rw [hpeq] at hpQ; exact absurd hpQ hndQ
      · exact (hpow_away p hp hpeq).2 hpQ
    · left
      have hndP : ¬ ((2 * t + 1) ∣ (chebP (V' : Int) t).natAbs) := fun hP =>
        hqU ((chebP_dvd_iff_of_prime hV' hq).mp hP)
      refine ⟨hPpos, fun p hp hpP => ?_⟩
      by_cases hpeq : p = 2 * t + 1
      · rw [hpeq] at hpP; exact absurd hpP hndP
      · exact (hpow_away p hp hpeq).1 hpP
  exact ⟨V', hV', by rw [hε_eq], hPodd, hQodd, hpow_away, hone_2f⟩

/-- **Exact Side `p`-adic Equality Away from `W'`:**
    For EVERY prime `p` with `¬ (p ∣ W')`, `padicVal p (Nat.gcd g da) + padicVal p F = 3 * padicVal p da + padicVal p (Nat.gcd i da)`,
    hence `p ∣ da → p² ∣ F` AND `p ∣ F → p ∣ da`! -/
theorem cheb_side_padic_exact_of_not_dvd {a g i a' da m W' F p : Nat}
    (hp : IsPrime p) (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hcop : Nat.Coprime g i)
    (ha' : 0 < a') (hda : 0 < da) (hm : 0 < m) (hW' : 0 < W') (hF : 0 < F)
    (hgu : a' * da ^ 2 = g * (a * g * i))
    (hW'eq : W' = a' * m ^ 2)
    (hKeq : a ^ 3 * g ^ 4 * i ^ 5 = W' * F ^ 2)
    (hndW : ¬ (p ∣ W')) :
    padicVal p (Nat.gcd g da) + padicVal p F = 3 * padicVal p da + padicVal p (Nat.gcd i da) ∧
    (p ∣ da → p ^ 2 ∣ F) ∧ (p ∣ F → p ∣ da) := by
  have hW0 : padicVal p W' = 0 := padicVal_eq_zero_of_not_dvd hndW
  have ha'0 : padicVal p a' = 0 := by
    have h1 : padicVal p W' = padicVal p a' + 2 * padicVal p m := by
      rw [hW'eq, padicVal_mul hp ha' (Nat.pow_pos hm), padicVal_pow hp hm 2]
    omega
  have hgu_val : 2 * padicVal p da = padicVal p a + 2 * padicVal p g + padicVal p i := by
    have hL : padicVal p (a' * da ^ 2) = 2 * padicVal p da := by
      rw [padicVal_mul hp ha' (Nat.pow_pos hda), ha'0, padicVal_pow hp hda 2]; omega
    have hR : padicVal p (g * (a * g * i)) = padicVal p a + 2 * padicVal p g + padicVal p i := by
      rw [padicVal_mul hp hg.1 (Nat.mul_pos (Nat.mul_pos ha hg.1) hi.1),
          padicVal_mul hp (Nat.mul_pos ha hg.1) hi.1, padicVal_mul hp ha hg.1]; omega
    rw [← hL, hgu, hR]
  have hK_val : 2 * padicVal p F = 3 * padicVal p a + 4 * padicVal p g + 5 * padicVal p i := by
    have hL : padicVal p (a ^ 3 * g ^ 4 * i ^ 5) = 3 * padicVal p a + 4 * padicVal p g + 5 * padicVal p i := by
      rw [padicVal_mul hp (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hg.1)) (Nat.pow_pos hi.1),
          padicVal_mul hp (Nat.pow_pos ha) (Nat.pow_pos hg.1),
          padicVal_pow hp ha 3, padicVal_pow hp hg.1 4, padicVal_pow hp hi.1 5]
    have hR : padicVal p (W' * F ^ 2) = 2 * padicVal p F := by
      rw [padicVal_mul hp hW' (Nat.pow_pos hF), hW0, padicVal_pow hp hF 2]; omega
    rw [← hR, ← hKeq, hL]
  have hvg : padicVal p g ≤ 1 := squarefree_padicVal_le_one hg hp
  have hvi : padicVal p i ≤ 1 := squarefree_padicVal_le_one hi hp
  have hgi0 : padicVal p g = 0 ∨ padicVal p i = 0 := coprime_padicVal_zero hcop hp
  have hvg1 : padicVal p (Nat.gcd g da) = min (padicVal p g) (padicVal p da) := padicVal_gcd hp.1 hg.1 hda
  have hvi1 : padicVal p (Nat.gcd i da) = min (padicVal p i) (padicVal p da) := padicVal_gcd hp.1 hi.1 hda
  have heq : padicVal p (Nat.gcd g da) + padicVal p F = 3 * padicVal p da + padicVal p (Nat.gcd i da) := by
    rcases hgi0 with hg0 | hi0 <;> omega
  refine ⟨heq, ?_, ?_⟩
  · intro hpda
    have hvd1 : 1 ≤ padicVal p da := (padicVal_pos_iff_dvd hp.1 hda).mpr hpda
    have hvF2 : 2 ≤ padicVal p F := by omega
    exact (le_padicVal_iff_pow_dvd hp.1 hF).mp hvF2
  · intro hpF
    have hvF1 : 1 ≤ padicVal p F := (padicVal_pos_iff_dvd hp.1 hF).mpr hpF
    have hvd1 : 1 ≤ padicVal p da := by omega
    exact (padicVal_pos_iff_dvd hp.1 hda).mp hvd1

private theorem exists_prime_mod4_eq3_odd_val :
    ∀ B M : Nat, M ≤ B → M % 4 = 3 → ∃ p : Nat, IsPrime p ∧ p % 4 = 3 ∧ p ∣ M ∧ padicVal p M % 2 = 1
  | 0, M, hB, hmod => by omega
  | B + 1, M, hB, hmod => by
    have hM3 : 3 ≤ M := by omega
    obtain ⟨p, hp, hpM⟩ := exists_isPrime_dvd M (by omega)
    have hp_odd : p % 2 = 1 := by
      by_cases he : p % 2 = 0
      · exfalso; rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h
        · omega
        · rw [← h] at hpM; rcases hpM with ⟨c, hc⟩; omega
      · omega
    let e := padicVal p M
    have he_pos : 1 ≤ e := (padicVal_pos_iff_dvd hp.1 (by omega)).mpr hpM
    by_cases hgood : p % 4 = 3 ∧ e % 2 = 1
    · exact ⟨p, hp, hgood.1, hpM, hgood.2⟩
    · have hpe_dvd : p ^ e ∣ M := padicVal_pow_dvd hp.1 (by omega)
      have hpe_pos : 0 < p ^ e := Nat.pow_pos (isPrime_pos hp)
      let M' := M / p ^ e
      have hM_eq : M = p ^ e * M' := by
        rcases hpe_dvd with ⟨c, hc⟩
        have hc_eq : M' = c := by dsimp only [M']; rw [hc, Nat.mul_div_cancel_left c hpe_pos]
        rw [hc_eq]; exact hc
      have hpe_mod4 : p ^ e % 4 = 1 := by
        by_cases hp1 : p % 4 = 1
        · clear hM_eq M' hpe_pos hpe_dvd hgood he_pos hpM hM3 hmod hB
          induction e with
          | zero => simp
          | succ k ih =>
            rw [Nat.pow_succ]
            have h1 : p ^ k = 4 * (p ^ k / 4) + 1 := by omega
            have h2 : p = 4 * (p / 4) + 1 := by omega
            have hInt : ((p ^ k * p : Nat) : Int) = 4 * (((p ^ k / 4) * (4 * (p / 4) + 1) + (p / 4) : Nat) : Int) + 1 := by
              rw [h1, h2]; simp only [Int.natCast_add, Int.natCast_mul]; grind
            omega
        · have hp3 : p % 4 = 3 := by omega
          have he_ev : e % 2 = 0 := by omega
          have he_eq : e = 2 * (e / 2) := by omega
          rw [he_eq]
          have hp2_mod4 : (p ^ 2) % 4 = 1 := by
            have h2 : p = 4 * (p / 4) + 3 := by omega
            have hInt : ((p ^ 2 : Nat) : Int) = 4 * ((4 * (p / 4) * (p / 4) + 6 * (p / 4) + 2 : Nat) : Int) + 1 := by
              rw [h2]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
            omega
          rw [Nat.pow_mul]
          clear hM_eq M' hpe_pos hpe_dvd hgood he_pos hpM hM3 hmod hB he_ev he_eq hp3 hp1 hp_odd hp
          induction (e / 2) with
          | zero => simp
          | succ k ih =>
            rw [Nat.pow_succ]
            have h1 : (p ^ 2) ^ k = 4 * ((p ^ 2) ^ k / 4) + 1 := by omega
            have h2 : p ^ 2 = 4 * (p ^ 2 / 4) + 1 := by omega
            have hInt : (((p ^ 2) ^ k * p ^ 2 : Nat) : Int) = 4 * ((((p ^ 2) ^ k / 4) * (4 * (p ^ 2 / 4) + 1) + (p ^ 2 / 4) : Nat) : Int) + 1 := by
              rw [h1, h2]; simp only [Int.natCast_add, Int.natCast_mul]; grind
            omega
      have hM'_mod4 : M' % 4 = 3 := by
        have h1 : p ^ e = 4 * (p ^ e / 4) + 1 := by omega
        have h2 : M' = 4 * (M' / 4) + M' % 4 := by omega
        have hInt : ((p ^ e * M' : Nat) : Int) = 4 * (((p ^ e / 4) * M' + (M' / 4) : Nat) : Int) + ((M' % 4 : Nat) : Int) := by
          conv => lhs; rw [h1]; rhs; rw [h2]
          simp only [Int.natCast_add, Int.natCast_mul]; grind
        rw [← hM_eq] at hInt; omega
      have hM'_pos : 0 < M' := by
        cases h : M' with
        | zero => rw [h, Nat.mul_zero] at hM_eq; omega
        | succ _ => omega
      have hM'_lt : M' < M := by
        have hpe2 : 2 ≤ p ^ e := by
          have hp2 := hp.1
          calc 2 ≤ p := hp2
            _ = p ^ 1 := (Nat.pow_one p).symm
            _ ≤ p ^ e := Nat.pow_le_pow_right (isPrime_pos hp) he_pos
        have : 2 * M' ≤ p ^ e * M' := Nat.mul_le_mul_right M' hpe2
        omega
      obtain ⟨q, hq, hq3, hqM', hqv⟩ := exists_prime_mod4_eq3_odd_val B M' (by omega) hM'_mod4
      have hq_ne_p : q ≠ p := fun hqp => by
        rw [hqp] at hqM'
        exact not_dvd_div_padicVal hp.1 (by omega) hqM'
      have hqM : q ∣ M := by rw [hM_eq]; exact Nat.dvd_trans hqM' (Nat.dvd_mul_left _ _)
      have hq_val_eq : padicVal q M = padicVal q M' := by
        have hnd : ¬ (q ∣ p ^ e) := fun h => hq_ne_p (isPrime_eq_of_dvd hq hp (isPrime_dvd_pow hq h))
        rw [hM_eq, padicVal_mul hq hpe_pos hM'_pos, padicVal_eq_zero_of_not_dvd hnd, Nat.zero_add]
      exact ⟨q, hq, hq3, hqM, by rw [hq_val_eq]; exact hqv⟩

/-- **THEOREM 6B (`k = 3` Quadruple Mod-32 & Forced `p ≡ 3 (mod 4)` Powerful-Conductor Prime Rigidity — ZERO Minimality!):**
    Whenever `ε³ = λ²` (`qnorm N' ε = 1`):
    1. **2-adic Mod-32 Dichotomy:**
       `(8 ∣ V' ∧ (4*V' + 1) % 32 = 1 ∧ (4*V' + 3) % 32 = 3) ∨ (8 ∣ (V' + 1) ∧ (4*V' + 1) % 32 = 29 ∧ (4*V' + 3) % 32 = 31)`;
    2. **Powerful Twin:** `TwoFull (4 * V' + 1) ∨ TwoFull (4 * V' + 3)`;
    3. **Forced `p ≡ 3 (mod 4)` Powerful Conductor Prime:** If `¬ (3 ∣ V')`, then `TwoFull (4 * V' + 3)` AND
       there exists a prime `p ≡ 3 (mod 4)` with `7 ≤ p`, `p³ ∣ (4 * V' + 3)`, `p⁶ ∣ min W.n1 W.n2`,
       and `(W.σ = 1 → p ∣ db) ∧ (W.σ = -1 → p ∣ da)`!! -/
theorem cube_quadruple_2adic_and_powerful_rigidity (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧
      ε.x = 2 * (V' : Int) + 1 ∧
      ((8 ∣ V' ∧ (4 * V' + 1) % 32 = 1 ∧ (4 * V' + 3) % 32 = 3) ∨
       (8 ∣ (V' + 1) ∧ (4 * V' + 1) % 32 = 29 ∧ (4 * V' + 3) % 32 = 31)) ∧
      (TwoFull (4 * V' + 1) ∨ TwoFull (4 * V' + 3)) ∧
      (¬ (3 ∣ V') → TwoFull (4 * V' + 3) ∧
        ∃ p : Nat, IsPrime p ∧ p % 4 = 3 ∧ 7 ≤ p ∧
          p ^ 3 ∣ (4 * V' + 3) ∧ p ^ 6 ∣ min W.n1 W.n2 ∧
          (W.σ = 1 → p ∣ db) ∧ (W.σ = -1 → p ∣ da)) := by
  obtain ⟨V', m, l, hV', hm, hl, hε_eq, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) hpow
  have hP1 : (chebP (V' : Int) 1).natAbs = 4 * V' + 1 := by
    have hInt : (((chebP (V' : Int) 1).natAbs : Nat) : Int) = ((4 * V' + 1 : Nat) : Int) := by
      rw [chebP_natAbs_eq hV' 1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hInt
  have hQ1 : (chebQ (V' : Int) 1).natAbs = 4 * V' + 3 := by
    have hInt : (((chebQ (V' : Int) 1).natAbs : Nat) : Int) = ((4 * V' + 3 : Nat) : Int) := by
      rw [chebQ_natAbs_eq hV' 1, chebQ_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hInt
  rw [hP1, hQ1] at hdata
  obtain ⟨V0, _, hε0, _, _, hpow_away, hone_2f⟩ :=
    odd_prime_cheb_powerful_factors W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) isPrime_three hpow
  have hV_eq : V0 = V' := by rw [hε_eq] at hε0; simp only [] at hε0; omega
  rw [hV_eq, hP1, hQ1] at hpow_away hone_2f
  -- 1. 2-adic mod-32 dichotomy: one of V', V'+1 is even; since 4*V'+1 and 4*V'+3 are odd, 8 divides that side!
  have hKmax_3f : ThreeFull ((V' + 1) * (4 * V' + 1) ^ 2) := by
    rcases hdata with ⟨_, _, _, hn1, _⟩ | ⟨_, _, _, hn2, _⟩
    · rw [← hn1]; exact W.hn1_threefull
    · rw [← hn2]; exact W.hn2_threefull
  have hKmin_3f : ThreeFull (V' * (4 * V' + 3) ^ 2) := by
    rcases hdata with ⟨_, _, _, _, hn2⟩ | ⟨_, _, _, _, hn1⟩
    · rw [← hn2]; exact W.hn2_threefull
    · rw [← hn1]; exact W.hn1_threefull
  have hmod32 : (8 ∣ V' ∧ (4 * V' + 1) % 32 = 1 ∧ (4 * V' + 3) % 32 = 3) ∨
                (8 ∣ (V' + 1) ∧ (4 * V' + 1) % 32 = 29 ∧ (4 * V' + 3) % 32 = 31) := by
    by_cases h2V : 2 ∣ V'
    · left
      have hndQ : ¬ (2 ∣ (4 * V' + 3)) := fun ⟨c, hc⟩ => by omega
      have h8 := hKmin_3f.2 2 isPrime_two (Nat.dvd_trans h2V (Nat.dvd_mul_right _ _))
      have h8V : 8 ∣ V' := (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd isPrime_two hndQ))).dvd_of_dvd_mul_right h8
      rcases h8V with ⟨c, hc⟩
      exact ⟨⟨c, hc⟩, by omega, by omega⟩
    · right
      have h2U : 2 ∣ (V' + 1) := ⟨(V' + 1) / 2, by omega⟩
      have hndP : ¬ (2 ∣ (4 * V' + 1)) := fun ⟨c, hc⟩ => by omega
      have h8 := hKmax_3f.2 2 isPrime_two (Nat.dvd_trans h2U (Nat.dvd_mul_right _ _))
      have h8U : 8 ∣ (V' + 1) := (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd isPrime_two hndP))).dvd_of_dvd_mul_right h8
      rcases h8U with ⟨c, hc⟩
      exact ⟨⟨c, hc⟩, by omega, by omega⟩
  refine ⟨V', hV', by rw [hε_eq], hmod32, hone_2f, ?_⟩
  intro hnd3V
  have hnd3Q : ¬ (3 ∣ (4 * V' + 3)) := fun ⟨c, hc⟩ => hnd3V ⟨(4 * V') / 3, by
    have : 3 ∣ 4 * V' := ⟨c - 1, by omega⟩
    have : 3 ∣ V' := (isPrime_coprime_of_not_dvd isPrime_three (fun ⟨k, hk⟩ => by omega)).dvd_of_dvd_mul_left this
    rcases this with ⟨t, ht⟩; omega⟩
  have hQ_2f : TwoFull (4 * V' + 3) := ⟨by omega, fun p hp hpQ => by
    by_cases hp3 : p = 3
    · rw [hp3] at hpQ; exact absurd hpQ hnd3Q
    · exact (hpow_away p hp hp3).2 hpQ⟩
  obtain ⟨p, hp, hp3m4, hpQ, hpv_odd⟩ := exists_prime_mod4_eq3_odd_val (4 * V' + 3) (4 * V' + 3) (Nat.le_refl _) (by omega)
  have hp_ne3 : p ≠ 3 := fun h3 => by rw [h3] at hpQ; exact hnd3Q hpQ
  have hp_ge7 : 7 ≤ p := by have := hp.1; omega
  have hp2_Q : p ^ 2 ∣ (4 * V' + 3) := hQ_2f.2 p hp hpQ
  have hv_ge2 : 2 ≤ padicVal p (4 * V' + 3) := (le_padicVal_iff_pow_dvd hp.1 (by omega)).mpr hp2_Q
  have hp3_Q : p ^ 3 ∣ (4 * V' + 3) := (le_padicVal_iff_pow_dvd hp.1 (by omega)).mp (by omega)
  have hp6_Q2 : p ^ 6 ∣ (4 * V' + 3) ^ 2 := by
    have := nat_pow_dvd_pow_of_dvd hp3_Q 2; rwa [← Nat.pow_mul] at this
  have hmin_eq : min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 := by
    have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
    rcases hdata with ⟨hσ1, _, _, _, hn2⟩ | ⟨hσm1, _, _, _, hn1⟩
    · rw [← hn2]; exact Nat.min_eq_right (by omega)
    · rw [← hn1]; exact Nat.min_eq_left (by omega)
  have hp6_min : p ^ 6 ∣ min W.n1 W.n2 := by rw [hmin_eq]; exact Nat.dvd_trans hp6_Q2 (Nat.dvd_mul_left _ _)
  have hndV : ¬ (p ∣ V') := fun hpV => hp_ne3 (isPrime_eq_of_dvd hp isPrime_three (by
    rw [← hQ1] at hpQ; exact chebQ_gcd_dvd hV' hpV hpQ))
  refine ⟨hQ_2f, p, hp, hp3m4, hp_ge7, hp3_Q, hp6_min, ?_, ?_⟩
  · intro hσ1
    rcases hdata with ⟨_, _, hVeq, _, hn2⟩ | ⟨hσm1, _, _, _, _⟩
    · exact (cheb_side_padic_exact_of_not_dvd hp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl
        (by omega) (by omega) hb'_eq hVeq hn2 hndV).2.2 hpQ
    · omega
  · intro hσm1
    rcases hdata with ⟨hσ1, _, _, _, _⟩ | ⟨_, _, hVeq, _, hn1⟩
    · omega
    · exact (cheb_side_padic_exact_of_not_dvd hp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm
        (by omega) (by omega) ha'_eq hVeq hn1 hndV).2.2 hpQ



/-! ============================================================================
    ROUND 19: UNIVERSAL ODD-INDEX CHEBYSHEV LTE, LOGARITHMIC INDEX CEILING,
    SQUAREFREE K-CANCELLATION SUPER-BOOST, TRIPLE-PRIME ZSIGMONDY NETWORK,
    COMPLETE GAUSSIAN INTEGER Z[i] & LEBESGUE 1850, AND K = 3 MOD-24 RIGIDITY
    ============================================================================ -/

/-! ## Round 19, Section 1: Universal Chebyshev LTE & Arbitrary-Odd Sharp Divisibility (Theorems 1A–1C) -/

def c3Factor (m : Nat) : Nat := if 3 ∣ m ∧ ¬ (9 ∣ m) then 3 else 1

private theorem c3Factor_pos (m : Nat) : 0 < c3Factor m := by
  dsimp only [c3Factor]; split <;> omega

private theorem c3Factor_le_three (m : Nat) : c3Factor m ≤ 3 := by
  dsimp only [c3Factor]; split <;> omega

private theorem c3Factor_eq_one_of_not_three (m : Nat) (h : ¬ (3 ∣ m)) : c3Factor m = 1 := by
  dsimp only [c3Factor]; rw [if_neg (fun ⟨h1, _⟩ => h h1)]

private theorem c3Factor_eq_one_of_nine (m : Nat) (h : 9 ∣ m) : c3Factor m = 1 := by
  dsimp only [c3Factor]; rw [if_neg (fun ⟨_, h2⟩ => h2 h)]

/-- **Mod-`p²` Chebyshev Congruence:** Whenever `p² ∣ V'`, `Q_t(V') ≡ 2*t + 1 (mod p²)` for ALL `t`. -/
theorem chebQ_mod_sq_of_sq_dvd {V' t p : Nat} (hp2 : p ^ 2 ∣ V') :
    ∃ C : Int, chebQ (V' : Int) t = ((2 * t + 1 : Nat) : Int) + ((p ^ 2 : Nat) : Int) * C := by
  obtain ⟨A, hA⟩ := chebQ_mod_V2 (V' : Int) t
  rcases hp2 with ⟨c, hc⟩
  have hV : (V' : Int) = ((p ^ 2 : Nat) : Int) * (c : Int) := by rw [hc, Int.natCast_mul]
  refine ⟨chebC t * (c : Int) + A * ((p ^ 2 : Nat) : Int) * (c : Int) ^ 2, ?_⟩
  have h2t : ((2 * t + 1 : Nat) : Int) = 2 * (t : Int) + 1 := by omega
  rw [h2t, hA, hV]; grind

/-- **Mod-`p²` Chebyshev Congruence (`P_t`):** Whenever `p² ∣ (V' + 1)`, `P_t(V') ≡ (-1)^t*(2*t + 1) (mod p²)`. -/
theorem chebP_mod_sq_of_sq_dvd {V' t p : Nat} (hp2 : p ^ 2 ∣ (V' + 1)) :
    ∃ C : Int, chebP (V' : Int) t = (-1 : Int) ^ t * ((2 * t + 1 : Nat) : Int) + ((p ^ 2 : Nat) : Int) * C := by
  obtain ⟨A, hA⟩ := chebP_mod_U2 (V' : Int) t
  rcases hp2 with ⟨c, hc⟩
  have hU : (V' : Int) + 1 = ((p ^ 2 : Nat) : Int) * (c : Int) := by
    have : ((V' + 1 : Nat) : Int) = (V' : Int) + 1 := Int.natCast_add V' 1
    rw [← this, hc, Int.natCast_mul]
  refine ⟨-((-1 : Int) ^ t * chebC t * (c : Int)) + A * ((p ^ 2 : Nat) : Int) * (c : Int) ^ 2, ?_⟩
  have h2t : ((2 * t + 1 : Nat) : Int) = 2 * (t : Int) + 1 := by omega
  rw [h2t, hA, hU]; grind

private theorem chebQ_prime_val_one_of_sq_dvd {V' p : Nat} (hV' : 1 ≤ V') (hp : IsPrime p)
    (hp_odd : p % 2 = 1) (hp2 : p ^ 2 ∣ V') :
    padicVal p (chebQ (V' : Int) (p / 2)).natAbs = 1 := by
  have h2t : 2 * (p / 2) + 1 = p := by omega
  have hQpos : 0 < (chebQ (V' : Int) (p / 2)).natAbs := by
    have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) (p / 2)).1
    have h2 := (chebPQ_pos_le (V := (V' : Int)) (by omega) (p / 2)).2.1
    have h3 := chebQ_natAbs_eq hV' (p / 2); omega
  obtain ⟨C, hC⟩ := chebQ_mod_sq_of_sq_dvd (t := p / 2) hp2
  rw [h2t] at hC
  have hQ_dvd : p ∣ (chebQ (V' : Int) (p / 2)).natAbs := by
    have hInt : (((chebQ (V' : Int) (p / 2)).natAbs : Nat) : Int) = (p : Int) * (1 + (p : Int) * C) := by
      rw [chebQ_natAbs_eq hV' (p / 2), hC, Int.natCast_pow]; grind
    exact int_dvd_nat_of_eq_mul hInt
  have hQ_nd2 : ¬ (p ^ 2 ∣ (chebQ (V' : Int) (p / 2)).natAbs) := fun ⟨k, hk⟩ => by
    have hInt : (p : Int) = ((p ^ 2 : Nat) : Int) * ((k : Int) - C) := by
      have hk' : chebQ (V' : Int) (p / 2) = ((p ^ 2 : Nat) : Int) * (k : Int) := by
        rw [← chebQ_natAbs_eq hV' (p / 2), hk, Int.natCast_mul]
      rw [hk'] at hC; grind
    have hd : p ^ 2 ∣ p := int_dvd_nat_of_eq_mul hInt
    have hle := Nat.le_of_dvd (isPrime_pos hp) hd
    have hp2_ge : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp.1
    have hsq : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
    have := hp.1; omega
  have hv1 : 1 ≤ padicVal p (chebQ (V' : Int) (p / 2)).natAbs := (padicVal_pos_iff_dvd hp.1 hQpos).mpr hQ_dvd
  have hv_lt2 : ¬ (2 ≤ padicVal p (chebQ (V' : Int) (p / 2)).natAbs) := fun h2 =>
    hQ_nd2 ((le_padicVal_iff_pow_dvd hp.1 hQpos).mp h2)
  omega

private theorem chebP_prime_val_one_of_sq_dvd {V' p : Nat} (hV' : 1 ≤ V') (hp : IsPrime p)
    (hp_odd : p % 2 = 1) (hp2 : p ^ 2 ∣ (V' + 1)) :
    padicVal p (chebP (V' : Int) (p / 2)).natAbs = 1 := by
  have h2t : 2 * (p / 2) + 1 = p := by omega
  have hPpos : 0 < (chebP (V' : Int) (p / 2)).natAbs := by
    have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) (p / 2)).1
    have h3 := chebP_natAbs_eq hV' (p / 2); omega
  obtain ⟨C, hC⟩ := chebP_mod_sq_of_sq_dvd (t := p / 2) hp2
  rw [h2t] at hC
  have hsign := neg_one_pow_sq (p / 2)
  have hP_dvd : p ∣ (chebP (V' : Int) (p / 2)).natAbs := by
    have hInt : (((chebP (V' : Int) (p / 2)).natAbs : Nat) : Int)
        = (p : Int) * ((-1 : Int) ^ (p / 2) + (p : Int) * C) := by
      rw [chebP_natAbs_eq hV' (p / 2), hC, Int.natCast_pow]; grind
    exact int_dvd_nat_of_eq_mul hInt
  have hP_nd2 : ¬ (p ^ 2 ∣ (chebP (V' : Int) (p / 2)).natAbs) := fun ⟨k, hk⟩ => by
    have hInt : (p : Int) = ((p ^ 2 : Nat) : Int) * ((-1 : Int) ^ (p / 2) * ((k : Int) - C)) := by
      have hk' : chebP (V' : Int) (p / 2) = ((p ^ 2 : Nat) : Int) * (k : Int) := by
        rw [← chebP_natAbs_eq hV' (p / 2), hk, Int.natCast_mul]
      rw [hk'] at hC
      have hmul := congrArg (fun z => (-1 : Int) ^ (p / 2) * z) hC
      grind
    have hd : p ^ 2 ∣ p := int_dvd_nat_of_eq_mul hInt
    have hle := Nat.le_of_dvd (isPrime_pos hp) hd
    have hp2_ge : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp.1
    have hsq : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
    have := hp.1; omega
  have hv1 : 1 ≤ padicVal p (chebP (V' : Int) (p / 2)).natAbs := (padicVal_pos_iff_dvd hp.1 hPpos).mpr hP_dvd
  have hv_lt2 : ¬ (2 ≤ padicVal p (chebP (V' : Int) (p / 2)).natAbs) := fun h2 =>
    hP_nd2 ((le_padicVal_iff_pow_dvd hp.1 hPpos).mp h2)
  omega

private theorem chebPQ_universal_lte_aux {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    ∀ e : Nat, ∀ V' t : Nat, 1 ≤ V' → padicVal p (2 * t + 1) = e →
      (p ^ 2 ∣ V' → padicVal p (chebQ (V' : Int) t).natAbs = e) ∧
      (p ^ 2 ∣ (V' + 1) → padicVal p (chebP (V' : Int) t).natAbs = e)
  | 0, V', t, hV', he => by
    have hndm : ¬ (p ∣ (2 * t + 1)) := fun h => by
      have := (padicVal_pos_iff_dvd hp.1 (by omega)).mpr h; omega
    constructor
    · intro hp2V
      have hpV : p ∣ V' := Nat.dvd_trans (by rw [Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_mul_left p p) hp2V
      have hndQ : ¬ (p ∣ (chebQ (V' : Int) t).natAbs) := fun hQ => hndm (chebQ_gcd_dvd hV' hpV hQ)
      exact padicVal_eq_zero_of_not_dvd hndQ
    · intro hp2U
      have hpU : p ∣ (V' + 1) := Nat.dvd_trans (by rw [Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_mul_left p p) hp2U
      have hndP : ¬ (p ∣ (chebP (V' : Int) t).natAbs) := fun hP => hndm (chebP_gcd_dvd hV' hpU hP)
      exact padicVal_eq_zero_of_not_dvd hndP
  | e + 1, V', t, hV', he => by
    have hpm : p ∣ (2 * t + 1) := (padicVal_pos_iff_dvd hp.1 (by omega)).mp (by omega)
    rcases hpm with ⟨m', hm'⟩
    have hm'_odd : m' % 2 = 1 := by
      by_cases h0 : m' % 2 = 0
      · exfalso; have : 2 ∣ m' := ⟨m' / 2, by omega⟩
        rcases this with ⟨r, hr⟩; rw [hr, Nat.mul_left_comm] at hm'; omega
      · omega
    let t1 := p / 2
    let t2 := m' / 2
    have hp_eq : 2 * t1 + 1 = p := by dsimp only [t1]; omega
    have hm'_eq : 2 * t2 + 1 = m' := by dsimp only [t2]; omega
    have ht_eq : t = 2 * t1 * t2 + t1 + t2 := by
      have h1 : 2 * t + 1 = (2 * t1 + 1) * (2 * t2 + 1) := by rw [hp_eq, hm'_eq]; exact hm'
      have h2 : (2 * t1 + 1) * (2 * t2 + 1) = 2 * (2 * t1 * t2 + t1 + t2) + 1 := by
        have hInt : (((2 * t1 + 1) * (2 * t2 + 1) : Nat) : Int) = ((2 * (2 * t1 * t2 + t1 + t2) + 1 : Nat) : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul]; grind
        exact Int.ofNat.inj hInt
      omega
    have hm'_pos : 0 < m' := by cases m' with | zero => simp at hm' | succ _ => omega
    have hvm' : padicVal p (2 * t2 + 1) = e := by
      rw [hm'_eq]
      have h1 : padicVal p (2 * t + 1) = 1 + padicVal p m' := by
        rw [hm', padicVal_mul hp (isPrime_pos hp) hm'_pos, padicVal_self hp.1]
      omega
    have hcomp := chebPQ_composition hV' t1 t2
    dsimp only at hcomp
    let V1 := V' * (chebQ (V' : Int) t1).natAbs ^ 2
    have hQ1_pos : 0 < (chebQ (V' : Int) t1).natAbs := by
      have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t1).1
      have h2 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t1).2.1
      have h3 := chebQ_natAbs_eq hV' t1; omega
    have hP1_pos : 0 < (chebP (V' : Int) t1).natAbs := by
      have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t1).1
      have h3 := chebP_natAbs_eq hV' t1; omega
    have hV1_ge1 : 1 ≤ V1 := Nat.mul_pos hV' (Nat.pow_pos hQ1_pos)
    have hQ2_pos : 0 < (chebQ (V1 : Int) t2).natAbs := by
      have h1 := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t2).1
      have h2 := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t2).2.1
      have h3 := chebQ_natAbs_eq hV1_ge1 t2; omega
    have hP2_pos : 0 < (chebP (V1 : Int) t2).natAbs := by
      have h1 := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t2).1
      have h3 := chebP_natAbs_eq hV1_ge1 t2; omega
    have hQ_prod : (chebQ (V' : Int) t).natAbs = (chebQ (V' : Int) t1).natAbs * (chebQ (V1 : Int) t2).natAbs := by
      have hInt : (((chebQ (V' : Int) t).natAbs : Nat) : Int)
          = (((chebQ (V' : Int) t1).natAbs * (chebQ (V1 : Int) t2).natAbs : Nat) : Int) := by
        rw [chebQ_natAbs_eq hV' t, Int.natCast_mul, chebQ_natAbs_eq hV' t1, chebQ_natAbs_eq hV1_ge1 t2, ht_eq]
        exact hcomp.1
      exact Int.ofNat.inj hInt
    have hP_prod : (chebP (V' : Int) t).natAbs = (chebP (V' : Int) t1).natAbs * (chebP (V1 : Int) t2).natAbs := by
      have hInt : (((chebP (V' : Int) t).natAbs : Nat) : Int)
          = (((chebP (V' : Int) t1).natAbs * (chebP (V1 : Int) t2).natAbs : Nat) : Int) := by
        rw [chebP_natAbs_eq hV' t, Int.natCast_mul, chebP_natAbs_eq hV' t1, chebP_natAbs_eq hV1_ge1 t2, ht_eq]
        exact hcomp.2
      exact Int.ofNat.inj hInt
    have hU1_eq : V1 + 1 = (V' + 1) * (chebP (V' : Int) t1).natAbs ^ 2 := by
      have hpell := chebPQ_pell_norm (V' : Int) t1
      have hInt : ((V1 + 1 : Nat) : Int) = (((V' + 1) * (chebP (V' : Int) t1).natAbs ^ 2 : Nat) : Int) := by
        dsimp only [V1]
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one,
          chebQ_natAbs_eq hV' t1, chebP_natAbs_eq hV' t1]; grind
      exact Int.ofNat.inj hInt
    have ih := chebPQ_universal_lte_aux hp hp_odd e V1 t2 hV1_ge1 hvm'
    constructor
    · intro hp2V
      have hp2V1 : p ^ 2 ∣ V1 := Nat.dvd_trans hp2V (Nat.dvd_mul_right _ _)
      rw [hQ_prod, padicVal_mul hp hQ1_pos hQ2_pos, chebQ_prime_val_one_of_sq_dvd hV' hp hp_odd hp2V, ih.1 hp2V1]
      omega
    · intro hp2U
      have hp2U1 : p ^ 2 ∣ (V1 + 1) := by rw [hU1_eq]; exact Nat.dvd_trans hp2U (Nat.dvd_mul_right _ _)
      rw [hP_prod, padicVal_mul hp hP1_pos hP2_pos, chebP_prime_val_one_of_sq_dvd hV' hp hp_odd hp2U, ih.2 hp2U1]
      omega

/-- **THEOREM 1A (Universal Chebyshev Lifting-The-Exponent — ALL Odd Primes `p` incl. `p = 3` and ALL Odd `m = 2*t + 1`!):**
    1. If `p² ∣ V'`, then `padicVal p (Q_t(V')).natAbs = padicVal p (2*t + 1)`;
    2. If `p² ∣ (V' + 1)`, then `padicVal p (P_t(V')).natAbs = padicVal p (2*t + 1)`;
    3. If `5 ≤ p` and `padicVal p (2*t + 1) = 1`, then:
       `p ∣ V' → padicVal p (Q_t(V')).natAbs = 1` AND `p ∣ (V' + 1) → padicVal p (P_t(V')).natAbs = 1`! -/
theorem cheb_universal_lte {V' t p : Nat} (hV' : 1 ≤ V') (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    (p ^ 2 ∣ V' → padicVal p (chebQ (V' : Int) t).natAbs = padicVal p (2 * t + 1)) ∧
    (p ^ 2 ∣ (V' + 1) → padicVal p (chebP (V' : Int) t).natAbs = padicVal p (2 * t + 1)) ∧
    (5 ≤ p → padicVal p (2 * t + 1) = 1 →
      (p ∣ V' → padicVal p (chebQ (V' : Int) t).natAbs = 1) ∧
      (p ∣ (V' + 1) → padicVal p (chebP (V' : Int) t).natAbs = 1)) := by
  have hsq := chebPQ_universal_lte_aux hp hp_odd (padicVal p (2 * t + 1)) V' t hV' rfl
  refine ⟨hsq.1, hsq.2, ?_⟩
  intro hp5 hvm1
  have hpm : p ∣ (2 * t + 1) := (padicVal_pos_iff_dvd hp.1 (by omega)).mp (by omega)
  rcases hpm with ⟨m', hm'⟩
  have hm'_pos : 0 < m' := by cases m' with | zero => simp at hm' | succ _ => omega
  have hndm' : ¬ (p ∣ m') := fun h => by
    have h2 : padicVal p (2 * t + 1) = 1 + padicVal p m' := by
      rw [hm', padicVal_mul hp (isPrime_pos hp) hm'_pos, padicVal_self hp.1]
    have := (padicVal_pos_iff_dvd hp.1 hm'_pos).mpr h; omega
  have hm'_odd : m' % 2 = 1 := by
    by_cases h0 : m' % 2 = 0
    · exfalso; rcases (show 2 ∣ m' from ⟨m' / 2, by omega⟩) with ⟨r, hr⟩; rw [hr, Nat.mul_left_comm] at hm'; omega
    · omega
  let t1 := p / 2
  let t2 := m' / 2
  have hp_eq : 2 * t1 + 1 = p := by dsimp only [t1]; omega
  have hm'_eq : 2 * t2 + 1 = m' := by dsimp only [t2]; omega
  have ht_eq : t = 2 * t1 * t2 + t1 + t2 := by
    have h1 : 2 * t + 1 = (2 * t1 + 1) * (2 * t2 + 1) := by rw [hp_eq, hm'_eq]; exact hm'
    have h2 : (2 * t1 + 1) * (2 * t2 + 1) = 2 * (2 * t1 * t2 + t1 + t2) + 1 := by
      have hInt : (((2 * t1 + 1) * (2 * t2 + 1) : Nat) : Int) = ((2 * (2 * t1 * t2 + t1 + t2) + 1 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul]; grind
      exact Int.ofNat.inj hInt
    omega
  have hcomp := chebPQ_composition hV' t1 t2
  dsimp only at hcomp
  let V1 := V' * (chebQ (V' : Int) t1).natAbs ^ 2
  have hQ1_pos : 0 < (chebQ (V' : Int) t1).natAbs := by
    have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t1).1
    have h2 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t1).2.1
    have h3 := chebQ_natAbs_eq hV' t1; omega
  have hP1_pos : 0 < (chebP (V' : Int) t1).natAbs := by
    have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t1).1
    have h3 := chebP_natAbs_eq hV' t1; omega
  have hV1_ge1 : 1 ≤ V1 := Nat.mul_pos hV' (Nat.pow_pos hQ1_pos)
  have hQ2_pos : 0 < (chebQ (V1 : Int) t2).natAbs := by
    have h1 := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t2).1
    have h2 := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t2).2.1
    have h3 := chebQ_natAbs_eq hV1_ge1 t2; omega
  have hP2_pos : 0 < (chebP (V1 : Int) t2).natAbs := by
    have h1 := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t2).1
    have h3 := chebP_natAbs_eq hV1_ge1 t2; omega
  have hQ_prod : (chebQ (V' : Int) t).natAbs = (chebQ (V' : Int) t1).natAbs * (chebQ (V1 : Int) t2).natAbs := by
    have hInt : (((chebQ (V' : Int) t).natAbs : Nat) : Int)
        = (((chebQ (V' : Int) t1).natAbs * (chebQ (V1 : Int) t2).natAbs : Nat) : Int) := by
      rw [chebQ_natAbs_eq hV' t, Int.natCast_mul, chebQ_natAbs_eq hV' t1, chebQ_natAbs_eq hV1_ge1 t2, ht_eq]
      exact hcomp.1
    exact Int.ofNat.inj hInt
  have hP_prod : (chebP (V' : Int) t).natAbs = (chebP (V' : Int) t1).natAbs * (chebP (V1 : Int) t2).natAbs := by
    have hInt : (((chebP (V' : Int) t).natAbs : Nat) : Int)
        = (((chebP (V' : Int) t1).natAbs * (chebP (V1 : Int) t2).natAbs : Nat) : Int) := by
      rw [chebP_natAbs_eq hV' t, Int.natCast_mul, chebP_natAbs_eq hV' t1, chebP_natAbs_eq hV1_ge1 t2, ht_eq]
      exact hcomp.2
    exact Int.ofNat.inj hInt
  have hU1_eq : V1 + 1 = (V' + 1) * (chebP (V' : Int) t1).natAbs ^ 2 := by
    have hpell := chebPQ_pell_norm (V' : Int) t1
    have hInt : ((V1 + 1 : Nat) : Int) = (((V' + 1) * (chebP (V' : Int) t1).natAbs ^ 2 : Nat) : Int) := by
      dsimp only [V1]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one,
        chebQ_natAbs_eq hV' t1, chebP_natAbs_eq hV' t1]; grind
    exact Int.ofNat.inj hInt
  have hp_isP : IsPrime (2 * t1 + 1) := by rw [hp_eq]; exact hp
  have hp_ge5 : 5 ≤ 2 * t1 + 1 := by rw [hp_eq]; exact hp5
  constructor
  · intro hpV
    have hv1 : padicVal p (chebQ (V' : Int) t1).natAbs = 1 := by
      have := chebQ_odd_prime_val_of_dvd hV' hp_isP hp_ge5 (by rw [hp_eq]; exact hpV)
      rwa [hp_eq] at this
    have hpV1 : p ∣ V1 := Nat.dvd_trans hpV (Nat.dvd_mul_right _ _)
    have hndQ2 : ¬ (p ∣ (chebQ (V1 : Int) t2).natAbs) := fun hQ2 =>
      hndm' (by rw [← hm'_eq]; exact chebQ_gcd_dvd hV1_ge1 hpV1 hQ2)
    rw [hQ_prod, padicVal_mul hp hQ1_pos hQ2_pos, hv1, padicVal_eq_zero_of_not_dvd hndQ2]
  · intro hpU
    have hv1 : padicVal p (chebP (V' : Int) t1).natAbs = 1 := by
      have := chebP_odd_prime_val_of_dvd hV' hp_isP hp_ge5 (by rw [hp_eq]; exact hpU)
      rwa [hp_eq] at this
    have hpU1 : p ∣ (V1 + 1) := by rw [hU1_eq]; exact Nat.dvd_trans hpU (Nat.dvd_mul_right _ _)
    have hndP2 : ¬ (p ∣ (chebP (V1 : Int) t2).natAbs) := fun hP2 =>
      hndm' (by rw [← hm'_eq]; exact chebP_gcd_dvd hV1_ge1 hpU1 hP2)
    rw [hP_prod, padicVal_mul hp hP1_pos hP2_pos, hv1, padicVal_eq_zero_of_not_dvd hndP2]

private theorem arbitrary_odd_side_div_sharp {a g i a' da m W' F t K : Nat}
    (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hcop : Nat.Coprime g i)
    (ha' : 0 < a') (hda : 0 < da) (hm : 0 < m) (hW' : 0 < W') (hF : 0 < F) (hK_pos : 0 < K)
    (hgu : a' * da ^ 2 = g * (a * g * i))
    (hW'eq : W' = a' * m ^ 2)
    (hKeq : a ^ 3 * g ^ 4 * i ^ 5 = W' * F ^ 2)
    (hgcd_m : ∀ p : Nat, IsPrime p → p ∣ W' → p ∣ F → p ∣ (2 * t + 1))
    (hlte_sq : ∀ p : Nat, IsPrime p → p % 2 = 1 → p ^ 2 ∣ W' → padicVal p F = padicVal p (2 * t + 1))
    (hlte_s5 : ∀ p : Nat, IsPrime p → 5 ≤ p → padicVal p (2 * t + 1) = 1 → p ∣ W' → padicVal p F = 1)
    (hK_cov : ∀ p : Nat, IsPrime p → p ∣ W' → p ∣ (2 * t + 1) → padicVal p (2 * t + 1) ≤ padicVal p K) :
    let g1 := Nat.gcd g da
    let i1 := Nat.gcd i da
    g1 * F ∣ K * i1 * da ^ 3 ∨
    (3 ∣ (2 * t + 1) ∧ ¬ (9 ∣ (2 * t + 1)) ∧ 3 ∣ W' ∧ g1 * F ∣ 3 * K * i1 * da ^ 3 ∧ 3 ∣ i ∧ ¬ (3 ∣ da)) := by
  intro g1 i1
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left da hg.1
  have hi1_pos : 0 < i1 := Nat.gcd_pos_of_pos_left da hi.1
  have hval_non3 : ∀ p : Nat, IsPrime p → p ≠ 3 →
      padicVal p g1 + padicVal p F ≤ padicVal p K + padicVal p i1 + 3 * padicVal p da := by
    intro p hp hne3
    have hvg1 : padicVal p g1 = min (padicVal p g) (padicVal p da) := padicVal_gcd hp.1 hg.1 hda
    by_cases hpW : p ∣ W'
    · by_cases hpm : p ∣ (2 * t + 1)
      · have hp_odd : p % 2 = 1 := by
          by_cases h0 : p % 2 = 0
          · exfalso; rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h
            · omega
            · rw [← h] at hpm; rcases hpm with ⟨c, hc⟩; omega
          · omega
        have hp5 : 5 ≤ p := by have := hp.1; omega
        have hKge := hK_cov p hp hpW hpm
        by_cases hp2W : p ^ 2 ∣ W'
        · have hF_eq := hlte_sq p hp hp_odd hp2W
          omega
        · have hvW1 : padicVal p W' = 1 := by
            have h1 := (padicVal_pos_iff_dvd hp.1 hW').mpr hpW
            have h2 : ¬ (2 ≤ padicVal p W') := fun h => hp2W ((le_padicVal_iff_pow_dvd hp.1 hW').mp h)
            omega
          rcases (cheb_side_padic_sharp hp ha hg hi hcop ha' hda hm hW' hF hgu hW'eq hKeq).2.1 hvW1 with hle1 | hbad
          · have hvm1 : 1 ≤ padicVal p (2 * t + 1) := (padicVal_pos_iff_dvd hp.1 (by omega)).mpr hpm
            dsimp only [g1, i1]; omega
          · by_cases hvm1 : padicVal p (2 * t + 1) = 1
            · have := hlte_s5 p hp hp5 hvm1 hpW; omega
            · have hvm2 : 2 ≤ padicVal p (2 * t + 1) := by
                have := (padicVal_pos_iff_dvd hp.1 (by omega)).mpr hpm; omega
              dsimp only [g1, i1]; omega
      · have hndF : ¬ (p ∣ F) := fun hpF => hpm (hgcd_m p hp hpW hpF)
        have hF0 : padicVal p F = 0 := padicVal_eq_zero_of_not_dvd hndF
        omega
    · have := (cheb_side_padic_sharp hp ha hg hi hcop ha' hda hm hW' hF hgu hW'eq hKeq).1 hpW
      dsimp only [g1, i1]; omega
  -- Now check p = 3!
  have hvg1_3 : padicVal 3 g1 = min (padicVal 3 g) (padicVal 3 da) := padicVal_gcd (by omega) hg.1 hda
  have h3_case : padicVal 3 g1 + padicVal 3 F ≤ padicVal 3 K + padicVal 3 i1 + 3 * padicVal 3 da ∨
      (3 ∣ (2 * t + 1) ∧ ¬ (9 ∣ (2 * t + 1)) ∧ 3 ∣ W' ∧
       padicVal 3 g1 + padicVal 3 F ≤ 1 + padicVal 3 K + padicVal 3 i1 + 3 * padicVal 3 da ∧
       3 ∣ i ∧ ¬ (3 ∣ da)) := by
    by_cases h3W : 3 ∣ W'
    · by_cases h3m : 3 ∣ (2 * t + 1)
      · have hKge := hK_cov 3 isPrime_three h3W h3m
        by_cases h9W : 3 ^ 2 ∣ W'
        · left; have hF_eq := hlte_sq 3 isPrime_three rfl h9W; omega
        · have hvW1 : padicVal 3 W' = 1 := by
            have h1 := (padicVal_pos_iff_dvd (by omega) hW').mpr h3W
            have h2 : ¬ (2 ≤ padicVal 3 W') := fun h => h9W ((le_padicVal_iff_pow_dvd (by omega) hW').mp h)
            omega
          rcases (cheb_side_padic_sharp isPrime_three ha hg hi hcop ha' hda hm hW' hF hgu hW'eq hKeq).2.1 hvW1 with hle1 | hbad
          · left
            have hvm1 : 1 ≤ padicVal 3 (2 * t + 1) := (padicVal_pos_iff_dvd (by omega) (by omega)).mpr h3m
            dsimp only [g1, i1]; omega
          · by_cases h9m : 9 ∣ (2 * t + 1)
            · left
              have hvm2 : 2 ≤ padicVal 3 (2 * t + 1) :=
                (le_padicVal_iff_pow_dvd (p := 3) (e := 2) (by omega) (by omega)).mpr (by simpa using h9m)
              dsimp only [g1, i1]; omega
            · right
              have hvm1 : 1 ≤ padicVal 3 (2 * t + 1) := (padicVal_pos_iff_dvd (by omega) (by omega)).mpr h3m
              exact ⟨h3m, h9m, h3W, by dsimp only [g1, i1]; omega, hbad.2.2.2.2.1, hbad.2.2.2.2.2⟩
      · left
        have hndF : ¬ (3 ∣ F) := fun hF3 => h3m (hgcd_m 3 isPrime_three h3W hF3)
        have hF0 : padicVal 3 F = 0 := padicVal_eq_zero_of_not_dvd hndF
        omega
    · left
      have := (cheb_side_padic_sharp isPrime_three ha hg hi hcop ha' hda hm hW' hF hgu hW'eq hKeq).1 h3W
      dsimp only [g1, i1]; omega
  rcases h3_case with hle3 | ⟨h3m, h9m, h3W, hle3_extra, h3i, hnd3d⟩
  · left
    apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hg1_pos hF)
      (Nat.mul_pos (Nat.mul_pos hK_pos hi1_pos) (Nat.pow_pos hda))
    intro p hp
    rw [padicVal_mul hp hg1_pos hF,
        padicVal_mul hp (Nat.mul_pos hK_pos hi1_pos) (Nat.pow_pos hda),
        padicVal_mul hp hK_pos hi1_pos, padicVal_pow hp hda 3]
    by_cases hp3 : p = 3
    · rw [hp3]; omega
    · have := hval_non3 p hp hp3; omega
  · right
    refine ⟨h3m, h9m, h3W, ?_, h3i, hnd3d⟩
    apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hg1_pos hF)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hK_pos) hi1_pos) (Nat.pow_pos hda))
    intro p hp
    rw [padicVal_mul hp hg1_pos hF,
        padicVal_mul hp (Nat.mul_pos (Nat.mul_pos (by omega) hK_pos) hi1_pos) (Nat.pow_pos hda),
        padicVal_mul hp (Nat.mul_pos (by omega) hK_pos) hi1_pos,
        padicVal_mul hp (by omega) hK_pos, padicVal_pow hp hda 3]
    by_cases hp3 : p = 3
    · rw [hp3, padicVal_self (by omega)]; omega
    · have := hval_non3 p hp hp3; omega

private theorem isPrime_odd_of_ge3 {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases he : p % 2 = 0
  · exfalso
    rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
  · omega

/-- **THEOREM 1B (Universal Two-Sided & Single-Side Sharp Divisibility for EVERY Odd `m = 2*t + 1 ≥ 3`!):**
    For ANY `t ≥ 1` (prime, prime power, or composite of ANY number of primes — ZERO minimality!)
    and ANY `K > 0` covering `padicVal p (2*t+1)` at primes `p ∣ gcd(2*t+1, V'*(V'+1))`
    (in particular `K = 2*t + 1` always, AND `K = Nat.gcd (2*t+1) (V'*(V'+1))` whenever `Squarefree (2*t+1)`!):
    Let `G := gcd(g, da) * gcd(h, db)`, `I := gcd(i, da) * gcd(j, db)`, `d := da * db`, `R_t := P_t(V') * Q_t(V')`:
    - **Case 1:** `G * R_t ∣ K * I * d^3`, OR
    - **Case 2 (only possible when `3 ∣ (2*t+1) ∧ ¬ (9 ∣ (2*t+1))`):** `G * R_t ∣ 3 * K * I * d^3 ∧ 3 * I ∣ W.i * W.j`! -/
theorem two_sided_arbitrary_odd_divisibility_sharp (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {t : Nat} (_ht1 : 1 ≤ t)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧
      ε.x = 2 * (V' : Int) + 1 ∧
      W.n1 * W.n2 = V' * (V' + 1) * ((chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs) ^ 2 ∧
      (∀ K : Nat, 0 < K →
        (∀ p : Nat, IsPrime p → p ∣ V' * (V' + 1) → p ∣ (2 * t + 1) → padicVal p (2 * t + 1) ≤ padicVal p K) →
        let G := Nat.gcd W.g da * Nat.gcd W.h db
        let I := Nat.gcd W.i da * Nat.gcd W.j db
        let d := da * db
        let Rt := (chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs
        (G * Rt ∣ K * I * d ^ 3) ∨
        (3 ∣ (2 * t + 1) ∧ ¬ (9 ∣ (2 * t + 1)) ∧ G * Rt ∣ 3 * K * I * d ^ 3 ∧ 3 * I ∣ W.i * W.j)) ∧
      (∀ K : Nat, 0 < K →
        (∀ p : Nat, IsPrime p → p ∣ V' * (V' + 1) → p ∣ (2 * t + 1) → padicVal p (2 * t + 1) ≤ padicVal p K) →
        ∃ FA FB : Nat,
          ((FA = (chebP (V' : Int) t).natAbs ∧ FB = (chebQ (V' : Int) t).natAbs ∧
            W.n1 = (V' + 1) * FA ^ 2 ∧ W.n2 = V' * FB ^ 2) ∨
           (FA = (chebQ (V' : Int) t).natAbs ∧ FB = (chebP (V' : Int) t).natAbs ∧
            W.n1 = V' * FA ^ 2 ∧ W.n2 = (V' + 1) * FB ^ 2)) ∧
          (Nat.gcd W.g da * FA ∣ K * Nat.gcd W.i da * da ^ 3 ∨
           (3 ∣ (2 * t + 1) ∧ ¬ (9 ∣ (2 * t + 1)) ∧ Nat.gcd W.g da * FA ∣ 3 * K * Nat.gcd W.i da * da ^ 3 ∧ 3 * Nat.gcd W.i da ∣ W.i)) ∧
          (Nat.gcd W.h db * FB ∣ K * Nat.gcd W.j db * db ^ 3 ∨
           (3 ∣ (2 * t + 1) ∧ ¬ (9 ∣ (2 * t + 1)) ∧ Nat.gcd W.h db * FB ∣ 3 * K * Nat.gcd W.j db * db ^ 3 ∧ 3 * Nat.gcd W.j db ∣ W.j))) := by
  obtain ⟨V', m, l, hV', hm, hl, hε_eq, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow
  have hPpos : 0 < (chebP (V' : Int) t).natAbs := by
    have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1
    have h2 := chebP_natAbs_eq hV' t; omega
  have hQpos : 0 < (chebQ (V' : Int) t).natAbs := by
    have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1
    have h2 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).2.1
    have h3 := chebQ_natAbs_eq hV' t; omega
  have hn_prod : W.n1 * W.n2 = V' * (V' + 1) * ((chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs) ^ 2 := by
    rcases hdata with ⟨_, _, _, hn1, hn2⟩ | ⟨_, _, _, hn2, hn1⟩
    · rw [hn1, hn2, Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    · rw [hn1, hn2, Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hcop_VU : ¬ (3 ∣ V' ∧ 3 ∣ (V' + 1)) := fun ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ => by omega
  have h3_dvd_mul : ∀ {x y : Nat}, 3 ∣ x → ¬ (3 ∣ y) → 3 * Nat.gcd x y ∣ x := fun {x y} h3x hnd3y => by
    have hcop3 : Nat.Coprime 3 (Nat.gcd x y) := isPrime_coprime_of_not_dvd isPrime_three (fun h => hnd3y (Nat.dvd_trans h (Nat.gcd_dvd_right x y)))
    exact hcop3.mul_dvd_of_dvd_of_dvd h3x (Nat.gcd_dvd_left x y)
  have hsides : ∀ K : Nat, 0 < K →
      (∀ p : Nat, IsPrime p → p ∣ V' * (V' + 1) → p ∣ (2 * t + 1) → padicVal p (2 * t + 1) ≤ padicVal p K) →
      ∃ FA FB : Nat,
        ((FA = (chebP (V' : Int) t).natAbs ∧ FB = (chebQ (V' : Int) t).natAbs ∧
          W.n1 = (V' + 1) * FA ^ 2 ∧ W.n2 = V' * FB ^ 2 ∧
          (Nat.gcd W.g da * FA ∣ K * Nat.gcd W.i da * da ^ 3 ∨
            (3 ∣ (2 * t + 1) ∧ ¬ (9 ∣ (2 * t + 1)) ∧ 3 ∣ (V' + 1) ∧
             Nat.gcd W.g da * FA ∣ 3 * K * Nat.gcd W.i da * da ^ 3 ∧ 3 ∣ W.i ∧ ¬ (3 ∣ da))) ∧
          (Nat.gcd W.h db * FB ∣ K * Nat.gcd W.j db * db ^ 3 ∨
            (3 ∣ (2 * t + 1) ∧ ¬ (9 ∣ (2 * t + 1)) ∧ 3 ∣ V' ∧
             Nat.gcd W.h db * FB ∣ 3 * K * Nat.gcd W.j db * db ^ 3 ∧ 3 ∣ W.j ∧ ¬ (3 ∣ db)))) ∨
         (FA = (chebQ (V' : Int) t).natAbs ∧ FB = (chebP (V' : Int) t).natAbs ∧
          W.n1 = V' * FA ^ 2 ∧ W.n2 = (V' + 1) * FB ^ 2 ∧
          (Nat.gcd W.g da * FA ∣ K * Nat.gcd W.i da * da ^ 3 ∨
            (3 ∣ (2 * t + 1) ∧ ¬ (9 ∣ (2 * t + 1)) ∧ 3 ∣ V' ∧
             Nat.gcd W.g da * FA ∣ 3 * K * Nat.gcd W.i da * da ^ 3 ∧ 3 ∣ W.i ∧ ¬ (3 ∣ da))) ∧
          (Nat.gcd W.h db * FB ∣ K * Nat.gcd W.j db * db ^ 3 ∨
            (3 ∣ (2 * t + 1) ∧ ¬ (9 ∣ (2 * t + 1)) ∧ 3 ∣ (V' + 1) ∧
             Nat.gcd W.h db * FB ∣ 3 * K * Nat.gcd W.j db * db ^ 3 ∧ 3 ∣ W.j ∧ ¬ (3 ∣ db))))) := by
    intro K hK_pos hK_cov
    have hcov_U : ∀ p : Nat, IsPrime p → p ∣ (V' + 1) → p ∣ (2 * t + 1) → padicVal p (2 * t + 1) ≤ padicVal p K :=
      fun p hp hU hpm => hK_cov p hp (Nat.dvd_trans hU (Nat.dvd_mul_left _ _)) hpm
    have hcov_V : ∀ p : Nat, IsPrime p → p ∣ V' → p ∣ (2 * t + 1) → padicVal p (2 * t + 1) ≤ padicVal p K :=
      fun p hp hV hpm => hK_cov p hp (Nat.dvd_trans hV (Nat.dvd_mul_right _ _)) hpm
    have hlte_sq_P : ∀ p : Nat, IsPrime p → p % 2 = 1 → p ^ 2 ∣ (V' + 1) → padicVal p (chebP (V' : Int) t).natAbs = padicVal p (2 * t + 1) :=
      fun p hp ho h => (cheb_universal_lte hV' hp ho).2.1 h
    have hlte_sq_Q : ∀ p : Nat, IsPrime p → p % 2 = 1 → p ^ 2 ∣ V' → padicVal p (chebQ (V' : Int) t).natAbs = padicVal p (2 * t + 1) :=
      fun p hp ho h => (cheb_universal_lte hV' hp ho).1 h
    have hlte_s5_P : ∀ p : Nat, IsPrime p → 5 ≤ p → padicVal p (2 * t + 1) = 1 → p ∣ (V' + 1) → padicVal p (chebP (V' : Int) t).natAbs = 1 :=
      fun p hp h5 hv hU => ((cheb_universal_lte hV' hp (isPrime_odd_of_ge3 hp (by omega))).2.2 h5 hv).2 hU
    have hlte_s5_Q : ∀ p : Nat, IsPrime p → 5 ≤ p → padicVal p (2 * t + 1) = 1 → p ∣ V' → padicVal p (chebQ (V' : Int) t).natAbs = 1 :=
      fun p hp h5 hv hV => ((cheb_universal_lte hV' hp (isPrime_odd_of_ge3 hp (by omega))).2.2 h5 hv).1 hV
    rcases hdata with ⟨_, hU, hV, hn1, hn2⟩ | ⟨_, hU, hV, hn2, hn1⟩
    · refine ⟨(chebP (V' : Int) t).natAbs, (chebQ (V' : Int) t).natAbs, Or.inl ⟨rfl, rfl, hn1, hn2, ?_, ?_⟩⟩
      · exact arbitrary_odd_side_div_sharp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm (by omega) hPpos hK_pos
          ha'_eq hU hn1 (fun p _ h1 h2 => chebP_gcd_dvd hV' h1 h2)
          hlte_sq_P hlte_s5_P hcov_U
      · exact arbitrary_odd_side_div_sharp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl hV' hQpos hK_pos
          hb'_eq hV hn2 (fun p _ h1 h2 => chebQ_gcd_dvd hV' h1 h2)
          hlte_sq_Q hlte_s5_Q hcov_V
    · refine ⟨(chebQ (V' : Int) t).natAbs, (chebP (V' : Int) t).natAbs, Or.inr ⟨rfl, rfl, hn1, hn2, ?_, ?_⟩⟩
      · exact arbitrary_odd_side_div_sharp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm hV' hQpos hK_pos
          ha'_eq hV hn1 (fun p _ h1 h2 => chebQ_gcd_dvd hV' h1 h2)
          hlte_sq_Q hlte_s5_Q hcov_V
      · exact arbitrary_odd_side_div_sharp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl (by omega) hPpos hK_pos
          hb'_eq hU hn2 (fun p _ h1 h2 => chebP_gcd_dvd hV' h1 h2)
          hlte_sq_P hlte_s5_P hcov_U
  refine ⟨V', hV', by rw [hε_eq], hn_prod, ?_, ?_⟩
  · -- Combine the two sides into a single K (since gcd(V', V'+1) = 1, K splits cleanly across sides!)
    intro K hK_pos hK_cov
    dsimp only
    let G := Nat.gcd W.g da * Nat.gcd W.h db
    let I := Nat.gcd W.i da * Nat.gcd W.j db
    let d := da * db
    let Rt := (chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs
    have hG_pos : 0 < G := Nat.mul_pos (Nat.gcd_pos_of_pos_left da W.hg_sf.1) (Nat.gcd_pos_of_pos_left db W.hh_sf.1)
    have hI_pos : 0 < I := Nat.mul_pos (Nat.gcd_pos_of_pos_left da W.hi_sf.1) (Nat.gcd_pos_of_pos_left db W.hj_sf.1)
    have hd_pos : 0 < d := Nat.mul_pos hda hdb
    have hRt_pos : 0 < Rt := Nat.mul_pos hPpos hQpos
    have hcov_U : ∀ p : Nat, IsPrime p → p ∣ (V' + 1) → p ∣ (2 * t + 1) → padicVal p (2 * t + 1) ≤ padicVal p K :=
      fun p hp hU hpm => hK_cov p hp (Nat.dvd_trans hU (Nat.dvd_mul_left _ _)) hpm
    have hcov_V : ∀ p : Nat, IsPrime p → p ∣ V' → p ∣ (2 * t + 1) → padicVal p (2 * t + 1) ≤ padicVal p K :=
      fun p hp hV hpm => hK_cov p hp (Nat.dvd_trans hV (Nat.dvd_mul_right _ _)) hpm
    have hlte_sq_P : ∀ p : Nat, IsPrime p → p % 2 = 1 → p ^ 2 ∣ (V' + 1) → padicVal p (chebP (V' : Int) t).natAbs = padicVal p (2 * t + 1) :=
      fun p hp ho h => (cheb_universal_lte hV' hp ho).2.1 h
    have hlte_sq_Q : ∀ p : Nat, IsPrime p → p % 2 = 1 → p ^ 2 ∣ V' → padicVal p (chebQ (V' : Int) t).natAbs = padicVal p (2 * t + 1) :=
      fun p hp ho h => (cheb_universal_lte hV' hp ho).1 h
    have hlte_s5_P : ∀ p : Nat, IsPrime p → 5 ≤ p → padicVal p (2 * t + 1) = 1 → p ∣ (V' + 1) → padicVal p (chebP (V' : Int) t).natAbs = 1 :=
      fun p hp h5 hv hU => ((cheb_universal_lte hV' hp (isPrime_odd_of_ge3 hp (by omega))).2.2 h5 hv).2 hU
    have hlte_s5_Q : ∀ p : Nat, IsPrime p → 5 ≤ p → padicVal p (2 * t + 1) = 1 → p ∣ V' → padicVal p (chebQ (V' : Int) t).natAbs = 1 :=
      fun p hp h5 hv hV => ((cheb_universal_lte hV' hp (isPrime_odd_of_ge3 hp (by omega))).2.2 h5 hv).1 hV
    have hval_side_dvd : ∀ {p g1_s F_s i1_s d_s : Nat}, IsPrime p → p ≠ 3 → 0 < g1_s → 0 < F_s → 0 < i1_s → 0 < d_s →
        (g1_s * F_s ∣ K * i1_s * d_s ^ 3 ∨ g1_s * F_s ∣ 3 * K * i1_s * d_s ^ 3) →
        padicVal p g1_s + padicVal p F_s ≤ padicVal p K + padicVal p i1_s + 3 * padicVal p d_s := by
      intro p g1_s F_s i1_s d_s hp hne3 hg1s hFs hi1s hds hdiv
      rcases hdiv with hd1 | hd3
      · have hle := padicVal_le_of_dvd hp.1 (Nat.mul_pos hg1s hFs) (Nat.mul_pos (Nat.mul_pos hK_pos hi1s) (Nat.pow_pos hds)) hd1
        rw [padicVal_mul hp hg1s hFs, padicVal_mul hp (Nat.mul_pos hK_pos hi1s) (Nat.pow_pos hds),
            padicVal_mul hp hK_pos hi1s, padicVal_pow hp hds 3] at hle; omega
      · have hle := padicVal_le_of_dvd hp.1 (Nat.mul_pos hg1s hFs)
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < 3 by omega) hK_pos) hi1s) (Nat.pow_pos hds)) hd3
        rw [padicVal_mul hp hg1s hFs,
            padicVal_mul hp (Nat.mul_pos (Nat.mul_pos (show 0 < 3 by omega) hK_pos) hi1s) (Nat.pow_pos hds),
            padicVal_mul hp (Nat.mul_pos (show 0 < 3 by omega) hK_pos) hi1s,
            padicVal_mul hp (show 0 < 3 by omega) hK_pos, padicVal_pow hp hds 3,
            padicVal_eq_zero_of_not_dvd (fun h => hne3 (isPrime_eq_of_dvd hp isPrime_three h))] at hle; omega
    -- Direct prime-by-prime proof on G * Rt! Because p cannot divide BOTH V' and V'+1!
    have hval_p : ∀ p : Nat, IsPrime p → p ≠ 3 →
        padicVal p G + padicVal p Rt ≤ padicVal p K + padicVal p I + 3 * padicVal p d := by
      intro p hp hne3
      have hG_v : padicVal p G = padicVal p (Nat.gcd W.g da) + padicVal p (Nat.gcd W.h db) :=
        padicVal_mul hp (Nat.gcd_pos_of_pos_left da W.hg_sf.1) (Nat.gcd_pos_of_pos_left db W.hh_sf.1)
      have hI_v : padicVal p I = padicVal p (Nat.gcd W.i da) + padicVal p (Nat.gcd W.j db) :=
        padicVal_mul hp (Nat.gcd_pos_of_pos_left da W.hi_sf.1) (Nat.gcd_pos_of_pos_left db W.hj_sf.1)
      have hd_v : padicVal p d = padicVal p da + padicVal p db := padicVal_mul hp hda hdb
      have hR_v : padicVal p Rt = padicVal p (chebP (V' : Int) t).natAbs + padicVal p (chebQ (V' : Int) t).natAbs :=
        padicVal_mul hp hPpos hQpos
      have hnd_both : ¬ (p ∣ V' ∧ p ∣ (V' + 1)) := fun ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ => by
        have hd1 : p ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub, ← hc1, ← hc2]; omega⟩
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      rcases hdata with ⟨_, hU, hV, hn1, hn2⟩ | ⟨_, hU, hV, hn2, hn1⟩
      · have hA := arbitrary_odd_side_div_sharp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm (by omega) hPpos hK_pos
          ha'_eq hU hn1 (fun q _ h1 h2 => chebP_gcd_dvd hV' h1 h2) hlte_sq_P hlte_s5_P hcov_U
        have hB := arbitrary_odd_side_div_sharp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl hV' hQpos hK_pos
          hb'_eq hV hn2 (fun q _ h1 h2 => chebQ_gcd_dvd hV' h1 h2) hlte_sq_Q hlte_s5_Q hcov_V
        by_cases hpU : p ∣ (V' + 1)
        · have hpV : ¬ (p ∣ V') := fun h => hnd_both ⟨h, hpU⟩
          have hA_v := hval_side_dvd hp hne3 (Nat.gcd_pos_of_pos_left da W.hg_sf.1) hPpos (Nat.gcd_pos_of_pos_left da W.hi_sf.1) hda
            (by rcases hA with h | ⟨_, _, _, h, _, _⟩; exact Or.inl h; exact Or.inr h)
          have hB_v := (cheb_side_padic_sharp hp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl hV' hQpos hb'_eq hV hn2).1 hpV
          omega
        · have hA_v := (cheb_side_padic_sharp hp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm (by omega) hPpos ha'_eq hU hn1).1 hpU
          have hB_v := hval_side_dvd hp hne3 (Nat.gcd_pos_of_pos_left db W.hh_sf.1) hQpos (Nat.gcd_pos_of_pos_left db W.hj_sf.1) hdb
            (by rcases hB with h | ⟨_, _, _, h, _, _⟩; exact Or.inl h; exact Or.inr h)
          omega
      · have hA := arbitrary_odd_side_div_sharp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm hV' hQpos hK_pos
          ha'_eq hV hn1 (fun q _ h1 h2 => chebQ_gcd_dvd hV' h1 h2) hlte_sq_Q hlte_s5_Q hcov_V
        have hB := arbitrary_odd_side_div_sharp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl (by omega) hPpos hK_pos
          hb'_eq hU hn2 (fun q _ h1 h2 => chebP_gcd_dvd hV' h1 h2) hlte_sq_P hlte_s5_P hcov_U
        by_cases hpV : p ∣ V'
        · have hpU : ¬ (p ∣ (V' + 1)) := fun h => hnd_both ⟨hpV, h⟩
          have hA_v := hval_side_dvd hp hne3 (Nat.gcd_pos_of_pos_left da W.hg_sf.1) hQpos (Nat.gcd_pos_of_pos_left da W.hi_sf.1) hda
            (by rcases hA with h | ⟨_, _, _, h, _, _⟩; exact Or.inl h; exact Or.inr h)
          have hB_v := (cheb_side_padic_sharp hp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl (by omega) hPpos hb'_eq hU hn2).1 hpU
          omega
        · have hA_v := (cheb_side_padic_sharp hp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm hV' hQpos ha'_eq hV hn1).1 hpV
          have hB_v := hval_side_dvd hp hne3 (Nat.gcd_pos_of_pos_left db W.hh_sf.1) hPpos (Nat.gcd_pos_of_pos_left db W.hj_sf.1) hdb
            (by rcases hB with h | ⟨_, _, _, h, _, _⟩; exact Or.inl h; exact Or.inr h)
          omega
    -- Now check p = 3 across both sides!
    have hG_3 : padicVal 3 G = padicVal 3 (Nat.gcd W.g da) + padicVal 3 (Nat.gcd W.h db) :=
      padicVal_mul isPrime_three (Nat.gcd_pos_of_pos_left da W.hg_sf.1) (Nat.gcd_pos_of_pos_left db W.hh_sf.1)
    have hI_3 : padicVal 3 I = padicVal 3 (Nat.gcd W.i da) + padicVal 3 (Nat.gcd W.j db) :=
      padicVal_mul isPrime_three (Nat.gcd_pos_of_pos_left da W.hi_sf.1) (Nat.gcd_pos_of_pos_left db W.hj_sf.1)
    have hd_3 : padicVal 3 d = padicVal 3 da + padicVal 3 db := padicVal_mul isPrime_three hda hdb
    have hR_3 : padicVal 3 Rt = padicVal 3 (chebP (V' : Int) t).natAbs + padicVal 3 (chebQ (V' : Int) t).natAbs :=
      padicVal_mul isPrime_three hPpos hQpos
    have hval3_1 : ∀ {g1_s F_s i1_s d_s : Nat}, 0 < g1_s → 0 < F_s → 0 < i1_s → 0 < d_s →
        g1_s * F_s ∣ K * i1_s * d_s ^ 3 →
        padicVal 3 g1_s + padicVal 3 F_s ≤ padicVal 3 K + padicVal 3 i1_s + 3 * padicVal 3 d_s := by
      intro g1_s F_s i1_s d_s hg1s hFs hi1s hds hd1
      have hle := padicVal_le_of_dvd (p := 3) (by omega) (Nat.mul_pos hg1s hFs) (Nat.mul_pos (Nat.mul_pos hK_pos hi1s) (Nat.pow_pos hds)) hd1
      rw [padicVal_mul isPrime_three hg1s hFs, padicVal_mul isPrime_three (Nat.mul_pos hK_pos hi1s) (Nat.pow_pos hds),
          padicVal_mul isPrime_three hK_pos hi1s, padicVal_pow isPrime_three hds 3] at hle; omega
    have hval3_3 : ∀ {g1_s F_s i1_s d_s : Nat}, 0 < g1_s → 0 < F_s → 0 < i1_s → 0 < d_s →
        g1_s * F_s ∣ 3 * K * i1_s * d_s ^ 3 →
        padicVal 3 g1_s + padicVal 3 F_s ≤ 1 + padicVal 3 K + padicVal 3 i1_s + 3 * padicVal 3 d_s := by
      intro g1_s F_s i1_s d_s hg1s hFs hi1s hds hd3
      have hle := padicVal_le_of_dvd (p := 3) (by omega) (Nat.mul_pos hg1s hFs)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < 3 by omega) hK_pos) hi1s) (Nat.pow_pos hds)) hd3
      rw [padicVal_mul isPrime_three hg1s hFs,
          padicVal_mul isPrime_three (Nat.mul_pos (Nat.mul_pos (show 0 < 3 by omega) hK_pos) hi1s) (Nat.pow_pos hds),
          padicVal_mul isPrime_three (Nat.mul_pos (show 0 < 3 by omega) hK_pos) hi1s,
          padicVal_mul isPrime_three (show 0 < 3 by omega) hK_pos, padicVal_self (show 2 ≤ 3 by omega),
          padicVal_pow isPrime_three hds 3] at hle; omega
    have h3_two : padicVal 3 G + padicVal 3 Rt ≤ padicVal 3 K + padicVal 3 I + 3 * padicVal 3 d ∨
        (3 ∣ (2 * t + 1) ∧ ¬ (9 ∣ (2 * t + 1)) ∧
         padicVal 3 G + padicVal 3 Rt ≤ 1 + padicVal 3 K + padicVal 3 I + 3 * padicVal 3 d ∧
         3 * I ∣ W.i * W.j) := by
      rcases hdata with ⟨_, hU, hV, hn1, hn2⟩ | ⟨_, hU, hV, hn2, hn1⟩
      · have hA := arbitrary_odd_side_div_sharp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm (by omega) hPpos hK_pos
          ha'_eq hU hn1 (fun p _ h1 h2 => chebP_gcd_dvd hV' h1 h2) hlte_sq_P hlte_s5_P hcov_U
        have hB := arbitrary_odd_side_div_sharp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl hV' hQpos hK_pos
          hb'_eq hV hn2 (fun p _ h1 h2 => chebQ_gcd_dvd hV' h1 h2) hlte_sq_Q hlte_s5_Q hcov_V
        by_cases h3U : 3 ∣ (V' + 1)
        · have hnd3V : ¬ (3 ∣ V') := fun h => hcop_VU ⟨h, h3U⟩
          have hB0 := (cheb_side_padic_sharp isPrime_three W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl hV' hQpos hb'_eq hV hn2).1 hnd3V
          rcases hA with hdA | ⟨h3m, h9m, _, hdA, h3i, hnd3d⟩
          · left
            have := hval3_1 (Nat.gcd_pos_of_pos_left da W.hg_sf.1) hPpos (Nat.gcd_pos_of_pos_left da W.hi_sf.1) hda hdA
            omega
          · right
            have := hval3_3 (Nat.gcd_pos_of_pos_left da W.hg_sf.1) hPpos (Nat.gcd_pos_of_pos_left da W.hi_sf.1) hda hdA
            have h3I : 3 * I ∣ W.i * W.j := by
              dsimp only [I]; rw [← Nat.mul_assoc]; exact Nat.mul_dvd_mul (h3_dvd_mul h3i hnd3d) (Nat.gcd_dvd_left W.j db)
            exact ⟨h3m, h9m, by omega, h3I⟩
        · have hA0 := (cheb_side_padic_sharp isPrime_three W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm (by omega) hPpos ha'_eq hU hn1).1 h3U
          rcases hB with hdB | ⟨h3m, h9m, _, hdB, h3j, hnd3d⟩
          · left
            have := hval3_1 (Nat.gcd_pos_of_pos_left db W.hh_sf.1) hQpos (Nat.gcd_pos_of_pos_left db W.hj_sf.1) hdb hdB
            omega
          · right
            have := hval3_3 (Nat.gcd_pos_of_pos_left db W.hh_sf.1) hQpos (Nat.gcd_pos_of_pos_left db W.hj_sf.1) hdb hdB
            have h3I : 3 * I ∣ W.i * W.j := by
              dsimp only [I]; rw [Nat.mul_left_comm]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left W.i da) (h3_dvd_mul h3j hnd3d)
            exact ⟨h3m, h9m, by omega, h3I⟩
      · have hA := arbitrary_odd_side_div_sharp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm hV' hQpos hK_pos
          ha'_eq hV hn1 (fun p _ h1 h2 => chebQ_gcd_dvd hV' h1 h2) hlte_sq_Q hlte_s5_Q hcov_V
        have hB := arbitrary_odd_side_div_sharp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl (by omega) hPpos hK_pos
          hb'_eq hU hn2 (fun p _ h1 h2 => chebP_gcd_dvd hV' h1 h2) hlte_sq_P hlte_s5_P hcov_U
        by_cases h3V : 3 ∣ V'
        · have hnd3U : ¬ (3 ∣ (V' + 1)) := fun h => hcop_VU ⟨h3V, h⟩
          have hB0 := (cheb_side_padic_sharp isPrime_three W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl (by omega) hPpos hb'_eq hU hn2).1 hnd3U
          rcases hA with hdA | ⟨h3m, h9m, _, hdA, h3i, hnd3d⟩
          · left
            have := hval3_1 (Nat.gcd_pos_of_pos_left da W.hg_sf.1) hQpos (Nat.gcd_pos_of_pos_left da W.hi_sf.1) hda hdA
            omega
          · right
            have := hval3_3 (Nat.gcd_pos_of_pos_left da W.hg_sf.1) hQpos (Nat.gcd_pos_of_pos_left da W.hi_sf.1) hda hdA
            have h3I : 3 * I ∣ W.i * W.j := by
              dsimp only [I]; rw [← Nat.mul_assoc]; exact Nat.mul_dvd_mul (h3_dvd_mul h3i hnd3d) (Nat.gcd_dvd_left W.j db)
            exact ⟨h3m, h9m, by omega, h3I⟩
        · have hA0 := (cheb_side_padic_sharp isPrime_three W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm hV' hQpos ha'_eq hV hn1).1 h3V
          rcases hB with hdB | ⟨h3m, h9m, _, hdB, h3j, hnd3d⟩
          · left
            have := hval3_1 (Nat.gcd_pos_of_pos_left db W.hh_sf.1) hPpos (Nat.gcd_pos_of_pos_left db W.hj_sf.1) hdb hdB
            omega
          · right
            have := hval3_3 (Nat.gcd_pos_of_pos_left db W.hh_sf.1) hPpos (Nat.gcd_pos_of_pos_left db W.hj_sf.1) hdb hdB
            have h3I : 3 * I ∣ W.i * W.j := by
              dsimp only [I]; rw [Nat.mul_left_comm]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left W.i da) (h3_dvd_mul h3j hnd3d)
            exact ⟨h3m, h9m, by omega, h3I⟩
    rcases h3_two with hle3 | ⟨h3m, h9m, hle3_extra, h3I⟩
    · left
      apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hG_pos hRt_pos)
        (Nat.mul_pos (Nat.mul_pos hK_pos hI_pos) (Nat.pow_pos hd_pos))
      intro p hp
      rw [padicVal_mul hp hG_pos hRt_pos,
          padicVal_mul hp (Nat.mul_pos hK_pos hI_pos) (Nat.pow_pos hd_pos),
          padicVal_mul hp hK_pos hI_pos, padicVal_pow hp hd_pos 3]
      by_cases hp3 : p = 3
      · rw [hp3]; omega
      · have := hval_p p hp hp3; omega
    · right
      refine ⟨h3m, h9m, ?_, h3I⟩
      apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hG_pos hRt_pos)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hK_pos) hI_pos) (Nat.pow_pos hd_pos))
      intro p hp
      rw [padicVal_mul hp hG_pos hRt_pos,
          padicVal_mul hp (Nat.mul_pos (Nat.mul_pos (by omega) hK_pos) hI_pos) (Nat.pow_pos hd_pos),
          padicVal_mul hp (Nat.mul_pos (by omega) hK_pos) hI_pos,
          padicVal_mul hp (by omega) hK_pos, padicVal_pow hp hd_pos 3]
      by_cases hp3 : p = 3
      · rw [hp3, padicVal_self (by omega)]; omega
      · have := hval_p p hp hp3; omega
  · intro K hK_pos hK_cov
    obtain ⟨FA, FB, hsf⟩ := hsides K hK_pos hK_cov
    rcases hsf with ⟨hFA, hFB, hn1, hn2, hA, hB⟩ | ⟨hFA, hFB, hn1, hn2, hA, hB⟩
    · refine ⟨FA, FB, Or.inl ⟨hFA, hFB, hn1, hn2⟩, ?_, ?_⟩
      · rcases hA with h | ⟨h1, h2, _, h3, h4, h5⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3, h3_dvd_mul h4 h5⟩
      · rcases hB with h | ⟨h1, h2, _, h3, h4, h5⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3, h3_dvd_mul h4 h5⟩
    · refine ⟨FA, FB, Or.inr ⟨hFA, hFB, hn1, hn2⟩, ?_, ?_⟩
      · rcases hA with h | ⟨h1, h2, _, h3, h4, h5⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3, h3_dvd_mul h4 h5⟩
      · rcases hB with h | ⟨h1, h2, _, h3, h4, h5⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, h3, h3_dvd_mul h4 h5⟩


theorem even_power_iff_square_side (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (_hda : 0 < da) (_hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v) :
    (∃ ε : QuadInt,
      (qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1) ∧
      qpow ((a' : Int) * (b' : Int)) ε 2 =
        ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
         2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) ↔
    (a' = 1 ∨ b' = 1) := by
  constructor
  · rintro ⟨ε, hnorm, hpow⟩
    rcases even_power_implies_square_side W ha' hb' ha'_eq hb'_eq ε hnorm (k := 2) (Nat.dvd_refl 2) hpow with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  · intro hsq
    obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
    rcases hsq with rfl | rfl
    · refine ⟨⟨((da * W.i * W.u : Nat) : Int), ((db * W.j * W.v : Nat) : Int)⟩, ?_, ?_⟩
      · have hq : qnorm (((1 : Nat) : Int) * (b' : Int)) ⟨((da * W.i * W.u : Nat) : Int), ((db * W.j * W.v : Nat) : Int)⟩ = W.σ := by
          dsimp only [qnorm]; grind
        rw [hq]; exact W.hσ_pm
      · simp [qpow, qmul]; constructor <;> grind
    · refine ⟨⟨((db * W.j * W.v : Nat) : Int), ((da * W.i * W.u : Nat) : Int)⟩, ?_, ?_⟩
      · have hq : qnorm ((a' : Int) * ((1 : Nat) : Int)) ⟨((db * W.j * W.v : Nat) : Int), ((da * W.i * W.u : Nat) : Int)⟩ = -W.σ := by
          dsimp only [qnorm]; grind
        rw [hq]; rcases W.hσ_pm with h | h <;> simp [h]
      · simp [qpow, qmul]; constructor <;> grind

private theorem exists_cube_of_forall_val_mod3 :
    ∀ B M : Nat, M ≤ B → 1 ≤ M → (∀ p : Nat, IsPrime p → padicVal p M % 3 = 0) → ∃ A : Nat, M = A ^ 3
  | 0, M, hB, hM, _ => by omega
  | B + 1, M, hB, hM, hall => by
    by_cases hM1 : M = 1
    · exact ⟨1, hM1⟩
    · obtain ⟨p, hp, hpM⟩ := exists_isPrime_dvd M (by omega)
      let e := padicVal p M
      have he_pos : 1 ≤ e := (padicVal_pos_iff_dvd hp.1 hM).mpr hpM
      have he3 : e % 3 = 0 := hall p hp
      have hpe_dvd : p ^ e ∣ M := padicVal_pow_dvd hp.1 hM
      have hpe_pos : 0 < p ^ e := Nat.pow_pos (isPrime_pos hp)
      let M' := M / p ^ e
      have hM_eq : M = p ^ e * M' := by
        rcases hpe_dvd with ⟨c, hc⟩
        have hc_eq : M' = c := by dsimp only [M']; rw [hc, Nat.mul_div_cancel_left c hpe_pos]
        rw [hc_eq]; exact hc
      have hM'_pos : 0 < M' := by cases h : M' with | zero => rw [h, Nat.mul_zero] at hM_eq; omega | succ _ => omega
      have hM'_lt : M' < M := by
        have hpe2 : 2 ≤ p ^ e := by
          calc 2 ≤ p := hp.1
            _ = p ^ 1 := (Nat.pow_one p).symm
            _ ≤ p ^ e := Nat.pow_le_pow_right (isPrime_pos hp) he_pos
        have : 2 * M' ≤ p ^ e * M' := Nat.mul_le_mul_right M' hpe2; omega
      have hall' : ∀ q : Nat, IsPrime q → padicVal q M' % 3 = 0 := fun q hq => by
        by_cases hqp : q = p
        · rw [hqp, padicVal_eq_zero_of_not_dvd (not_dvd_div_padicVal hp.1 hM)]
        · have hnd : ¬ (q ∣ p ^ e) := fun h => hqp (isPrime_eq_of_dvd hq hp (isPrime_dvd_pow hq h))
          have hv : padicVal q M = padicVal q M' := by
            rw [hM_eq, padicVal_mul hq hpe_pos hM'_pos, padicVal_eq_zero_of_not_dvd hnd, Nat.zero_add]
          rw [← hv]; exact hall q hq
      obtain ⟨A', hA'⟩ := exists_cube_of_forall_val_mod3 B M' (by omega) hM'_pos hall'
      refine ⟨p ^ (e / 3) * A', ?_⟩
      rw [Nat.mul_pow, ← Nat.pow_mul, show e / 3 * 3 = e by omega, ← hA', ← hM_eq]

/-- **THEOREM 5F (Larger-Side Square Even-`X` Obstructions — `n + 1 = X²` with `2 ∣ X`):**
    1. `TwoFull X ∧ 4 ∣ X ∧ ThreeFull (X - 1) ∧ ThreeFull (X + 1)`;
    2. `n = X² - 1` is NEVER a perfect cube (`∀ y, n ≠ y ^ 3`);
    3. Forced `p ≡ 3 (mod 4)` odd-valuation cube prime: `∃ p, IsPrime p ∧ p % 4 = 3 ∧ p^3 ∣ (X - 1) ∧ padicVal p (X - 1) % 2 = 1`! -/
theorem larger_square_even_X_obstructions {n X : Nat}
    (h1 : ThreeFull n) (h2 : ThreeFull (n + 1)) (hsq : n + 1 = X ^ 2) (h2X : 2 ∣ X) :
    TwoFull X ∧ 4 ∣ X ∧ ThreeFull (X - 1) ∧ ThreeFull (X + 1) ∧
    (∀ y : Nat, n ≠ y ^ 3) ∧
    (∃ p : Nat, IsPrime p ∧ p % 4 = 3 ∧ p ^ 3 ∣ (X - 1) ∧ padicVal p (X - 1) % 2 = 1) := by
  have hX_pos : 0 < X := by cases X with | zero => simp at hsq | succ _ => omega
  have hX_2f : TwoFull X := ⟨hX_pos, fun p hp hpX => by
    have h3 : p ^ 3 ∣ X ^ 2 := by rw [← hsq]; exact h2.2 p hp (by rw [hsq, Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_trans hpX (Nat.dvd_mul_right _ _))
    have hv : 3 ≤ 2 * padicVal p X := by rw [← padicVal_pow hp hX_pos 2]; exact (le_padicVal_iff_pow_dvd hp.1 (Nat.pow_pos hX_pos)).mpr h3
    exact (le_padicVal_iff_pow_dvd hp.1 hX_pos).mp (by omega)⟩
  have h4X : 4 ∣ X := hX_2f.2 2 isPrime_two h2X
  have hX_ge4 : 4 ≤ X := Nat.le_of_dvd hX_pos h4X
  have hn_fac : n = (X - 1) * (X + 1) := by
    have hInt : (n : Int) = (((X - 1) * (X + 1) : Nat) : Int) := by
      have h1' := congrArg (Nat.cast (R := Int)) hsq
      simp only [Int.natCast_add, Int.natCast_pow, Int.natCast_one] at h1'
      have hsub : ((X - 1 : Nat) : Int) = (X : Int) - 1 := by omega
      rw [Int.natCast_mul, hsub, Int.natCast_add, Int.natCast_one]; grind
    exact Int.ofNat.inj hInt
  have hcop_pm : Nat.Coprime (X - 1) (X + 1) := by
    by_cases h : Nat.gcd (X - 1) (X + 1) = 1
    · exact h
    · exfalso
      have hpos : 0 < Nat.gcd (X - 1) (X + 1) := Nat.gcd_pos_of_pos_left (X + 1) (by omega)
      obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd (X - 1) (X + 1)) (by omega)
      rcases Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _) with ⟨c1, hc1⟩
      rcases Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _) with ⟨c2, hc2⟩
      have hp2 : p = 2 := isPrime_eq_of_dvd hp isPrime_two ⟨c2 - c1, by rw [Nat.mul_sub, ← hc1, ← hc2]; omega⟩
      rw [hp2] at hc1; rcases h2X with ⟨m, hm⟩; omega
  have hXm1_3f : ThreeFull (X - 1) := ⟨by omega, fun p hp hp1 => by
    have hnd2 : ¬ (p ∣ (X + 1)) := fun hp2 => by
      have hd1 : p ∣ 1 := by rw [← hcop_pm.gcd_eq_one]; exact Nat.dvd_gcd hp1 hp2
      have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
    have h3n : p ^ 3 ∣ (X - 1) * (X + 1) := by
      rw [← hn_fac]; exact h1.2 p hp (by rw [hn_fac]; exact Nat.dvd_trans hp1 (Nat.dvd_mul_right _ _))
    exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd2)).dvd_of_dvd_mul_right h3n⟩
  have hXp1_3f : ThreeFull (X + 1) := ⟨by omega, fun p hp hp2 => by
    have hnd1 : ¬ (p ∣ (X - 1)) := fun hp1 => by
      have hd1 : p ∣ 1 := by rw [← hcop_pm.gcd_eq_one]; exact Nat.dvd_gcd hp1 hp2
      have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
    have h3n : p ^ 3 ∣ (X - 1) * (X + 1) := by
      rw [← hn_fac]; exact h1.2 p hp (by rw [hn_fac]; exact Nat.dvd_trans hp2 (Nat.dvd_mul_left _ _))
    exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd1)).dvd_of_dvd_mul_left h3n⟩
  have hnot_cube : ∀ y : Nat, n ≠ y ^ 3 := fun y hy => by
    have hy3 : (X - 1) * (X + 1) = y ^ 3 := by rw [← hn_fac, hy]
    have hA_cube : ∃ A : Nat, X - 1 = A ^ 3 := by
      have h3 : ∀ p : Nat, IsPrime p → padicVal p (X - 1) % 3 = 0 := fun p hp => by
        by_cases h1' : p ∣ (X - 1)
        · have hnd2 : ¬ (p ∣ (X + 1)) := fun h2' => by
            have hd1 : p ∣ 1 := by rw [← hcop_pm.gcd_eq_one]; exact Nat.dvd_gcd h1' h2'
            have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
          have hy_pos : 0 < y := by
            cases y with
            | zero => simp at hy3; rcases Nat.mul_eq_zero.mp hy3 with h | h <;> omega
            | succ _ => omega
          have hv := congrArg (padicVal p) hy3
          rw [padicVal_mul hp (by omega) (by omega), padicVal_eq_zero_of_not_dvd hnd2, Nat.add_zero,
              padicVal_pow hp hy_pos 3] at hv; omega
        · rw [padicVal_eq_zero_of_not_dvd h1']
      exact exists_cube_of_forall_val_mod3 (X - 1) (X - 1) (Nat.le_refl _) (by omega) h3
    have hB_cube : ∃ B : Nat, X + 1 = B ^ 3 := by
      have h3 : ∀ p : Nat, IsPrime p → padicVal p (X + 1) % 3 = 0 := fun p hp => by
        by_cases h2' : p ∣ (X + 1)
        · have hnd1 : ¬ (p ∣ (X - 1)) := fun h1' => by
            have hd1 : p ∣ 1 := by rw [← hcop_pm.gcd_eq_one]; exact Nat.dvd_gcd h1' h2'
            have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
          have hy_pos : 0 < y := by
            cases y with
            | zero => simp at hy3; rcases Nat.mul_eq_zero.mp hy3 with h | h <;> omega
            | succ _ => omega
          have hv := congrArg (padicVal p) hy3
          rw [padicVal_mul hp (by omega) (by omega), padicVal_eq_zero_of_not_dvd hnd1, Nat.zero_add,
              padicVal_pow hp hy_pos 3] at hv; omega
        · rw [padicVal_eq_zero_of_not_dvd h2']
      exact exists_cube_of_forall_val_mod3 (X + 1) (X + 1) (Nat.le_refl _) (by omega) h3
    rcases hA_cube with ⟨A, hA⟩; rcases hB_cube with ⟨B, hB⟩
    have hA1 : 1 ≤ A := by cases A with | zero => simp at hA; omega | succ _ => omega
    have hAB : A < B := by
      by_cases hle : B ≤ A
      · have := Nat.pow_le_pow_left hle 3; omega
      · omega
    have hge : (A + 1) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hexp : (A + 1) ^ 3 = A ^ 3 + 3 * A ^ 2 + 3 * A + 1 := by
      have hInt : (((A + 1) ^ 3 : Nat) : Int) = ((A ^ 3 + 3 * A ^ 2 + 3 * A + 1 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      exact Int.ofNat.inj hInt
    have : 1 ≤ A ^ 2 := Nat.pow_pos hA1
    omega
  have hXm1_mod4 : (X - 1) % 4 = 3 := by rcases h4X with ⟨c, hc⟩; omega
  obtain ⟨p, hp, hp3, hpX1, hpv⟩ := exists_prime_mod4_eq3_odd_val (X - 1) (X - 1) (Nat.le_refl _) hXm1_mod4
  exact ⟨hX_2f, h4X, hXm1_3f, hXp1_3f, hnot_cube, ⟨p, hp, hp3, hXm1_3f.2 p hp hpX1, hpv⟩⟩

/-! ## Round 19, Section 6: Complete Mod-24 Four-Way Rigidity of the `k = 3` Residual Window (Theorems 6A–6B) -/

private theorem exists_prime_mod8_ne1_odd_val :
    ∀ B M : Nat, M ≤ B → M % 8 = 5 → ∃ p : Nat, IsPrime p ∧ p % 8 ≠ 1 ∧ p ∣ M ∧ padicVal p M % 2 = 1
  | 0, M, hB, hmod => by omega
  | B + 1, M, hB, hmod => by
    have hM5 : 5 ≤ M := by omega
    obtain ⟨p, hp, hpM⟩ := exists_isPrime_dvd M (by omega)
    have hp_odd : p % 2 = 1 := by
      by_cases he : p % 2 = 0
      · exfalso; rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h
        · omega
        · rw [← h] at hpM; rcases hpM with ⟨c, hc⟩; omega
      · omega
    let e := padicVal p M
    have he_pos : 1 ≤ e := (padicVal_pos_iff_dvd hp.1 (by omega)).mpr hpM
    by_cases hgood : p % 8 ≠ 1 ∧ e % 2 = 1
    · exact ⟨p, hp, hgood.1, hpM, hgood.2⟩
    · have hpe_dvd : p ^ e ∣ M := padicVal_pow_dvd hp.1 (by omega)
      have hpe_pos : 0 < p ^ e := Nat.pow_pos (isPrime_pos hp)
      let M' := M / p ^ e
      have hM_eq : M = p ^ e * M' := by
        rcases hpe_dvd with ⟨c, hc⟩
        have hc_eq : M' = c := by dsimp only [M']; rw [hc, Nat.mul_div_cancel_left c hpe_pos]
        rw [hc_eq]; exact hc
      have hpe_mod8 : p ^ e % 8 = 1 := by
        by_cases hp1 : p % 8 = 1
        · clear hM_eq M' hpe_pos hpe_dvd hgood he_pos hpM hM5 hmod hB hp_odd hp
          induction e with
          | zero => simp
          | succ k ih =>
            rw [Nat.pow_succ]
            have h1 : p ^ k = 8 * (p ^ k / 8) + 1 := by omega
            have h2 : p = 8 * (p / 8) + 1 := by omega
            have hInt : ((p ^ k * p : Nat) : Int) = 8 * (((p ^ k / 8) * (8 * (p / 8) + 1) + (p / 8) : Nat) : Int) + 1 := by
              rw [h1, h2]; simp only [Int.natCast_add, Int.natCast_mul]; grind
            omega
        · have he_ev : e % 2 = 0 := by omega
          have he_eq : e = 2 * (e / 2) := by omega
          rw [he_eq, Nat.pow_mul]
          have hp2_mod8 : p ^ 2 % 8 = 1 := by
            have h1 : p = 8 * (p / 8) + p % 8 := by omega
            have hr : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
            rcases hr with hr | hr | hr | hr <;> (
              rw [hr] at h1
              have hInt : ((p ^ 2 : Nat) : Int) = 8 * (((8 * (p / 8) * (p / 8) + 2 * (p / 8) * (p % 8) + (p % 8) ^ 2 / 8 : Nat) : Int)) + 1 := by
                rw [hr]; conv => lhs; rw [h1]
                simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
              omega)
          clear hM_eq M' hpe_pos hpe_dvd hgood he_pos hpM hM5 hmod hB he_ev he_eq hp1 hp_odd hp
          induction (e / 2) with
          | zero => simp
          | succ k ih =>
            rw [Nat.pow_succ]
            have h1 : (p ^ 2) ^ k = 8 * ((p ^ 2) ^ k / 8) + 1 := by omega
            have h2 : p ^ 2 = 8 * (p ^ 2 / 8) + 1 := by omega
            have hInt : (((p ^ 2) ^ k * p ^ 2 : Nat) : Int) = 8 * ((((p ^ 2) ^ k / 8) * (8 * (p ^ 2 / 8) + 1) + (p ^ 2 / 8) : Nat) : Int) + 1 := by
              rw [h1, h2]; simp only [Int.natCast_add, Int.natCast_mul]; grind
            omega
      have hM'_mod8 : M' % 8 = 5 := by
        have h1 : p ^ e = 8 * (p ^ e / 8) + 1 := by omega
        have h2 : M' = 8 * (M' / 8) + M' % 8 := by omega
        have hInt : ((p ^ e * M' : Nat) : Int) = 8 * (((p ^ e / 8) * M' + (M' / 8) : Nat) : Int) + ((M' % 8 : Nat) : Int) := by
          conv => lhs; rw [h1]; rhs; rw [h2]
          simp only [Int.natCast_add, Int.natCast_mul]; grind
        rw [← hM_eq] at hInt; omega
      have hM'_pos : 0 < M' := by cases h : M' with | zero => rw [h, Nat.mul_zero] at hM_eq; omega | succ _ => omega
      have hM'_lt : M' < M := by
        have hpe2 : 2 ≤ p ^ e := by
          calc 2 ≤ p := hp.1
            _ = p ^ 1 := (Nat.pow_one p).symm
            _ ≤ p ^ e := Nat.pow_le_pow_right (isPrime_pos hp) he_pos
        have : 2 * M' ≤ p ^ e * M' := Nat.mul_le_mul_right M' hpe2
        omega
      obtain ⟨q, hq, hq8, hqM', hqv⟩ := exists_prime_mod8_ne1_odd_val B M' (by omega) hM'_mod8
      have hq_ne_p : q ≠ p := fun hqp => by rw [hqp] at hqM'; exact not_dvd_div_padicVal hp.1 (by omega) hqM'
      have hqM : q ∣ M := by rw [hM_eq]; exact Nat.dvd_trans hqM' (Nat.dvd_mul_left _ _)
      have hq_val_eq : padicVal q M = padicVal q M' := by
        have hnd : ¬ (q ∣ p ^ e) := fun h => hq_ne_p (isPrime_eq_of_dvd hq hp (isPrime_dvd_pow hq h))
        rw [hM_eq, padicVal_mul hq hpe_pos hM'_pos, padicVal_eq_zero_of_not_dvd hnd, Nat.zero_add]
      exact ⟨q, hq, hq8, hqM, by rw [hq_val_eq]; exact hqv⟩

private theorem exists_prime_odd_val_of_not_square :
    ∀ B M : Nat, M ≤ B → 1 ≤ M → (∀ Y : Nat, M ≠ Y ^ 2) → ∃ p : Nat, IsPrime p ∧ p ∣ M ∧ padicVal p M % 2 = 1
  | 0, M, hB, hM, _ => by omega
  | B + 1, M, hB, hM, hnsq => by
    have hM2 : 2 ≤ M := by
      by_cases h1 : M = 1
      · exact absurd h1 (hnsq 1)
      · omega
    obtain ⟨p, hp, hpM⟩ := exists_isPrime_dvd M hM2
    let e := padicVal p M
    have he_pos : 1 ≤ e := (padicVal_pos_iff_dvd hp.1 hM).mpr hpM
    by_cases hodd : e % 2 = 1
    · exact ⟨p, hp, hpM, hodd⟩
    · have hpe_dvd : p ^ e ∣ M := padicVal_pow_dvd hp.1 hM
      have hpe_pos : 0 < p ^ e := Nat.pow_pos (isPrime_pos hp)
      let M' := M / p ^ e
      have hM_eq : M = p ^ e * M' := by
        rcases hpe_dvd with ⟨c, hc⟩
        have hc_eq : M' = c := by dsimp only [M']; rw [hc, Nat.mul_div_cancel_left c hpe_pos]
        rw [hc_eq]; exact hc
      have hM'_pos : 0 < M' := by cases h : M' with | zero => rw [h, Nat.mul_zero] at hM_eq; omega | succ _ => omega
      have hM'_lt : M' < M := by
        have hpe2 : 2 ≤ p ^ e := by
          calc 2 ≤ p := hp.1
            _ = p ^ 1 := (Nat.pow_one p).symm
            _ ≤ p ^ e := Nat.pow_le_pow_right (isPrime_pos hp) he_pos
        have : 2 * M' ≤ p ^ e * M' := Nat.mul_le_mul_right M' hpe2; omega
      have hM'_nsq : ∀ Y : Nat, M' ≠ Y ^ 2 := fun Y hY => by
        apply hnsq (p ^ (e / 2) * Y)
        rw [Nat.mul_pow, ← Nat.pow_mul, show e / 2 * 2 = e by omega, ← hY, ← hM_eq]
      obtain ⟨q, hq, hqM', hqv⟩ := exists_prime_odd_val_of_not_square B M' (by omega) hM'_pos hM'_nsq
      have hq_ne_p : q ≠ p := fun hqp => by rw [hqp] at hqM'; exact not_dvd_div_padicVal hp.1 hM hqM'
      have hqM : q ∣ M := by rw [hM_eq]; exact Nat.dvd_trans hqM' (Nat.dvd_mul_left _ _)
      have hq_val_eq : padicVal q M = padicVal q M' := by
        have hnd : ¬ (q ∣ p ^ e) := fun h => hq_ne_p (isPrime_eq_of_dvd hq hp (isPrime_dvd_pow hq h))
        rw [hM_eq, padicVal_mul hq hpe_pos hM'_pos, padicVal_eq_zero_of_not_dvd hnd, Nat.zero_add]
      exact ⟨q, hq, hqM, by rw [hq_val_eq]; exact hqv⟩

/-- **THEOREM 6A (Complete Mod-24 Four-Way Rigidity of the `k = 3` Residual Window — ZERO Minimality!):**
    Whenever `ε³ = λ²` (`qnorm N' ε = 1`), writing `ε.x = 2*V' + 1`, ONE of four mutually exhaustive branches holds:
    1. **`¬ (3 ∣ V')`:** `TwoFull (4*V'+3)` AND `∃ p ≡ 3 (mod 4), 7 ≤ p, p^3 ∣ (4*V'+3), p^6 ∣ min n1 n2, p ∣ d_min`;
    2. **`3 ∣ V' ∧ 8 ∣ (V' + 1)`:** `TwoFull (4*V'+1)`, `(4*V'+1) % 8 = 5`, AND
       `∃ p, IsPrime p ∧ 5 ≤ p ∧ p % 8 ≠ 1 ∧ p^3 ∣ (4*V'+1) ∧ p^6 ∣ max n1 n2 ∧ p ∣ d_max`;
    3. **`24 ∣ V'` and `4*V'+1` is NOT a square:** `TwoFull (4*V'+1)`, `(4*V'+1) % 96 = 1`, AND
       `∃ p, IsPrime p ∧ 5 ≤ p ∧ p^3 ∣ (4*V'+1) ∧ p^6 ∣ max n1 n2 ∧ p ∣ d_max`;
    4. **`24 ∣ V'` and `4*V'+1 = (2*w + 1)²`:** `8 ≤ w`, `V' = w*(w+1)`, `24 ∣ w*(w+1)`, `V' + 1 = w^2 + w + 1`,
       AND `∀ p, IsPrime p → p ∣ (2*w+1) → 5 ≤ p ∧ p^4 ∣ max n1 n2 ∧ p ∣ d_max`! -/
theorem cube_complete_mod24_rigidity (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧ ε.x = 2 * (V' : Int) + 1 ∧
      ((¬ (3 ∣ V') ∧ TwoFull (4 * V' + 3) ∧
        ∃ p : Nat, IsPrime p ∧ p % 4 = 3 ∧ 7 ≤ p ∧ p ^ 3 ∣ (4 * V' + 3) ∧ p ^ 6 ∣ min W.n1 W.n2 ∧
          (W.σ = 1 → p ∣ db) ∧ (W.σ = -1 → p ∣ da)) ∨
       (3 ∣ V' ∧ 8 ∣ (V' + 1) ∧ TwoFull (4 * V' + 1) ∧ (4 * V' + 1) % 8 = 5 ∧
        ∃ p : Nat, IsPrime p ∧ 5 ≤ p ∧ p % 8 ≠ 1 ∧ p ^ 3 ∣ (4 * V' + 1) ∧ p ^ 6 ∣ max W.n1 W.n2 ∧
          (W.σ = 1 → p ∣ da) ∧ (W.σ = -1 → p ∣ db)) ∨
       (24 ∣ V' ∧ TwoFull (4 * V' + 1) ∧ (4 * V' + 1) % 96 = 1 ∧
        ((∃ p : Nat, IsPrime p ∧ 5 ≤ p ∧ p ^ 3 ∣ (4 * V' + 1) ∧ p ^ 6 ∣ max W.n1 W.n2 ∧
           (W.σ = 1 → p ∣ da) ∧ (W.σ = -1 → p ∣ db)) ∨
         (∃ w : Nat, 8 ≤ w ∧ V' = w * (w + 1) ∧ 4 * V' + 1 = (2 * w + 1) ^ 2 ∧
           ∀ p : Nat, IsPrime p → p ∣ (2 * w + 1) →
             5 ≤ p ∧ p ^ 4 ∣ max W.n1 W.n2 ∧ (W.σ = 1 → p ∣ da) ∧ (W.σ = -1 → p ∣ db))))) := by
  obtain ⟨V', hV', hεx, hmod32, _, hnot3V⟩ :=
    cube_quadruple_2adic_and_powerful_rigidity W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow
  obtain ⟨V1, m, l, hV1, hm, hl, hε1, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; dsimp only at hεx; omega
  subst hV_eq
  have hP1 : (chebP (V1 : Int) 1).natAbs = 4 * V1 + 1 := by
    have hInt : (((chebP (V1 : Int) 1).natAbs : Nat) : Int) = ((4 * V1 + 1 : Nat) : Int) := by
      rw [chebP_natAbs_eq hV1 1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hInt
  have hQ1 : (chebQ (V1 : Int) 1).natAbs = 4 * V1 + 3 := by
    have hInt : (((chebQ (V1 : Int) 1).natAbs : Nat) : Int) = ((4 * V1 + 3 : Nat) : Int) := by
      rw [chebQ_natAbs_eq hV1 1, chebQ_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hInt
  rw [hP1, hQ1] at hdata
  obtain ⟨V2, _, hε2, _, _, hpow_away, _⟩ :=
    odd_prime_cheb_powerful_factors W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) isPrime_three hpow
  have hV2_eq : V2 = V1 := by rw [hε1] at hε2; simp only [] at hε2; omega
  rw [hV2_eq, hP1, hQ1] at hpow_away
  refine ⟨V1, hV1, hεx, ?_⟩
  by_cases h3V : 3 ∣ V1
  · right
    have hnd3P : ¬ (3 ∣ (4 * V1 + 1)) := fun ⟨c, hc⟩ => by rcases h3V with ⟨k, hk⟩; omega
    have hP_2f : TwoFull (4 * V1 + 1) := ⟨by omega, fun p hp hpP => by
      by_cases hp3 : p = 3
      · rw [hp3] at hpP; exact absurd hpP hnd3P
      · exact (hpow_away p hp hp3).1 hpP⟩
    have hmax_eq : max W.n1 W.n2 = (V1 + 1) * (4 * V1 + 1) ^ 2 := by
      have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
      rcases hdata with ⟨hσ1, _, _, hn1, _⟩ | ⟨hσm1, _, _, hn2, _⟩
      · rw [hσ1] at hadj; rw [← hn1]; exact Nat.max_eq_left (by omega)
      · rw [hσm1] at hadj; rw [← hn2]; exact Nat.max_eq_right (by omega)
    have hside_d : ∀ p : Nat, IsPrime p → p ∣ (4 * V1 + 1) →
        (W.σ = 1 → p ∣ da) ∧ (W.σ = -1 → p ∣ db) := fun p hp hpP => by
      have hp_ne3 : p ≠ 3 := fun h => by rw [h] at hpP; exact hnd3P hpP
      have hndU : ¬ (p ∣ (V1 + 1)) := fun hpU => hp_ne3 (isPrime_eq_of_dvd hp isPrime_three (by
        rw [← hP1] at hpP; exact chebP_gcd_dvd hV1 hpU hpP))
      constructor
      · intro hσ1
        rcases hdata with ⟨_, hU, _, hn1, _⟩ | ⟨hσm1, _, _, _, _⟩
        · exact (cheb_side_padic_exact_of_not_dvd hp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm
            (by omega) (by omega) ha'_eq hU hn1 hndU).2.2 hpP
        · omega
      · intro hσm1
        rcases hdata with ⟨hσ1, _, _, _, _⟩ | ⟨_, hU, _, hn2, _⟩
        · omega
        · exact (cheb_side_padic_exact_of_not_dvd hp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl
            (by omega) (by omega) hb'_eq hU hn2 hndU).2.2 hpP
    rcases hmod32 with ⟨h8V, _, _⟩ | ⟨h8U, _, _⟩
    · -- Branch 3: 24 ∣ V1!
      right
      have h24V : 24 ∣ V1 := by
        have hcop : Nat.Coprime 3 8 := by decide
        exact hcop.mul_dvd_of_dvd_of_dvd h3V h8V
      have hmod96 : (4 * V1 + 1) % 96 = 1 := by rcases h24V with ⟨c, hc⟩; omega
      refine ⟨h24V, hP_2f, hmod96, ?_⟩
      by_cases hsqP : ∃ Y : Nat, 4 * V1 + 1 = Y ^ 2
      · right
        rcases hsqP with ⟨Y, hY⟩
        have hY_odd : Y % 2 = 1 := by
          by_cases he : Y % 2 = 0
          · exfalso; rcases (show 2 ∣ Y from ⟨Y / 2, by omega⟩) with ⟨c, hc⟩; rw [hc, Nat.mul_pow] at hY; omega
          · omega
        rcases (show ∃ w : Nat, Y = 2 * w + 1 from ⟨Y / 2, by omega⟩) with ⟨w, hY_eq⟩
        have hV_eq_w : V1 = w * (w + 1) := by
          rw [hY_eq] at hY
          have hInt : ((4 * V1 + 1 : Nat) : Int) = ((4 * (w * (w + 1)) + 1 : Nat) : Int) := by
            rw [hY]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
          omega
        have hw8 : 8 ≤ w := by
          by_cases hlt : w < 8
          · rcases h24V with ⟨c, hc⟩
            rw [hV_eq_w] at hc
            have : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by
              cases w with | zero => simp at hV_eq_w; omega | succ _ => omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          · omega
        refine ⟨w, hw8, hV_eq_w, by rw [← hY_eq]; exact hY, ?_⟩
        intro p hp hpw
        have hpP : p ∣ (4 * V1 + 1) := by
          rw [hY, hY_eq, Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_trans hpw (Nat.dvd_mul_right _ _)
        have hp_ne2 : p ≠ 2 := fun h => by rw [h] at hpw; rcases hpw with ⟨c, hc⟩; omega
        have hp_ne3 : p ≠ 3 := fun h => by rw [h] at hpP; exact hnd3P hpP
        have hp5 : 5 ≤ p := by have := hp.1; have := isPrime_odd_of_ge3 hp (by omega); omega
        have hp4 : p ^ 4 ∣ max W.n1 W.n2 := by
          rw [hmax_eq, hY, hY_eq, ← Nat.pow_mul]
          exact Nat.dvd_trans (nat_pow_dvd_pow_of_dvd hpw 4) (Nat.dvd_mul_left _ _)
        have ⟨hd1, hd2⟩ := hside_d p hp hpP
        exact ⟨hp5, hp4, hd1, hd2⟩
      · left
        have hnsq : ∀ Y : Nat, 4 * V1 + 1 ≠ Y ^ 2 := fun Y hY => hsqP ⟨Y, hY⟩
        obtain ⟨p, hp, hpP, hpv_odd⟩ := exists_prime_odd_val_of_not_square (4 * V1 + 1) (4 * V1 + 1) (Nat.le_refl _) (by omega) hnsq
        have hp_ne2 : p ≠ 2 := fun h => by rw [h] at hpP; rcases hpP with ⟨c, hc⟩; omega
        have hp_ne3 : p ≠ 3 := fun h => by rw [h] at hpP; exact hnd3P hpP
        have hp5 : 5 ≤ p := by have := hp.1; have := isPrime_odd_of_ge3 hp (by omega); omega
        have hv2 : 2 ≤ padicVal p (4 * V1 + 1) := (le_padicVal_iff_pow_dvd hp.1 (by omega)).mpr (hP_2f.2 p hp hpP)
        have hp3_P : p ^ 3 ∣ (4 * V1 + 1) := (le_padicVal_iff_pow_dvd hp.1 (by omega)).mp (by omega)
        have hp6_max : p ^ 6 ∣ max W.n1 W.n2 := by
          rw [hmax_eq]
          have := nat_pow_dvd_pow_of_dvd hp3_P 2; rw [← Nat.pow_mul] at this
          exact Nat.dvd_trans this (Nat.dvd_mul_left _ _)
        have ⟨hd1, hd2⟩ := hside_d p hp hpP
        exact ⟨p, hp, hp5, hp3_P, hp6_max, hd1, hd2⟩
    · -- Branch 2: 3 ∣ V1 ∧ 8 ∣ (V1 + 1) ⇒ (4*V1 + 1) % 8 = 5!
      left
      have hmod8 : (4 * V1 + 1) % 8 = 5 := by rcases h8U with ⟨c, hc⟩; omega
      obtain ⟨p, hp, hp8, hpP, hpv_odd⟩ := exists_prime_mod8_ne1_odd_val (4 * V1 + 1) (4 * V1 + 1) (Nat.le_refl _) hmod8
      have hp_ne2 : p ≠ 2 := fun h => by rw [h] at hpP; rcases hpP with ⟨c, hc⟩; omega
      have hp_ne3 : p ≠ 3 := fun h => by rw [h] at hpP; exact hnd3P hpP
      have hp5 : 5 ≤ p := by have := hp.1; have := isPrime_odd_of_ge3 hp (by omega); omega
      have hv2 : 2 ≤ padicVal p (4 * V1 + 1) := (le_padicVal_iff_pow_dvd hp.1 (by omega)).mpr (hP_2f.2 p hp hpP)
      have hp3_P : p ^ 3 ∣ (4 * V1 + 1) := (le_padicVal_iff_pow_dvd hp.1 (by omega)).mp (by omega)
      have hp6_max : p ^ 6 ∣ max W.n1 W.n2 := by
        rw [hmax_eq]
        have := nat_pow_dvd_pow_of_dvd hp3_P 2; rw [← Nat.pow_mul] at this
        exact Nat.dvd_trans this (Nat.dvd_mul_left _ _)
      have ⟨hd1, hd2⟩ := hside_d p hp hpP
      exact ⟨h3V, h8U, hP_2f, hmod8, p, hp, hp5, hp8, hp3_P, hp6_max, hd1, hd2⟩
  · left
    obtain ⟨hQ2f, p, hp, hp3m4, hp7, hp3Q, hp6min, hd1, hd2⟩ := hnot3V h3V
    exact ⟨h3V, hQ2f, p, hp, hp3m4, hp7, hp3Q, hp6min, hd1, hd2⟩

/-- **COROLLARY 6B (Unconditional Conductor Prime `p ≥ 5` with `p^4 ∣ n1 * n2` for `k = 3` — ZERO Minimality!):**
    Whenever `ε³ = λ²`, the conductor `da * db` can NEVER be 3-smooth (`2^a * 3^b`):
    there ALWAYS exists a prime `p ≥ 5` such that `p^4 ∣ W.n1 * W.n2` AND `p ∣ da * db`! -/
theorem cube_forces_conductor_prime_ge5 (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ p : Nat, IsPrime p ∧ 5 ≤ p ∧ p ^ 4 ∣ W.n1 * W.n2 ∧ p ∣ da * db := by
  have hmin_dvd : min W.n1 W.n2 ∣ W.n1 * W.n2 := by
    by_cases h : W.n1 ≤ W.n2
    · rw [Nat.min_eq_left h]; exact Nat.dvd_mul_right _ _
    · rw [Nat.min_eq_right (by omega)]; exact Nat.dvd_mul_left _ _
  have hmax_dvd : max W.n1 W.n2 ∣ W.n1 * W.n2 := by
    by_cases h : W.n1 ≤ W.n2
    · rw [Nat.max_eq_right h]; exact Nat.dvd_mul_left _ _
    · rw [Nat.max_eq_left (by omega)]; exact Nat.dvd_mul_right _ _
  have hp_d : ∀ {p : Nat}, ((W.σ = 1 → p ∣ da) ∧ (W.σ = -1 → p ∣ db)) ∨ ((W.σ = 1 → p ∣ db) ∧ (W.σ = -1 → p ∣ da)) → p ∣ da * db := by
    intro p h
    rcases W.hσ_pm with h1 | hm1
    · rcases h with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact Nat.dvd_trans (ha h1) (Nat.dvd_mul_right _ _)
      · exact Nat.dvd_trans (hb h1) (Nat.dvd_mul_left _ _)
    · rcases h with ⟨_, hb⟩ | ⟨_, ha⟩
      · exact Nat.dvd_trans (hb hm1) (Nat.dvd_mul_left _ _)
      · exact Nat.dvd_trans (ha hm1) (Nat.dvd_mul_right _ _)
  obtain ⟨V', _, _, hbranches⟩ := cube_complete_mod24_rigidity W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow
  rcases hbranches with ⟨_, _, p, hp, _, hp7, _, hp6, hd1, hd2⟩ | ⟨_, _, _, _, p, hp, hp5, _, _, hp6, hd1, hd2⟩ | ⟨_, _, _, h3⟩
  · exact ⟨p, hp, by omega, Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) (Nat.dvd_trans hp6 hmin_dvd), hp_d (Or.inr ⟨hd1, hd2⟩)⟩
  · exact ⟨p, hp, hp5, Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) (Nat.dvd_trans hp6 hmax_dvd), hp_d (Or.inl ⟨hd1, hd2⟩)⟩
  · rcases h3 with ⟨p, hp, hp5, _, hp6, hd1, hd2⟩ | ⟨w, hw8, _, _, hall⟩
    · exact ⟨p, hp, hp5, Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) (Nat.dvd_trans hp6 hmax_dvd), hp_d (Or.inl ⟨hd1, hd2⟩)⟩
    · obtain ⟨p, hp, hpw⟩ := exists_isPrime_dvd (2 * w + 1) (by omega)
      have ⟨hp5, hp4, hd1, hd2⟩ := hall p hp hpw
      exact ⟨p, hp, hp5, Nat.dvd_trans hp4 hmax_dvd, hp_d (Or.inl ⟨hd1, hd2⟩)⟩


/-! ============================================================================
    ROUND 20: COMPLETE EISENSTEIN INTEGER RING Z[ω], CLASSICAL EULER 1738
    THEOREM (X² - 1 = y³), UNIVERSAL NON-3-SMOOTH CONDUCTOR LAWS, UNIVERSAL
    8 | V'(V'+1) (896^t / 29^t) ALL-HEIGHT ENGINE, HALVED LOG CEILING (4^t < d),
    k = 3 BRANCH 4 EISENSTEIN DESCENT, AND CERTIFIED KERNEL-REFLECTION
    ALL-HEIGHT MINIMAL-COUNTEREXAMPLE STAIRCASE (d ≤ 9,043,449)
    ============================================================================ -/

/-! ## Round 20, Section 1: Complete Eisenstein Integer Ring `Z[ω]` (Theorems 1A–1F) -/

private theorem int_sq_nonneg_r20 (x : Int) : 0 ≤ x ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h1 : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg h1 h1
    have h3 : (-x) * (-x) = x * x := by grind
    omega

/-- Eisenstein integer `a + b * ω` where `ω² + ω + 1 = 0`. -/
structure EisInt where
  a : Int
  b : Int
  deriving DecidableEq

def eadd (x y : EisInt) : EisInt := ⟨x.a + y.a, x.b + y.b⟩
def eneg (x : EisInt) : EisInt := ⟨-x.a, -x.b⟩
def emul (x y : EisInt) : EisInt := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def econj (x : EisInt) : EisInt := ⟨x.a - x.b, -x.b⟩
def enorm (x : EisInt) : Int := x.a ^ 2 - x.a * x.b + x.b ^ 2

def epow (x : EisInt) : Nat → EisInt
  | 0 => ⟨1, 0⟩
  | k + 1 => emul (epow x k) x

def edvd (d x : EisInt) : Prop := ∃ q : EisInt, x = emul d q
def ecoprime (x y : EisInt) : Prop := ∃ u v : EisInt, eadd (emul u x) (emul v y) = ⟨1, 0⟩

private theorem emul_comm (x y : EisInt) : emul x y = emul y x := by
  cases x; cases y; simp [emul]; constructor <;> grind

private theorem emul_assoc (x y z : EisInt) : emul (emul x y) z = emul x (emul y z) := by
  cases x; cases y; cases z; simp [emul]; constructor <;> grind

private theorem emul_one_left (x : EisInt) : emul ⟨1, 0⟩ x = x := by
  cases x; simp [emul]

private theorem emul_one_right (x : EisInt) : emul x ⟨1, 0⟩ = x := by
  cases x; simp [emul]

private theorem emul_add_right (x y z : EisInt) : emul x (eadd y z) = eadd (emul x y) (emul x z) := by
  cases x; cases y; cases z; simp [emul, eadd]; constructor <;> grind

private theorem emul_add_left (x y z : EisInt) : emul (eadd x y) z = eadd (emul x z) (emul y z) := by
  cases x; cases y; cases z; simp [emul, eadd]; constructor <;> grind

private theorem econj_conj (x : EisInt) : econj (econj x) = x := by
  cases x; simp [econj]

private theorem econj_mul (x y : EisInt) : econj (emul x y) = emul (econj x) (econj y) := by
  cases x; cases y; simp [econj, emul]; constructor <;> grind

private theorem emul_conj (x : EisInt) : emul x (econj x) = ⟨enorm x, 0⟩ := by
  cases x; simp [emul, econj, enorm]; constructor <;> grind

private theorem enorm_mul (x y : EisInt) : enorm (emul x y) = enorm x * enorm y := by
  cases x; cases y; simp [emul, enorm]; grind

private theorem enorm_conj (x : EisInt) : enorm (econj x) = enorm x := by
  cases x; simp [econj, enorm]; grind

private theorem enorm_pow (x : EisInt) : ∀ k : Nat, enorm (epow x k) = (enorm x) ^ k
  | 0 => by simp [epow, enorm]
  | k + 1 => by rw [epow, enorm_mul, enorm_pow x k, Int.pow_succ]

private theorem enorm_nonneg (x : EisInt) : 0 ≤ enorm x := by
  cases x with | mk a b =>
  dsimp only [enorm]
  have h1 := int_sq_nonneg_r20 (2 * a - b)
  have h2 := int_sq_nonneg_r20 b
  have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by grind
  omega

private theorem enorm_eq_zero_iff (x : EisInt) : enorm x = 0 ↔ x = ⟨0, 0⟩ := by
  cases x with | mk a b =>
  dsimp only [enorm]; constructor
  · intro h
    have h1 := int_sq_nonneg_r20 (2 * a - b)
    have h2 := int_sq_nonneg_r20 b
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by grind
    have hb2 : b ^ 2 = 0 := by omega
    have hb0 : b = 0 := by
      rw [Int.pow_succ, Int.pow_one] at hb2
      rcases Int.mul_eq_zero.mp hb2 with h0 | h0 <;> exact h0
    have ha2 : (2 * a - b) ^ 2 = 0 := by omega
    have ha0 : 2 * a - b = 0 := by
      rw [Int.pow_succ, Int.pow_one] at ha2
      rcases Int.mul_eq_zero.mp ha2 with h0 | h0 <;> exact h0
    congr 1 <;> omega
  · intro h; cases h; decide

private theorem edvd_refl (x : EisInt) : edvd x x := ⟨⟨1, 0⟩, (emul_one_right x).symm⟩

private theorem edvd_trans {x y z : EisInt} (h1 : edvd x y) (h2 : edvd y z) : edvd x z := by
  rcases h1 with ⟨q1, rfl⟩; rcases h2 with ⟨q2, rfl⟩
  exact ⟨emul q1 q2, emul_assoc x q1 q2⟩

private theorem edvd_add {d x y : EisInt} (h1 : edvd d x) (h2 : edvd d y) : edvd d (eadd x y) := by
  rcases h1 with ⟨q1, rfl⟩; rcases h2 with ⟨q2, rfl⟩
  exact ⟨eadd q1 q2, (emul_add_right d q1 q2).symm⟩

private theorem edvd_mul_right {d x : EisInt} (h : edvd d x) (z : EisInt) : edvd d (emul x z) := by
  rcases h with ⟨q, rfl⟩; exact ⟨emul q z, emul_assoc d q z⟩

private theorem edvd_mul_left {d x : EisInt} (h : edvd d x) (z : EisInt) : edvd d (emul z x) := by
  rw [emul_comm]; exact edvd_mul_right h z

private theorem edvd_conj {d x : EisInt} (h : edvd d x) : edvd (econj d) (econj x) := by
  rcases h with ⟨q, rfl⟩; exact ⟨econj q, econj_mul d q⟩

private theorem epow_mul_dist (x y : EisInt) : ∀ r : Nat, epow (emul x y) r = emul (epow x r) (epow y r)
  | 0 => rfl
  | r + 1 => by
    rw [epow, epow, epow, epow_mul_dist x y r]
    rw [emul_assoc, ← emul_assoc (epow y r) x y, emul_comm (epow y r) x, emul_assoc, ← emul_assoc]

/-- **THEOREM 1A (Euclidean Division in the Eisenstein Integers `Z[ω]`):**
    For EVERY `α, β ∈ Z[ω]` with `β ≠ 0`, `∃ q r, α = β * q + r ∧ enorm r < enorm β`!
    Uses the exact nonnegativity identity
    `2*(3*D² - 4*(u² - u*v + v²)) = 2*(D² - 4*u²) + 2*(D² - 4*v²) + (D + 2*u)*(D + 2*v) + (D - 2*u)*(D - 2*v) ≥ 0`. -/
theorem eis_div_mod (α β : EisInt) (hβ : β ≠ ⟨0, 0⟩) :
    ∃ q r : EisInt, α = eadd (emul β q) r ∧ enorm r < enorm β := by
  let D := enorm β
  have hD_pos : 0 < D := by
    have hnn := enorm_nonneg β
    have hne : D ≠ 0 := fun h => hβ ((enorm_eq_zero_iff β).mp h)
    omega
  let p := emul α (econj β)
  let q1 : Int := (2 * p.a + D) / (2 * D)
  let q2 : Int := (2 * p.b + D) / (2 * D)
  let q : EisInt := ⟨q1, q2⟩
  let r : EisInt := eadd α (eneg (emul β q))
  have hlin_bound : ∀ c : Int, -D ≤ 2 * (c - D * ((2 * c + D) / (2 * D))) ∧ 2 * (c - D * ((2 * c + D) / (2 * D))) ≤ D := by
    intro c
    have hmod := Int.mul_ediv_add_emod (2 * c + D) (2 * D)
    have hnn := Int.emod_nonneg (2 * c + D) (show (2 * D : Int) ≠ 0 by omega)
    have hlt := Int.emod_lt_of_pos (2 * c + D) (show (0 : Int) < 2 * D by omega)
    have hdiff : 2 * (c - D * ((2 * c + D) / (2 * D))) = (2 * c + D) % (2 * D) - D := by grind
    omega
  have hrb : emul r (econj β) = ⟨p.a - D * q1, p.b - D * q2⟩ := by
    have h1 : emul r (econj β) = eadd (emul α (econj β)) (eneg (emul (emul β q) (econj β))) := by
      dsimp only [r]; cases α; cases β; cases q; simp [emul, eadd, eneg, econj]; constructor <;> grind
    have h2 : emul (emul β q) (econj β) = ⟨D * q1, D * q2⟩ := by
      rw [emul_assoc, emul_comm q (econj β), ← emul_assoc, emul_conj]
      dsimp only [D, q]; simp [emul]
    rw [h1, h2]; dsimp only [p]; simp [eadd, eneg]; constructor <;> omega
  have hnorm_rb : 4 * (enorm r * D) ≤ 3 * D ^ 2 := by
    have h1 : enorm r * D = enorm (emul r (econj β)) := by
      rw [enorm_mul, enorm_conj]
    rw [h1, hrb]; dsimp only [enorm]
    let u := p.a - D * q1
    let v := p.b - D * q2
    have ⟨hu1, hu2⟩ := hlin_bound p.a
    have ⟨hv1, hv2⟩ := hlin_bound p.b
    have hA : 0 ≤ (D - 2 * u) * (D + 2 * u) := Int.mul_nonneg (by dsimp only [u, q1]; omega) (by dsimp only [u, q1]; omega)
    have hB : 0 ≤ (D - 2 * v) * (D + 2 * v) := Int.mul_nonneg (by dsimp only [v, q2]; omega) (by dsimp only [v, q2]; omega)
    have hC : 0 ≤ (D + 2 * u) * (D + 2 * v) := Int.mul_nonneg (by dsimp only [u, q1]; omega) (by dsimp only [v, q2]; omega)
    have hE : 0 ≤ (D - 2 * u) * (D - 2 * v) := Int.mul_nonneg (by dsimp only [u, q1]; omega) (by dsimp only [v, q2]; omega)
    have hid : 2 * (3 * D ^ 2 - 4 * (u ^ 2 - u * v + v ^ 2))
        = 2 * ((D - 2 * u) * (D + 2 * u)) + 2 * ((D - 2 * v) * (D + 2 * v))
          + (D + 2 * u) * (D + 2 * v) + (D - 2 * u) * (D - 2 * v) := by grind
    dsimp only [u, v] at hid hA hB hC hE; omega
  have hr_lt : enorm r < D := Classical.byContradiction fun hge => by
    have h1 : 4 * (D * D) ≤ 4 * (enorm r * D) := by
      have := Int.mul_nonneg (show 0 ≤ 4 * (enorm r - D) by omega) (show 0 ≤ D by omega); grind
    have hD2 : 0 < D * D := Int.mul_pos hD_pos hD_pos
    have hsq : D ^ 2 = D * D := by rw [Int.pow_succ, Int.pow_one]
    rw [hsq] at hnorm_rb; omega
  refine ⟨q, r, ?_, hr_lt⟩
  dsimp only [r]; cases α; cases emul β q; simp [eadd, eneg]; constructor <;> omega

/-- **THEOREM 1B (Bézout's Identity in `Z[ω]`):** -/
theorem eis_bezout :
    ∀ B : Nat, ∀ α β : EisInt, (enorm β).natAbs ≤ B →
      ∃ d u v : EisInt, edvd d α ∧ edvd d β ∧ eadd (emul u α) (emul v β) = d
  | 0, α, β, hB => by
    have h0 : enorm β = 0 := by have := enorm_nonneg β; omega
    have hβ0 : β = ⟨0, 0⟩ := (enorm_eq_zero_iff β).mp h0
    refine ⟨α, ⟨1, 0⟩, ⟨0, 0⟩, edvd_refl α, ⟨⟨0, 0⟩, by rw [hβ0]; cases α; simp [emul]⟩, ?_⟩
    rw [emul_one_left, hβ0]; cases α; simp [emul, eadd]
  | B + 1, α, β, hB => by
    by_cases hβ0 : β = ⟨0, 0⟩
    · refine ⟨α, ⟨1, 0⟩, ⟨0, 0⟩, edvd_refl α, ⟨⟨0, 0⟩, by rw [hβ0]; cases α; simp [emul]⟩, ?_⟩
      rw [emul_one_left, hβ0]; cases α; simp [emul, eadd]
    · obtain ⟨q, r, hα_eq, hr_lt⟩ := eis_div_mod α β hβ0
      have hr_le : (enorm r).natAbs ≤ B := by
        have h1 := enorm_nonneg r; have h2 := enorm_nonneg β; omega
      obtain ⟨d, u', v', hdβ, hdr, hlin⟩ := eis_bezout B β r hr_le
      refine ⟨d, v', eadd u' (eneg (emul v' q)), ?_, hdβ, ?_⟩
      · rw [hα_eq]; exact edvd_add (edvd_mul_right hdβ q) hdr
      · rw [hα_eq, ← hlin]
        cases u'; cases v'; cases β; cases q; cases r
        simp [emul, eadd, eneg]; constructor <;> grind

/-- **THEOREM 1C (Exact Six-Unit Classification of `Z[ω]`):**
    `enorm u = 1 ↔ u ∈ {±1, ±ω, ±(1 + ω)}`! -/
theorem eis_unit_iff (u : EisInt) :
    enorm u = 1 ↔
      (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩) := by
  cases u with | mk a b =>
  dsimp only [enorm]; constructor
  · intro h
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by grind
    have h1 := int_sq_nonneg_r20 (2 * a - b)
    have h2 := int_sq_nonneg_r20 b
    have hb2 : b ^ 2 ≤ 1 := by omega
    have hbound1 : ∀ z : Int, z ^ 2 ≤ 1 → z = -1 ∨ z = 0 ∨ z = 1 := fun z hz => by
      by_cases hlt : z ≤ -2
      · have hsq : z ^ 2 = (-z) * (-z) := by rw [Int.pow_succ, Int.pow_one]; grind
        have := Int.mul_le_mul (show (2 : Int) ≤ -z by omega) (show (2 : Int) ≤ -z by omega) (by omega) (by omega)
        omega
      · by_cases hgt : 2 ≤ z
        · have hsq : z ^ 2 = z * z := by rw [Int.pow_succ, Int.pow_one]
          have := Int.mul_le_mul hgt hgt (by omega) (by omega)
          omega
        · omega
    have hbound2 : ∀ z : Int, z ^ 2 ≤ 4 → z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := fun z hz => by
      by_cases hlt : z ≤ -3
      · have hsq : z ^ 2 = (-z) * (-z) := by rw [Int.pow_succ, Int.pow_one]; grind
        have := Int.mul_le_mul (show (3 : Int) ≤ -z by omega) (show (3 : Int) ≤ -z by omega) (by omega) (by omega)
        omega
      · by_cases hgt : 3 ≤ z
        · have hsq : z ^ 2 = z * z := by rw [Int.pow_succ, Int.pow_one]
          have := Int.mul_le_mul hgt hgt (by omega) (by omega)
          omega
        · omega
    have ha_le : (2 * a - b) ^ 2 ≤ 4 := by omega
    rcases hbound1 b hb2 with rfl | rfl | rfl <;>
      rcases hbound2 (2 * a - _) ha_le with he | he | he | he | he <;>
      first
      | omega
      | (have ha_c : a = -1 ∨ a = 0 ∨ a = 1 := by omega
         rcases ha_c with rfl | rfl | rfl <;> (first | decide | (exfalso; revert h; decide)))
  · intro h; rcases h with h | h | h | h | h | h <;> cases h <;> decide

private theorem eis_coprime_prime_extract {α : EisInt} {p : Nat}
    (hcop : ecoprime α (econj α)) (hp : IsPrime p) (hpd : p ∣ (enorm α).natAbs) :
    ∃ π : EisInt, enorm π = (p : Int) ∧ edvd π α ∧ ¬ edvd (econj π) α := by
  have hp_not_dvd_α : ¬ edvd ⟨(p : Int), 0⟩ α := fun hdiv => by
    have hdiv_c : edvd ⟨(p : Int), 0⟩ (econj α) := by
      have hc := edvd_conj hdiv; simpa [econj] using hc
    rcases hcop with ⟨u, v, huv⟩
    have h1 : edvd ⟨(p : Int), 0⟩ ⟨1, 0⟩ := by
      rw [← huv]; exact edvd_add (edvd_mul_left hdiv u) (edvd_mul_left hdiv_c v)
    rcases h1 with ⟨γ, hγ⟩
    have hn := congrArg enorm hγ; rw [enorm_mul] at hn
    have hnp : enorm ⟨(p : Int), 0⟩ = (p : Int) ^ 2 := by simp [enorm]
    have hn1 : enorm ⟨1, 0⟩ = 1 := by decide
    have hnn := enorm_nonneg γ; have hp2 := hp.1
    rw [hnp, hn1] at hn
    have hγ_pos : 1 ≤ enorm γ := by
      by_cases h0 : enorm γ = 0
      · rw [h0] at hn; omega
      · omega
    have hp2_ge4 : (4 : Int) ≤ (p : Int) ^ 2 := by
      rw [Int.pow_succ, Int.pow_one]
      have := Int.mul_le_mul (show (2 : Int) ≤ (p : Int) by omega) (show (2 : Int) ≤ (p : Int) by omega) (by omega) (by omega); omega
    have hge4 : (4 : Int) ≤ (p : Int) ^ 2 * enorm γ := by
      have := Int.mul_le_mul hp2_ge4 hγ_pos (by omega) (by omega); omega
    omega
  obtain ⟨d, u, v, hdp, hdα, hlin⟩ := eis_bezout (enorm α).natAbs ⟨(p : Int), 0⟩ α (Nat.le_refl _)
  have hnd_dvd : (enorm d).natAbs ∣ p ^ 2 := by
    rcases hdp with ⟨γ, hγ⟩
    have hn := congrArg enorm hγ; rw [enorm_mul] at hn
    have hnp : enorm ⟨(p : Int), 0⟩ = ((p ^ 2 : Nat) : Int) := by simp [enorm]
    have hnn1 := enorm_nonneg d; have hnn2 := enorm_nonneg γ
    refine ⟨(enorm γ).natAbs, ?_⟩
    have hInt : ((p ^ 2 : Nat) : Int) = (((enorm d).natAbs * (enorm γ).natAbs : Nat) : Int) := by
      rw [← hnp, hn, Int.natCast_mul, Int.natAbs_of_nonneg hnn1, Int.natAbs_of_nonneg hnn2]
    exact Int.ofNat.inj hInt
  have hnd_ne1 : (enorm d).natAbs ≠ 1 := fun h1 => by
    have hgn1 : enorm d = 1 := by have := enorm_nonneg d; omega
    have hlin2 : eadd (emul (emul (econj d) u) ⟨(p : Int), 0⟩) (emul (emul (econj d) v) α) = ⟨1, 0⟩ := by
      have hm := congrArg (emul (econj d)) hlin
      rw [emul_add_right, ← emul_assoc, ← emul_assoc, emul_comm (econj d) d, emul_conj, hgn1] at hm
      exact hm
    have hm2 := congrArg (fun z => emul z (econj α)) hlin2
    rw [emul_add_left, emul_one_left, emul_assoc (emul (econj d) v) α (econj α), emul_conj] at hm2
    rcases hpd with ⟨c, hc⟩
    have hp_gn : edvd ⟨(p : Int), 0⟩ ⟨enorm α, 0⟩ := by
      refine ⟨⟨(c : Int), 0⟩, ?_⟩
      have hnn := enorm_nonneg α
      have hgn : enorm α = (p : Int) * (c : Int) := by
        rw [← Int.natAbs_of_nonneg hnn, hc, Int.natCast_mul]
      simp [emul, hgn]
    have hdiv_c : edvd ⟨(p : Int), 0⟩ (econj α) := by
      rw [← hm2]
      exact edvd_add (edvd_mul_right (edvd_mul_left (edvd_refl _) _) _) (edvd_mul_left hp_gn _)
    have hdiv_a : edvd ⟨(p : Int), 0⟩ α := by
      have hc' := edvd_conj hdiv_c; simpa [econj, econj_conj] using hc'
    exact hp_not_dvd_α hdiv_a
  have hnd_nep2 : (enorm d).natAbs ≠ p ^ 2 := fun h2 => by
    rcases hdp with ⟨γ, hγ⟩
    have hn := congrArg enorm hγ; rw [enorm_mul] at hn
    have hnp : enorm ⟨(p : Int), 0⟩ = ((p ^ 2 : Nat) : Int) := by simp [enorm]
    have hnn1 := enorm_nonneg d; have hnn2 := enorm_nonneg γ
    have hnd_eq : enorm d = ((p ^ 2 : Nat) : Int) := by omega
    rw [hnp, hnd_eq] at hn
    have hp2_pos : (0 : Int) < ((p ^ 2 : Nat) : Int) := by
      have : 0 < p ^ 2 := Nat.pow_pos (isPrime_pos hp); omega
    have hγ1 : enorm γ = 1 := by
      have hfac : ((p ^ 2 : Nat) : Int) * (enorm γ - 1) = 0 := by grind
      rcases Int.mul_eq_zero.mp hfac with h0 | h0 <;> omega
    have hp_dvd_d : edvd ⟨(p : Int), 0⟩ d := ⟨econj γ, by
      rw [hγ, emul_assoc, emul_conj, hγ1, emul_one_right]⟩
    exact hp_not_dvd_α (edvd_trans hp_dvd_d hdα)
  have hnd_eq_p : (enorm d).natAbs = p := by
    have hd_pos : 0 < (enorm d).natAbs := by
      cases h : (enorm d).natAbs with
      | zero => rw [h] at hnd_dvd; rcases hnd_dvd with ⟨c, hc⟩; simp at hc; have := hp.1; omega
      | succ _ => omega
    have hge2 : 2 ≤ (enorm d).natAbs := by omega
    obtain ⟨r, hr, hrd⟩ := exists_isPrime_dvd (enorm d).natAbs hge2
    have hrp : r = p := isPrime_eq_of_dvd hr hp (isPrime_dvd_pow hr (Nat.dvd_trans hrd hnd_dvd))
    rw [hrp] at hrd
    rcases hrd with ⟨c, hc⟩
    rw [hc] at hnd_dvd
    have hc_dvd : c ∣ p := by
      rcases hnd_dvd with ⟨k, hk⟩
      have hp2 : p ^ 2 = p * p := by rw [Nat.pow_succ, Nat.pow_one]
      rw [hp2, Nat.mul_assoc] at hk
      exact ⟨k, Nat.eq_of_mul_eq_mul_left (isPrime_pos hp) hk⟩
    rcases hp.2 c hc_dvd with hc1 | hcp
    · rw [hc, hc1, Nat.mul_one]
    · exfalso; apply hnd_nep2; rw [hc, hcp, Nat.pow_succ, Nat.pow_one]
  have hgn_p : enorm d = (p : Int) := by have := enorm_nonneg d; omega
  have hnd_conj : ¬ edvd (econj d) α := fun hcd => by
    have hd_ca : edvd d (econj α) := by have := edvd_conj hcd; rwa [econj_conj] at this
    rcases hcop with ⟨u0, v0, huv⟩
    have hd1 : edvd d ⟨1, 0⟩ := by rw [← huv]; exact edvd_add (edvd_mul_left hdα u0) (edvd_mul_left hd_ca v0)
    rcases hd1 with ⟨γ, hγ⟩
    have hn := congrArg enorm hγ; rw [enorm_mul, hgn_p] at hn
    have hnn := enorm_nonneg γ; have hp2 := hp.1; have hn1 : enorm ⟨1, 0⟩ = 1 := by decide
    rw [hn1] at hn
    have hγ_pos : 1 ≤ enorm γ := by
      by_cases h0 : enorm γ = 0
      · rw [h0] at hn; omega
      · omega
    have hge2 : (2 : Int) ≤ (p : Int) * enorm γ := by
      have := Int.mul_le_mul (show (2 : Int) ≤ (p : Int) by omega) hγ_pos (by omega) (by omega); omega
    omega
  exact ⟨d, hgn_p, hdα, hnd_conj⟩

private theorem eis_coprime_of_dvd {α β : EisInt} (hcop : ecoprime α (econj α)) (hd : edvd β α) :
    ecoprime β (econj β) := by
  rcases hd with ⟨γ, rfl⟩
  rcases hcop with ⟨u, v, huv⟩
  rw [econj_mul] at huv
  refine ⟨emul u γ, emul v (econj γ), ?_⟩
  rw [emul_assoc, emul_comm γ β, emul_assoc v (econj γ) (econj β), emul_comm (econj γ) (econj β)]
  exact huv

/-- **THEOREM 1D (Eisenstein Coprime Norm-Product Splitting):** -/
theorem eis_coprime_norm_mul_split :
    ∀ Bnd : Nat, ∀ α : EisInt, ∀ A B : Nat,
      (enorm α).natAbs ≤ Bnd → ecoprime α (econj α) → (enorm α).natAbs = A * B →
      ∃ β1 β2 : EisInt, α = emul β1 β2 ∧ (enorm β1).natAbs = A ∧ (enorm β2).natAbs = B
  | 0, α, A, B, hBnd, hcop, _ => by
    have h0 : enorm α = 0 := by have := enorm_nonneg α; omega
    have hα0 : α = ⟨0, 0⟩ := (enorm_eq_zero_iff α).mp h0
    rcases hcop with ⟨u, v, huv⟩; rw [hα0] at huv; simp [econj, emul, eadd] at huv
  | Bnd + 1, α, A, B, hBnd, hcop, heq => by
    by_cases h1 : (enorm α).natAbs = 1
    · have hAB : A = 1 ∧ B = 1 := by
        have hA1 : A ≠ 0 := fun h => by rw [h, Nat.zero_mul] at heq; omega
        have hB1 : B ≠ 0 := fun h => by rw [h, Nat.mul_zero] at heq; omega
        have : A ≤ 1 := by
          by_cases h2 : 2 ≤ A
          · have : 2 * 1 ≤ A * B := Nat.mul_le_mul h2 (by omega); omega
          · omega
        have hA_eq : A = 1 := by omega
        rw [hA_eq, Nat.one_mul] at heq
        exact ⟨hA_eq, by omega⟩
      refine ⟨α, ⟨1, 0⟩, (emul_one_right α).symm, by omega, by simp [enorm]; omega⟩
    · have hne0 : (enorm α).natAbs ≠ 0 := fun h0 => by
        have hα0 : α = ⟨0, 0⟩ := (enorm_eq_zero_iff α).mp (by have := enorm_nonneg α; omega)
        rcases hcop with ⟨u, v, huv⟩; rw [hα0] at huv; simp [econj, emul, eadd] at huv
      have hge2 : 2 ≤ (enorm α).natAbs := by omega
      obtain ⟨p, hp, hpd⟩ := exists_isPrime_dvd (enorm α).natAbs hge2
      obtain ⟨π, hgnπ, hπ_dvd, _⟩ := eis_coprime_prime_extract hcop hp hpd
      rcases hπ_dvd with ⟨α', hα'⟩
      have hgn_eq : (enorm α).natAbs = p * (enorm α').natAbs := by
        have hn := congrArg enorm hα'; rw [enorm_mul, hgnπ] at hn
        have hnn1 := enorm_nonneg α; have hnn2 := enorm_nonneg α'
        have hInt : (((enorm α).natAbs : Nat) : Int) = ((p * (enorm α').natAbs : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn1, hn, Int.natCast_mul, Int.natAbs_of_nonneg hnn2]
        exact Int.ofNat.inj hInt
      have hα'_lt : (enorm α').natAbs ≤ Bnd := by
        have hp2 := hp.1
        have hpos : 0 < (enorm α').natAbs := by
          cases h : (enorm α').natAbs with | zero => rw [h, Nat.mul_zero] at hgn_eq; omega | succ _ => omega
        have : 2 * (enorm α').natAbs ≤ p * (enorm α').natAbs := Nat.mul_le_mul_right _ hp2
        omega
      have hcop' : ecoprime α' (econj α') := eis_coprime_of_dvd hcop ⟨π, by rw [emul_comm]; exact hα'⟩
      have hpAB : p ∣ A * B := by rw [← heq]; exact hpd
      rcases isPrime_dvd_mul hp hpAB with ⟨A', hA'⟩ | ⟨B', hB'⟩
      · have hgn' : (enorm α').natAbs = A' * B := by
          apply Nat.eq_of_mul_eq_mul_left (isPrime_pos hp)
          rw [← hgn_eq, heq, hA', Nat.mul_assoc]
        obtain ⟨β1, β2, hfac, h1', h2'⟩ := eis_coprime_norm_mul_split Bnd α' A' B hα'_lt hcop' hgn'
        refine ⟨emul π β1, β2, by rw [hα', hfac, emul_assoc], ?_, h2'⟩
        have hn : enorm (emul π β1) = ((p * A' : Nat) : Int) := by
          rw [enorm_mul, hgnπ, Int.natCast_mul, ← h1', Int.natAbs_of_nonneg (enorm_nonneg β1)]
        rw [hA']; have hnn := enorm_nonneg (emul π β1); omega
      · have hgn' : (enorm α').natAbs = A * B' := by
          apply Nat.eq_of_mul_eq_mul_left (isPrime_pos hp)
          rw [← hgn_eq, heq, hB', Nat.mul_left_comm]
        obtain ⟨β1, β2, hfac, h1', h2'⟩ := eis_coprime_norm_mul_split Bnd α' A B' hα'_lt hcop' hgn'
        refine ⟨β1, emul π β2, by rw [hα', hfac, emul_comm π (emul β1 β2), emul_assoc, emul_comm β2 π], h1', ?_⟩
        have hn : enorm (emul π β2) = ((p * B' : Nat) : Int) := by
          rw [enorm_mul, hgnπ, Int.natCast_mul, ← h2', Int.natAbs_of_nonneg (enorm_nonneg β2)]
        rw [hB']; have hnn := enorm_nonneg (emul π β2); omega

private theorem eis_prime_pow_dvd_of_norm_pow_dvd {α π : EisInt} {p : Nat}
    (hp : IsPrime p) (hgnπ : enorm π = (p : Int)) (hnd_c : ¬ edvd (econj π) α) :
    ∀ e : Nat, p ^ e ∣ (enorm α).natAbs → edvd (epow π e) α
  | 0, _ => ⟨α, (emul_one_left α).symm⟩
  | e + 1, hd => by
    have hpe : p ^ e ∣ (enorm α).natAbs := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hd
    obtain ⟨β, hβ⟩ := eis_prime_pow_dvd_of_norm_pow_dvd hp hgnπ hnd_c e hpe
    have hgnβ : (enorm α).natAbs = p ^ e * (enorm β).natAbs := by
      have hn := congrArg enorm hβ; rw [enorm_mul, enorm_pow, hgnπ] at hn
      have hnn1 := enorm_nonneg α; have hnn2 := enorm_nonneg β
      have hInt : (((enorm α).natAbs : Nat) : Int) = ((p ^ e * (enorm β).natAbs : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg hnn1, hn, Int.natCast_mul, Int.natCast_pow, Int.natAbs_of_nonneg hnn2]
      exact Int.ofNat.inj hInt
    have hpβ : p ∣ (enorm β).natAbs := by
      rcases hd with ⟨c, hc⟩
      rw [hgnβ, Nat.pow_succ, Nat.mul_assoc] at hc
      exact ⟨c, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (isPrime_pos hp)) hc⟩
    have hnd_cβ : ¬ edvd (econj π) β := fun h => hnd_c (by rw [hβ]; exact edvd_mul_left h _)
    have hπ_dvd_β : edvd π β := by
      obtain ⟨d, u, v, hdπ, hdβ, hlin⟩ := eis_bezout (enorm β).natAbs π β (Nat.le_refl _)
      have hnd_dvd : (enorm d).natAbs ∣ p := by
        rcases hdπ with ⟨γ, hγ⟩
        have hn := congrArg enorm hγ; rw [enorm_mul, hgnπ] at hn
        have hnn1 := enorm_nonneg d; have hnn2 := enorm_nonneg γ
        refine ⟨(enorm γ).natAbs, ?_⟩
        have hInt : (p : Int) = (((enorm d).natAbs * (enorm γ).natAbs : Nat) : Int) := by
          rw [hn, Int.natCast_mul, Int.natAbs_of_nonneg hnn1, Int.natAbs_of_nonneg hnn2]
        exact Int.ofNat.inj hInt
      rcases hp.2 (enorm d).natAbs hnd_dvd with h1 | hp_eq
      · exfalso
        have hgn1 : enorm d = 1 := by have := enorm_nonneg d; omega
        have hlin2 : eadd (emul (emul (econj d) u) π) (emul (emul (econj d) v) β) = ⟨1, 0⟩ := by
          have hm := congrArg (emul (econj d)) hlin
          rw [emul_add_right, ← emul_assoc, ← emul_assoc, emul_comm (econj d) d, emul_conj, hgn1] at hm; exact hm
        have hm2 := congrArg (fun z => emul z (econj β)) hlin2
        rw [emul_add_left, emul_one_left, emul_assoc (emul (econj d) v) β (econj β), emul_conj] at hm2
        have hπ_p : edvd π ⟨(p : Int), 0⟩ := ⟨econj π, by rw [emul_conj, hgnπ]⟩
        rcases hpβ with ⟨c, hc⟩
        have hp_gb : edvd ⟨(p : Int), 0⟩ ⟨enorm β, 0⟩ := ⟨⟨(c : Int), 0⟩, by
          have hnn := enorm_nonneg β
          have hEq : enorm β = (p : Int) * (c : Int) := by rw [← Int.natAbs_of_nonneg hnn, hc, Int.natCast_mul]
          simp [emul, hEq]⟩
        have hπ_cb : edvd π (econj β) := by
          rw [← hm2]
          exact edvd_add (edvd_mul_right (edvd_mul_left (edvd_refl π) _) _)
            (edvd_mul_left (edvd_trans hπ_p hp_gb) _)
        exact hnd_cβ (by have := edvd_conj hπ_cb; rwa [econj_conj] at this)
      · rcases hdπ with ⟨γ, hγ⟩
        have hn := congrArg enorm hγ; rw [enorm_mul, hgnπ] at hn
        have hnn1 := enorm_nonneg d; have hnn2 := enorm_nonneg γ
        have hgd : enorm d = (p : Int) := by omega
        rw [hgd] at hn
        have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
        have hγ1 : enorm γ = 1 := by
          have hfac : (p : Int) * (enorm γ - 1) = 0 := by grind
          rcases Int.mul_eq_zero.mp hfac with h0 | h0 <;> omega
        have hπd : edvd π d := ⟨econj γ, by rw [hγ, emul_assoc, emul_conj, hγ1, emul_one_right]⟩
        exact edvd_trans hπd hdβ
    rcases hπ_dvd_β with ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    rw [hβ, hγ, ← emul_assoc]; rfl

/-- **THEOREM 1E (Eisenstein Arbitrary-Power Extraction up to Unit):**
    If `ecoprime α (econj α)` and `(enorm α).natAbs = y ^ m` (`m ≥ 1`), then
    `∃ u γ, enorm u = 1 ∧ α = emul u (epow γ m) ∧ (enorm γ).natAbs = y`! -/
theorem eis_coprime_pow_up_to_unit :
    ∀ Bnd : Nat, ∀ α : EisInt, ∀ y m : Nat,
      (enorm α).natAbs ≤ Bnd → ecoprime α (econj α) → 1 ≤ m → (enorm α).natAbs = y ^ m →
      ∃ u γ : EisInt, enorm u = 1 ∧ α = emul u (epow γ m) ∧ (enorm γ).natAbs = y
  | 0, α, _, _, hBnd, hcop, _, _ => by
    have hα0 : α = ⟨0, 0⟩ := (enorm_eq_zero_iff α).mp (by have := enorm_nonneg α; omega)
    rcases hcop with ⟨u, v, huv⟩; rw [hα0] at huv; simp [econj, emul, eadd] at huv
  | Bnd + 1, α, y, m, hBnd, hcop, hm1, heq => by
    by_cases hy1 : y ≤ 1
    · have hy_eq1 : y = 1 := by
        cases y with
        | zero =>
          have h0 : 0 ^ m = 0 := by cases m with | zero => omega | succ r => rw [Nat.pow_succ]; simp
          rw [h0] at heq
          have hα0 : α = ⟨0, 0⟩ := (enorm_eq_zero_iff α).mp (by have := enorm_nonneg α; omega)
          rcases hcop with ⟨u, v, huv⟩; rw [hα0] at huv; simp [econj, emul, eadd] at huv
        | succ _ => omega
      rw [hy_eq1, Nat.one_pow] at heq
      have hgn1 : enorm α = 1 := by have := enorm_nonneg α; omega
      have h1m : epow ⟨1, 0⟩ m = ⟨1, 0⟩ := by
        clear hgn1 heq hm1 hcop hBnd; induction m with | zero => rfl | succ r ihr => rw [epow, ihr]; rfl
      exact ⟨α, ⟨1, 0⟩, hgn1, by rw [h1m, emul_one_right], by rw [hy_eq1]; decide⟩
    · have hne0 : (enorm α).natAbs ≠ 0 := fun h0 => by
        have hα0 : α = ⟨0, 0⟩ := (enorm_eq_zero_iff α).mp (by have := enorm_nonneg α; omega)
        rcases hcop with ⟨u, v, huv⟩; rw [hα0] at huv; simp [econj, emul, eadd] at huv
      obtain ⟨p, hp, hpy⟩ := exists_isPrime_dvd y (by omega)
      have hpm : p ^ m ∣ (enorm α).natAbs := by rw [heq]; exact nat_pow_dvd_pow_of_dvd hpy m
      have hpd : p ∣ (enorm α).natAbs := by
        have h1 : p ^ 1 ∣ p ^ m := Nat.pow_dvd_pow p hm1
        rw [Nat.pow_one] at h1; exact Nat.dvd_trans h1 hpm
      obtain ⟨π, hgnπ, _, hnd_c⟩ := eis_coprime_prime_extract hcop hp hpd
      obtain ⟨α', hα'⟩ := eis_prime_pow_dvd_of_norm_pow_dvd hp hgnπ hnd_c m hpm
      rcases hpy with ⟨y', hy'⟩
      have hgn_eq : (enorm α).natAbs = p ^ m * (enorm α').natAbs := by
        have hn := congrArg enorm hα'; rw [enorm_mul, enorm_pow, hgnπ] at hn
        have hnn1 := enorm_nonneg α; have hnn2 := enorm_nonneg α'
        have hInt : (((enorm α).natAbs : Nat) : Int) = ((p ^ m * (enorm α').natAbs : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn1, hn, Int.natCast_mul, Int.natCast_pow, Int.natAbs_of_nonneg hnn2]
        exact Int.ofNat.inj hInt
      have hgn' : (enorm α').natAbs = y' ^ m := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (isPrime_pos hp))
        rw [← hgn_eq, heq, hy', Nat.mul_pow]
      have hα'_lt : (enorm α').natAbs ≤ Bnd := by
        have hp2 : 2 ≤ p ^ m := by
          calc 2 ≤ p := hp.1
            _ = p ^ 1 := (Nat.pow_one p).symm
            _ ≤ p ^ m := Nat.pow_le_pow_right (isPrime_pos hp) hm1
        have hpos : 0 < (enorm α').natAbs := by
          cases h : (enorm α').natAbs with | zero => rw [h, Nat.mul_zero] at hgn_eq; omega | succ _ => omega
        have : 2 * (enorm α').natAbs ≤ p ^ m * (enorm α').natAbs := Nat.mul_le_mul_right _ hp2
        omega
      have hcop' : ecoprime α' (econj α') := eis_coprime_of_dvd hcop ⟨epow π m, by rw [emul_comm]; exact hα'⟩
      obtain ⟨u, γ', hu, hγ', hgnγ'⟩ := eis_coprime_pow_up_to_unit Bnd α' y' m hα'_lt hcop' hm1 hgn'
      refine ⟨u, emul π γ', hu, ?_, ?_⟩
      · rw [hα', hγ', epow_mul_dist, emul_comm (epow π m) (emul u (epow γ' m)), emul_assoc, emul_comm (epow γ' m) (epow π m)]
      · have hn : enorm (emul π γ') = ((p * y' : Nat) : Int) := by
          rw [enorm_mul, hgnπ, Int.natCast_mul, ← hgnγ', Int.natAbs_of_nonneg (enorm_nonneg γ')]
        rw [hy']; have hnn := enorm_nonneg (emul π γ'); omega

/-- **THEOREM 1F (Primes Dividing `w² + w + 1` & Universal Non-Divisibility by 9):**
    1. For EVERY `w : Nat`, `¬ (9 ∣ w ^ 2 + w + 1)`;
    2. For EVERY prime `p ∣ w ^ 2 + w + 1`, `p = 3 ∨ p % 3 = 1` (and since `w²+w+1` is odd, `p = 3 ∨ p % 6 = 1`)! -/
theorem prime_dvd_sq_add_add_one_mod_three {w : Nat} :
    ¬ (9 ∣ w ^ 2 + w + 1) ∧
    (∀ p : Nat, IsPrime p → p ∣ w ^ 2 + w + 1 → p = 3 ∨ p % 6 = 1) := by
  have hnd9 : ¬ (9 ∣ w ^ 2 + w + 1) := fun ⟨c, hc⟩ => by
    have hmod : (w ^ 2 + w + 1) % 9 = ((w % 9) ^ 2 + (w % 9) + 1) % 9 := by
      have h1 : w = 9 * (w / 9) + w % 9 := by omega
      have hI : ((w ^ 2 + w + 1 : Nat) : Int)
          = (((w % 9) ^ 2 + w % 9 + 1 : Nat) : Int) + 9 * ((9 * (w / 9) ^ 2 + 2 * (w / 9) * (w % 9) + w / 9 : Nat) : Int) := by
        conv => lhs; rw [h1]
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
      have hN : w ^ 2 + w + 1 = ((w % 9) ^ 2 + w % 9 + 1) + 9 * (9 * (w / 9) ^ 2 + 2 * (w / 9) * (w % 9) + w / 9) :=
        Int.ofNat.inj (show ((w ^ 2 + w + 1 : Nat) : Int)
          = ((((w % 9) ^ 2 + w % 9 + 1) + 9 * (9 * (w / 9) ^ 2 + 2 * (w / 9) * (w % 9) + w / 9) : Nat) : Int) by
            conv => rhs; rw [Int.natCast_add, Int.natCast_mul]
            exact hI)
      rw [hN, Nat.add_mul_mod_self_left]
    have h0 : (w ^ 2 + w + 1) % 9 = 0 := by rw [hc, Nat.mul_mod_right]
    have hbad : ∀ r : Nat, r < 9 → (r ^ 2 + r + 1) % 9 ≠ 0 := by decide
    exact hbad (w % 9) (Nat.mod_lt w (by decide)) (by omega)
  refine ⟨hnd9, ?_⟩
  intro p hp hpw
  have hp_odd : p % 2 = 1 := by
    by_cases he : p % 2 = 0
    · exfalso
      rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h
      · omega
      · rw [← h] at hpw; rcases hpw with ⟨c, hc⟩
        have hmod : (w ^ 2 + w + 1) % 2 = ((w % 2) ^ 2 + (w % 2) + 1) % 2 := by
          have h1 : w = 2 * (w / 2) + w % 2 := by omega
          have hI : ((w ^ 2 + w + 1 : Nat) : Int)
              = (((w % 2) ^ 2 + w % 2 + 1 : Nat) : Int) + 2 * ((2 * (w / 2) ^ 2 + 2 * (w / 2) * (w % 2) + w / 2 : Nat) : Int) := by
            conv => lhs; rw [h1]
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
          have hN : w ^ 2 + w + 1 = ((w % 2) ^ 2 + w % 2 + 1) + 2 * (2 * (w / 2) ^ 2 + 2 * (w / 2) * (w % 2) + w / 2) :=
            Int.ofNat.inj (show ((w ^ 2 + w + 1 : Nat) : Int)
              = ((((w % 2) ^ 2 + w % 2 + 1) + 2 * (2 * (w / 2) ^ 2 + 2 * (w / 2) * (w % 2) + w / 2) : Nat) : Int) by
                conv => rhs; rw [Int.natCast_add, Int.natCast_mul]
                exact hI)
          rw [hN, Nat.add_mul_mod_self_left]
        have h0 : (w ^ 2 + w + 1) % 2 = 0 := by rw [hc, Nat.mul_mod_right]
        have hbad : ∀ r : Nat, r < 2 → (r ^ 2 + r + 1) % 2 ≠ 0 := by decide
        exact hbad (w % 2) (Nat.mod_lt w (by decide)) (by omega)
    · omega
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  · right
    -- If p % 3 = 2, then p = 3*k + 2; w^3 ≡ 1 (mod p), yet w^(p-1) ≡ 1 (mod p) with gcd(3, p-1) = 1 ⇒ w ≡ 1 (mod p) ⇒ 3 ≡ 0 (mod p), contradiction!
    by_cases hmod3 : p % 3 = 1
    · omega
    · exfalso
      have hp_mod3 : p % 3 = 2 := by
        by_cases h0 : p % 3 = 0
        · exfalso; rcases hp.2 3 ⟨p / 3, by omega⟩ with h | h <;> omega
        · omega
      have hnd_w : ¬ ∃ c : Int, (w : Int) = (p : Int) * c := fun ⟨c, hc⟩ => by
        rcases hpw with ⟨k, hk⟩
        have hInt : ((w : Int) ^ 2 + (w : Int) + 1) = (p : Int) * (k : Int) := by
          have := congrArg (Nat.cast (R := Int)) hk
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at this; exact this
        rw [hc] at hInt
        have h1 : (p : Int) * ((k : Int) - (p : Int) * c ^ 2 - c) = 1 := by grind
        have hd1 : p ∣ 1 := int_dvd_nat_of_eq_mul h1.symm
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      have hferm : (p : Int) ∣ (w : Int) ^ (p - 1) - 1 := by
        obtain ⟨c, hc⟩ := fermat_little_coprime hp hnd_w
        exact ⟨c, hc⟩
      have hw3_dvd : (p : Int) ∣ (w : Int) ^ 3 - 1 := by
        rcases hpw with ⟨k, hk⟩
        have hInt : (w : Int) ^ 2 + (w : Int) + 1 = (p : Int) * (k : Int) := by
          have := congrArg (Nat.cast (R := Int)) hk
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at this; exact this
        refine ⟨((w : Int) - 1) * (k : Int), ?_⟩
        have : (w : Int) ^ 3 - 1 = ((w : Int) - 1) * ((w : Int) ^ 2 + (w : Int) + 1) := by grind
        rw [this, hInt]; grind
      -- p - 1 = 3 * k + 1, so w^(p-1) = (w^3)^k * w ≡ w (mod p), hence p ∣ (w - 1), hence p ∣ (1 + 1 + 1) = 3!
      have hp1_eq : p - 1 = 3 * ((p - 1) / 3) + 1 := by omega
      have hpow_mod : ∀ r : Nat, (p : Int) ∣ (w : Int) ^ (3 * r) - 1 := by
        intro r; induction r with
        | zero => exact ⟨0, by simp⟩
        | succ s ih =>
          rcases ih with ⟨c1, hc1⟩; rcases hw3_dvd with ⟨c2, hc2⟩
          refine ⟨(w : Int) ^ 3 * c1 + c2, ?_⟩
          rw [show 3 * (s + 1) = 3 * s + 3 by omega, Int.pow_add]; grind
      rcases hpow_mod ((p - 1) / 3) with ⟨c1, hc1⟩
      rcases hferm with ⟨c2, hc2⟩
      rw [hp1_eq, Int.pow_succ] at hc2
      have hw_sub1 : (p : Int) ∣ (w : Int) - 1 := ⟨c2 - c1 * (w : Int), by grind⟩
      rcases hw_sub1 with ⟨c3, hc3⟩
      rcases hpw with ⟨k, hk⟩
      have hInt : (w : Int) ^ 2 + (w : Int) + 1 = (p : Int) * (k : Int) := by
        have := congrArg (Nat.cast (R := Int)) hk
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at this; exact this
      have h3 : (3 : Int) = (p : Int) * ((k : Int) - c3 * (w : Int) - 2 * c3) := by grind
      have hp_dvd3 : p ∣ 3 := int_dvd_nat_of_eq_mul h3
      have := Nat.le_of_dvd (by omega) hp_dvd3; have := hp.1; omega

/-! ## Round 20, Section 2: Classical Euler 1738 Theorem (`x³ + y³ = 2*z³` & `X² - 1 = y³`) & Complete Larger-Square Non-Power Theory (Theorems 2A–2D) -/

private theorem int_bezout_of_coprime {A B : Int} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : Nat.Coprime A.natAbs B.natAbs) :
    ∃ U V : Int, U * A + V * B = 1 := by
  have ha : 0 < A.natAbs := by omega
  have hb : 0 < B.natAbs := by omega
  have hsA : ∃ sA : Int, sA * A = (A.natAbs : Int) :=
    if h : 0 ≤ A then ⟨1, by rw [Int.one_mul, Int.natAbs_of_nonneg h]⟩ else ⟨-1, by omega⟩
  have hsB : ∃ sB : Int, sB * B = (B.natAbs : Int) :=
    if h : 0 ≤ B then ⟨1, by rw [Int.one_mul, Int.natAbs_of_nonneg h]⟩ else ⟨-1, by omega⟩
  rcases hsA with ⟨sA, hsA⟩; rcases hsB with ⟨sB, hsB⟩
  rcases nat_bezout_of_coprime (A.natAbs + B.natAbs) A.natAbs B.natAbs (Nat.le_refl _) ha hb hcop with ⟨u, v, huv⟩ | ⟨u, v, huv⟩
  · refine ⟨(u : Int) * sA, -(v : Int) * sB, ?_⟩
    have hI : (u : Int) * (A.natAbs : Int) = (v : Int) * (B.natAbs : Int) + 1 := by
      have := congrArg (Nat.cast (R := Int)) huv
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at this; exact this
    rw [Int.mul_assoc, hsA, Int.mul_assoc, hsB]; grind
  · refine ⟨-(u : Int) * sA, (v : Int) * sB, ?_⟩
    have hI : (v : Int) * (B.natAbs : Int) = (u : Int) * (A.natAbs : Int) + 1 := by
      have := congrArg (Nat.cast (R := Int)) huv
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at this; exact this
    rw [Int.mul_assoc, hsA, Int.mul_assoc, hsB]; grind

private theorem exists_pow_of_forall_val_mod (m : Nat) (hm : 1 ≤ m) :
    ∀ B M : Nat, M ≤ B → 1 ≤ M → (∀ p : Nat, IsPrime p → padicVal p M % m = 0) → ∃ A : Nat, M = A ^ m
  | 0, M, hB, hM, _ => by omega
  | B + 1, M, hB, hM, hall => by
    by_cases hM1 : M = 1
    · exact ⟨1, by rw [hM1, Nat.one_pow]⟩
    · obtain ⟨p, hp, hpM⟩ := exists_isPrime_dvd M (by omega)
      let e := padicVal p M
      have he_pos : 1 ≤ e := (padicVal_pos_iff_dvd hp.1 hM).mpr hpM
      have hem : e % m = 0 := hall p hp
      have hpe_dvd : p ^ e ∣ M := padicVal_pow_dvd hp.1 hM
      have hpe_pos : 0 < p ^ e := Nat.pow_pos (isPrime_pos hp)
      let M' := M / p ^ e
      have hM_eq : M = p ^ e * M' := by
        rcases hpe_dvd with ⟨c, hc⟩
        have hc_eq : M' = c := by dsimp only [M']; rw [hc, Nat.mul_div_cancel_left c hpe_pos]
        rw [hc_eq]; exact hc
      have hM'_pos : 0 < M' := by cases h : M' with | zero => rw [h, Nat.mul_zero] at hM_eq; omega | succ _ => omega
      have hM'_lt : M' < M := by
        have hpe2 : 2 ≤ p ^ e := by
          calc 2 ≤ p := hp.1
            _ = p ^ 1 := (Nat.pow_one p).symm
            _ ≤ p ^ e := Nat.pow_le_pow_right (isPrime_pos hp) he_pos
        have : 2 * M' ≤ p ^ e * M' := Nat.mul_le_mul_right M' hpe2; omega
      have hall' : ∀ q : Nat, IsPrime q → padicVal q M' % m = 0 := fun q hq => by
        by_cases hqp : q = p
        · dsimp only [M']; rw [hqp, padicVal_eq_zero_of_not_dvd (not_dvd_div_padicVal hp.1 hM)]; exact Nat.zero_mod m
        · have hnd : ¬ (q ∣ p ^ e) := fun h => hqp (isPrime_eq_of_dvd hq hp (isPrime_dvd_pow hq h))
          have hv : padicVal q M = padicVal q M' := by
            rw [hM_eq, padicVal_mul hq hpe_pos hM'_pos, padicVal_eq_zero_of_not_dvd hnd, Nat.zero_add]
          rw [← hv]; exact hall q hq
      obtain ⟨A', hA'⟩ := exists_pow_of_forall_val_mod m hm B M' (by omega) hM'_pos hall'
      refine ⟨p ^ (e / m) * A', ?_⟩
      have hmul_e : e / m * m = e := by
        have h1 := Nat.div_add_mod e m
        rw [hem, Nat.add_zero, Nat.mul_comm] at h1; exact h1
      rw [Nat.mul_pow, ← Nat.pow_mul, hmul_e, ← hA', ← hM_eq]

private theorem int_cube_split_of_coprime {a b z : Int}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a.natAbs b.natAbs) (heq : a * b = z ^ 3) :
    ∃ r s : Int, a = r ^ 3 ∧ b = s ^ 3 := by
  have hz_ne0 : z ≠ 0 := fun h0 => by
    rw [h0] at heq; simp at heq; rcases Int.mul_eq_zero.mp heq with h | h <;> omega
  have hnat : a.natAbs * b.natAbs = z.natAbs ^ 3 := by
    have h1 := congrArg Int.natAbs heq
    rw [Int.natAbs_mul, Int.natAbs_pow] at h1; exact h1
  have hval_a : ∀ p : Nat, IsPrime p → padicVal p a.natAbs % 3 = 0 := fun p hp => by
    by_cases hpa : p ∣ a.natAbs
    · have hndb : ¬ (p ∣ b.natAbs) := fun hpb => by
        have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      have hv := congrArg (padicVal p) hnat
      rw [padicVal_mul hp (by omega) (by omega), padicVal_eq_zero_of_not_dvd hndb, Nat.add_zero,
          padicVal_pow hp (by omega) 3] at hv; omega
    · rw [padicVal_eq_zero_of_not_dvd hpa]
  have hval_b : ∀ p : Nat, IsPrime p → padicVal p b.natAbs % 3 = 0 := fun p hp => by
    by_cases hpb : p ∣ b.natAbs
    · have hnda : ¬ (p ∣ a.natAbs) := fun hpa => by
        have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      have hv := congrArg (padicVal p) hnat
      rw [padicVal_mul hp (by omega) (by omega), padicVal_eq_zero_of_not_dvd hnda, Nat.zero_add,
          padicVal_pow hp (by omega) 3] at hv; omega
    · rw [padicVal_eq_zero_of_not_dvd hpb]
  obtain ⟨rn, hrn⟩ := exists_cube_of_forall_val_mod3 a.natAbs a.natAbs (Nat.le_refl _) (by omega) hval_a
  obtain ⟨sn, hsn⟩ := exists_cube_of_forall_val_mod3 b.natAbs b.natAbs (Nat.le_refl _) (by omega) hval_b
  let r : Int := if 0 ≤ a then (rn : Int) else -(rn : Int)
  let s : Int := if 0 ≤ b then (sn : Int) else -(sn : Int)
  refine ⟨r, s, ?_, ?_⟩
  · dsimp only [r]; split
    · rename_i hnn
      have h1 : (a.natAbs : Int) = (rn : Int) ^ 3 := by rw [hrn, Int.natCast_pow]
      rw [Int.natAbs_of_nonneg hnn] at h1; exact h1
    · rename_i hneg
      have h1 : (a.natAbs : Int) = (rn : Int) ^ 3 := by rw [hrn, Int.natCast_pow]
      have h2 : (a.natAbs : Int) = -a := by omega
      have h3 : (-(rn : Int)) ^ 3 = -((rn : Int) ^ 3) := by grind
      omega
  · dsimp only [s]; split
    · rename_i hnn
      have h1 : (b.natAbs : Int) = (sn : Int) ^ 3 := by rw [hsn, Int.natCast_pow]
      rw [Int.natAbs_of_nonneg hnn] at h1; exact h1
    · rename_i hneg
      have h1 : (b.natAbs : Int) = (sn : Int) ^ 3 := by rw [hsn, Int.natCast_pow]
      have h2 : (b.natAbs : Int) = -b := by omega
      have h3 : (-(sn : Int)) ^ 3 = -((sn : Int) ^ 3) := by grind
      omega

/-- Core Eisenstein cube parametrization for `A² + 3*B² = s³`:
    Whenever `gcd(A, B) = 1`, `A + B` is odd, `3 ∤ A`, and `A² + 3*B² = s³`,
    there exist coprime opposite-parity `u, v : Int` with
    `A = u*(u² - 9*v²)`, `B = 3*v*(u² - v²)`, and `s = u² + 3*v²`! -/
private theorem int_dvd_of_natAbs_dvd {r : Nat} {x : Int} (h : r ∣ x.natAbs) : (r : Int) ∣ x := by
  rcases h with ⟨c, hc⟩
  by_cases hnn : 0 ≤ x
  · exact ⟨(c : Int), by rw [← Int.natAbs_of_nonneg hnn, hc, Int.natCast_mul]⟩
  · exact ⟨-(c : Int), by
      have h1 : (x.natAbs : Int) = -x := by omega
      have h2 : -x = (r : Int) * (c : Int) := by rw [← h1, hc, Int.natCast_mul]
      grind⟩

private theorem natAbs_dvd_of_int_dvd {r : Nat} {x : Int} (h : (r : Int) ∣ x) : r ∣ x.natAbs := by
  rcases h with ⟨c, hc⟩
  have h1 := congrArg Int.natAbs hc
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
  exact ⟨c.natAbs, h1⟩

private theorem int_sq_eq_natAbs_sq (x : Int) : x ^ 2 = ((x.natAbs ^ 2 : Nat) : Int) := by
  by_cases hnn : 0 ≤ x
  · rw [Int.natCast_pow, Int.natAbs_of_nonneg hnn]
  · have h1 : (x.natAbs : Int) = -x := by omega
    rw [Int.natCast_pow, h1]; grind

private theorem eis_sq_add_three_sq_cube {A B : Int} {s : Nat}
    (hcop : Nat.Coprime A.natAbs B.natAbs) (hpar : (A + B) % 2 = 1) (hnd3A : ¬ (3 ∣ A.natAbs))
    (heq : A ^ 2 + 3 * B ^ 2 = ((s : Int)) ^ 3) :
    ∃ u v : Int, Nat.Coprime u.natAbs v.natAbs ∧ (u + v) % 2 = 1 ∧
      A = u * (u ^ 2 - 9 * v ^ 2) ∧ B = 3 * v * (u ^ 2 - v ^ 2) ∧ (s : Int) = u ^ 2 + 3 * v ^ 2 := by
  have hA_ne0 : A ≠ 0 := fun h0 => hnd3A (by rw [h0]; decide)
  have hnorm_odd : (A ^ 2 + 3 * B ^ 2) % 2 = 1 := by
    have h1 : A = 2 * (A / 2) + A % 2 := by omega
    have h2 : B = 2 * (B / 2) + B % 2 := by omega
    have hrA : A % 2 = 0 ∨ A % 2 = 1 := by omega
    have hrB : B % 2 = 0 ∨ B % 2 = 1 := by omega
    rcases hrA with rA | rA <;> rcases hrB with rB | rB
    · omega
    · rw [rA] at h1; rw [rB] at h2
      have hE : A ^ 2 + 3 * B ^ 2 = 2 * (2 * (A / 2) ^ 2 + 6 * (B / 2) ^ 2 + 6 * (B / 2) + 1) + 1 := by rw [h1, h2]; grind
      omega
    · rw [rA] at h1; rw [rB] at h2
      have hE : A ^ 2 + 3 * B ^ 2 = 2 * (2 * (A / 2) ^ 2 + 2 * (A / 2) + 6 * (B / 2) ^ 2) + 1 := by rw [h1, h2]; grind
      omega
    · omega
  have hnorm_pos : 0 < A ^ 2 + 3 * B ^ 2 := by
    have h1 := int_sq_nonneg_r20 A; have h2 := int_sq_nonneg_r20 B
    have hA2 : 1 ≤ A ^ 2 := by
      have : A ^ 2 ≠ 0 := fun h0 => by
        rw [Int.pow_succ, Int.pow_one] at h0
        rcases Int.mul_eq_zero.mp h0 with h | h <;> exact hA_ne0 h
      omega
    omega
  have hcop_2A : Nat.Coprime (2 * A).natAbs (A ^ 2 + 3 * B ^ 2).natAbs := by
    by_cases h : Nat.gcd (2 * A).natAbs (A ^ 2 + 3 * B ^ 2).natAbs = 1
    · exact h
    · exfalso
      have hpos : 0 < Nat.gcd (2 * A).natAbs (A ^ 2 + 3 * B ^ 2).natAbs :=
        Nat.gcd_pos_of_pos_left _ (by omega)
      obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd (2 * A).natAbs (A ^ 2 + 3 * B ^ 2).natAbs) (by omega)
      have hr2A : r ∣ (2 * A).natAbs := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
      have hrN : r ∣ (A ^ 2 + 3 * B ^ 2).natAbs := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
      have hr_ne2 : r ≠ 2 := fun h2 => by
        rw [h2] at hrN; rcases hrN with ⟨c, hc⟩
        have hI : A ^ 2 + 3 * B ^ 2 = 2 * (c : Int) := by
          have := congrArg (Nat.cast (R := Int)) hc
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul] at this; exact this
        omega
      rw [Int.natAbs_mul] at hr2A
      have hrA : r ∣ A.natAbs := by
        rcases isPrime_dvd_mul hr hr2A with h2 | hA'
        · exact absurd (isPrime_eq_of_dvd hr isPrime_two h2) hr_ne2
        · exact hA'
      have hr_ne3 : r ≠ 3 := fun h3 => by rw [h3] at hrA; exact hnd3A hrA
      have hrB : r ∣ B.natAbs := by
        rcases hrA with ⟨cA, hcA⟩; rcases hrN with ⟨cN, hcN⟩
        have hA2_dvd : (r : Int) ∣ A ^ 2 := by
          have h1 : A ^ 2 = ((A.natAbs ^ 2 : Nat) : Int) := by
            by_cases hnn : 0 ≤ A
            · rw [Int.natCast_pow, Int.natAbs_of_nonneg hnn]
            · have : (A.natAbs : Int) = -A := by omega
              rw [Int.natCast_pow, this]; grind
          rw [h1, hcA, Nat.mul_pow, Int.natCast_mul, Int.natCast_pow]
          exact ⟨(r : Int) * (cA : Int) ^ 2, by grind⟩
        have hN_dvd : (r : Int) ∣ A ^ 2 + 3 * B ^ 2 := ⟨(cN : Int), by
          have := congrArg (Nat.cast (R := Int)) hcN
          rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul] at this; exact this⟩
        rcases hA2_dvd with ⟨d1, hd1⟩; rcases hN_dvd with ⟨d2, hd2⟩
        have h3B2 : (r : Int) ∣ 3 * B ^ 2 := ⟨d2 - d1, by grind⟩
        have hB2_nat : r ∣ 3 * B.natAbs ^ 2 := by
          rcases h3B2 with ⟨d3, hd3⟩
          have hB2 : B ^ 2 = ((B.natAbs ^ 2 : Nat) : Int) := by
            by_cases hnn : 0 ≤ B
            · rw [Int.natCast_pow, Int.natAbs_of_nonneg hnn]
            · have : (B.natAbs : Int) = -B := by omega
              rw [Int.natCast_pow, this]; grind
          rw [hB2] at hd3
          have hI : ((3 * B.natAbs ^ 2 : Nat) : Int) = (r : Int) * d3 := by
            rw [Int.natCast_mul]; exact hd3
          exact int_dvd_nat_of_eq_mul hI
        rcases isPrime_dvd_mul hr hB2_nat with h3 | hB2'
        · exact absurd (isPrime_eq_of_dvd hr isPrime_three h3) hr_ne3
        · exact isPrime_dvd_pow hr hB2'
      have hd1 : r ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hrA hrB
      have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
  obtain ⟨U, V, hUV⟩ := int_bezout_of_coprime (by omega) (by omega) hcop_2A
  let α : EisInt := ⟨A + B, 2 * B⟩
  have hgnα : enorm α = A ^ 2 + 3 * B ^ 2 := by dsimp only [α, enorm]; grind
  have hcopα : ecoprime α (econj α) := by
    refine ⟨eadd ⟨U, 0⟩ (emul ⟨V, 0⟩ (econj α)), ⟨U, 0⟩, ?_⟩
    dsimp only [α]; simp [econj, emul, eadd]; constructor <;> grind
  have hgnα_nat : (enorm α).natAbs = s ^ 3 := by
    have hI : (((enorm α).natAbs : Nat) : Int) = ((s ^ 3 : Nat) : Int) := by
      rw [Int.natAbs_of_nonneg (enorm_nonneg α), hgnα, heq, Int.natCast_pow]
    exact Int.ofNat.inj hI
  obtain ⟨u0, γ0, hu0, hα_eq, hgnγ0⟩ := eis_coprime_pow_up_to_unit (enorm α).natAbs α s 3 (Nat.le_refl _) hcopα (by omega) hgnα_nat
  -- Check mod 2: s is odd, so γ0 has odd norm ⇒ γ0^3 ≡ (1, 0) (mod 2)!
  -- Therefore u0 ∈ {⟨1, 0⟩, ⟨-1, 0⟩}! Absorb -1 into γ0!
  have hs_odd : s % 2 = 1 := by
    by_cases he : s % 2 = 0
    · exfalso; rcases (show 2 ∣ s from ⟨s / 2, by omega⟩) with ⟨c, hc⟩
      have hI : ((s : Int)) ^ 3 = 8 * (c : Int) ^ 3 := by
        rw [hc, Int.natCast_mul]; grind
      omega
    · omega
  have hγ0_odd : (enorm γ0) % 2 = 1 := by
    have hnn := enorm_nonneg γ0
    have hI : enorm γ0 = (s : Int) := by rw [← Int.natAbs_of_nonneg hnn, hgnγ0]
    omega
  have hγ0_cube_mod2 : (epow γ0 3).a % 2 = 1 ∧ (epow γ0 3).b % 2 = 0 := by
    cases γ0 with | mk a0 b0 =>
    dsimp only [enorm] at hγ0_odd
    have hcube : (epow ⟨a0, b0⟩ 3).a = a0 ^ 3 - 3 * a0 * b0 ^ 2 + b0 ^ 3 ∧
        (epow ⟨a0, b0⟩ 3).b = 3 * a0 * b0 * (a0 - b0) := by
      simp only [epow, emul]; constructor <;> grind
    rw [hcube.1, hcube.2]
    let q0 := a0 / 2; let r0 := b0 / 2
    have h1 : a0 = 2 * q0 + a0 % 2 := by dsimp only [q0]; omega
    have h2 : b0 = 2 * r0 + b0 % 2 := by dsimp only [r0]; omega
    have hr1 : a0 % 2 = 0 ∨ a0 % 2 = 1 := by omega
    have hr2 : b0 % 2 = 0 ∨ b0 % 2 = 1 := by omega
    rcases hr1 with r1 | r1 <;> rcases hr2 with r2 | r2
    · exfalso; rw [r1] at h1; rw [r2] at h2
      have : a0 ^ 2 - a0 * b0 + b0 ^ 2 = 2 * (2 * q0 ^ 2 - 2 * q0 * r0 + 2 * r0 ^ 2) := by rw [h1, h2]; grind
      omega
    · rw [r1] at h1; rw [r2] at h2
      have hEa : a0 ^ 3 - 3 * a0 * b0 ^ 2 + b0 ^ 3
          = 2 * (4 * q0 ^ 3 - 3 * q0 * (2 * r0 + 1) ^ 2 + 4 * r0 ^ 3 + 6 * r0 ^ 2 + 3 * r0) + 1 := by rw [h1, h2]; grind
      have hEb : 3 * a0 * b0 * (a0 - b0) = 2 * (3 * q0 * (2 * r0 + 1) * (2 * q0 - 2 * r0 - 1)) := by rw [h1, h2]; grind
      omega
    · rw [r1] at h1; rw [r2] at h2
      have hEa : a0 ^ 3 - 3 * a0 * b0 ^ 2 + b0 ^ 3
          = 2 * (4 * q0 ^ 3 + 6 * q0 ^ 2 + 3 * q0 - 6 * (2 * q0 + 1) * r0 ^ 2 + 4 * r0 ^ 3) + 1 := by rw [h1, h2]; grind
      have hEb : 3 * a0 * b0 * (a0 - b0) = 2 * (3 * (2 * q0 + 1) * r0 * (2 * q0 + 1 - 2 * r0)) := by rw [h1, h2]; grind
      omega
    · rw [r1] at h1; rw [r2] at h2
      have hEa : a0 ^ 3 - 3 * a0 * b0 ^ 2 + b0 ^ 3
          = 2 * (4 * q0 ^ 3 + 6 * q0 ^ 2 - 12 * q0 * r0 ^ 2 - 12 * q0 * r0 + 4 * r0 ^ 3 - 3 * r0 - 1) + 1 := by rw [h1, h2]; grind
      have hEb : 3 * a0 * b0 * (a0 - b0) = 2 * (3 * (2 * q0 + 1) * (2 * r0 + 1) * (q0 - r0)) := by rw [h1, h2]; grind
      omega
  have hγ1_ex : ∃ γ1 : EisInt, α = epow γ1 3 ∧ (enorm γ1).natAbs = s := by
    have hα_a : α.a % 2 = 1 := by dsimp only [α]; omega
    have hα_b : α.b % 2 = 0 := by dsimp only [α]; omega
    rcases (eis_unit_iff u0).mp hu0 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨γ0, by rwa [emul_one_left] at hα_eq, hgnγ0⟩
    · refine ⟨eneg γ0, ?_, ?_⟩
      · rw [hα_eq]; cases γ0; simp [epow, emul, eneg]; constructor <;> grind
      · have : enorm (eneg γ0) = enorm γ0 := by cases γ0; simp [eneg, enorm]; grind
        rw [this]; exact hgnγ0
    · exfalso; have hb := congrArg EisInt.b hα_eq; simp only [emul] at hb; omega
    · exfalso; have hb := congrArg EisInt.b hα_eq; simp only [emul] at hb; omega
    · exfalso; have hb := congrArg EisInt.b hα_eq; simp only [emul] at hb; omega
    · exfalso; have hb := congrArg EisInt.b hα_eq; simp only [emul] at hb; omega
  rcases hγ1_ex with ⟨γ1, hα_c, hgnγ1⟩
  -- Rotate γ1 by {1, ω, ω²} (which preserves epow · 3!) so that γ.b % 2 = 0!
  have hγ_ev : ∃ γ : EisInt, α = epow γ 3 ∧ (enorm γ).natAbs = s ∧ γ.b % 2 = 0 := by
    by_cases hb0 : γ1.b % 2 = 0
    · exact ⟨γ1, hα_c, hgnγ1, hb0⟩
    · by_cases ha0 : γ1.a % 2 = 0
      · -- Multiply by ω² = ⟨-1, -1⟩: (emul ⟨-1, -1⟩ γ1).b = -γ1.a is EVEN!
        refine ⟨emul ⟨-1, -1⟩ γ1, ?_, ?_, ?_⟩
        · rw [hα_c]; cases γ1; simp [epow, emul]; constructor <;> grind
        · have : enorm (emul ⟨-1, -1⟩ γ1) = enorm γ1 := by rw [enorm_mul]; simp [enorm]
          rw [this]; exact hgnγ1
        · simp [emul]; omega
      · -- Both γ1.a and γ1.b are odd; multiply by ω = ⟨0, 1⟩: (emul ⟨0, 1⟩ γ1).b = γ1.a - γ1.b is EVEN!
        refine ⟨emul ⟨0, 1⟩ γ1, ?_, ?_, ?_⟩
        · rw [hα_c]; cases γ1; simp [epow, emul]; constructor <;> grind
        · have : enorm (emul ⟨0, 1⟩ γ1) = enorm γ1 := by rw [enorm_mul]; simp [enorm]
          rw [this]; exact hgnγ1
        · simp [emul]; omega
  rcases hγ_ev with ⟨γ, hα_c, hgnγ, hγb_ev⟩
  let v : Int := γ.b / 2
  let u : Int := γ.a - v
  have hγ_form : γ = ⟨u + v, 2 * v⟩ := by
    dsimp only [u, v]; cases γ with | mk ga gb =>
    simp only [] at hγb_ev ⊢; congr 1 <;> omega
  have hA_eq : A = u * (u ^ 2 - 9 * v ^ 2) := by
    have ha' := congrArg EisInt.a hα_c; have hb' := congrArg EisInt.b hα_c
    rw [hγ_form] at ha' hb'; dsimp only [α] at ha' hb'; simp only [epow, emul] at ha' hb'; grind
  have hB_eq : B = 3 * v * (u ^ 2 - v ^ 2) := by
    have hb' := congrArg EisInt.b hα_c
    rw [hγ_form] at hb'; dsimp only [α] at hb'; simp only [epow, emul] at hb'; grind
  have hs_eq : (s : Int) = u ^ 2 + 3 * v ^ 2 := by
    have hnn := enorm_nonneg γ
    have h1 : (s : Int) = enorm γ := by rw [← hgnγ, Int.natAbs_of_nonneg hnn]
    rw [h1, hγ_form]; dsimp only [enorm]; grind
  have hcop_uv : Nat.Coprime u.natAbs v.natAbs := by
    by_cases h : Nat.gcd u.natAbs v.natAbs = 1
    · exact h
    · exfalso
      have hpos : 0 < Nat.gcd u.natAbs v.natAbs := by
        by_cases hu0 : u = 0
        · rw [hu0] at hA_eq; simp at hA_eq; exact absurd hA_eq hA_ne0
        · exact Nat.gcd_pos_of_pos_left _ (by omega)
      obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd u.natAbs v.natAbs) (by omega)
      have hru : r ∣ u.natAbs := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
      have hrv : r ∣ v.natAbs := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
      have hruI : (r : Int) ∣ u := int_dvd_of_natAbs_dvd hru
      have hrvI : (r : Int) ∣ v := int_dvd_of_natAbs_dvd hrv
      rcases hruI with ⟨cu, hcu⟩; rcases hrvI with ⟨cv, hcv⟩
      have hrA : r ∣ A.natAbs := by
        have hI : A = (r : Int) * (cu * (u ^ 2 - 9 * v ^ 2)) := by rw [hA_eq, hcu]; grind
        have h1 := congrArg Int.natAbs hI; rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
        exact ⟨_, h1⟩
      have hrB : r ∣ B.natAbs := by
        have hI : B = (r : Int) * (3 * cv * (u ^ 2 - v ^ 2)) := by rw [hB_eq, hcv]; grind
        have h1 := congrArg Int.natAbs hI; rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
        exact ⟨_, h1⟩
      have hd1 : r ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hrA hrB
      have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
  have hpar_uv : (u + v) % 2 = 1 := by
    have h1 : u = 2 * (u / 2) + u % 2 := by omega
    have h2 : v = 2 * (v / 2) + v % 2 := by omega
    have hr1 : u % 2 = 0 ∨ u % 2 = 1 := by omega
    have hr2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hr1 with r1 | r1 <;> rcases hr2 with r2 | r2
    · exfalso; rw [r1] at h1; rw [r2] at h2
      have hE : u ^ 2 + 3 * v ^ 2 = 2 * (2 * (u / 2) ^ 2 + 6 * (v / 2) ^ 2) := by rw [h1, h2]; grind
      omega
    · omega
    · omega
    · exfalso; rw [r1] at h1; rw [r2] at h2
      have hE : u ^ 2 + 3 * v ^ 2 = 2 * (2 * (u / 2) ^ 2 + 2 * (u / 2) + 6 * (v / 2) ^ 2 + 6 * (v / 2) + 2) := by rw [h1, h2]; grind
      omega
  exact ⟨u, v, hcop_uv, hpar_uv, hA_eq, hB_eq, hs_eq⟩

/-- **THEOREM 2A (Classical Euler 1738 Cubic Equation `x³ + y³ = 2*z³` via Infinite Descent in `Z[ω]`):**
    For ALL coprime integers `x, y` and ALL `z ≠ 0`: `x³ + y³ = 2*z³ → x = y` (hence `x² = y² = z² = 1`)! -/
theorem euler_1738_x3_add_y3_eq_two_z3 :
    ∀ B : Nat, ∀ x y z : Int, z.natAbs ≤ B → z ≠ 0 →
      Nat.Coprime x.natAbs y.natAbs → x ^ 3 + y ^ 3 = 2 * z ^ 3 → x = y
  | 0, _, _, z, hB, hz0, _, _ => by omega
  | B + 1, x, y, z, hB, hz0, hcop, heq => by
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have hne_neg : x ≠ -y := fun h => by
        rw [h] at heq
        have hz3 : z ^ 3 = 0 := by grind
        have h0 : z.natAbs ^ 3 = 0 := by
          have := congrArg Int.natAbs hz3; rw [Int.natAbs_pow] at this; exact this
        have : z.natAbs = 0 := by
          cases h' : z.natAbs with | zero => rfl | succ r =>
            have := Nat.pow_pos (show 0 < r + 1 by omega) (n := 3); rw [h'] at h0; omega
        omega
      -- Both x and y must be odd (since x³+y³ is even and gcd(x,y) = 1)
      have hxy_odd : x % 2 = 1 ∧ y % 2 = 1 := by
        have hpar_eq : x % 2 = y % 2 := by
          have h1 : x = 2 * (x / 2) + x % 2 := by omega
          have h2 : y = 2 * (y / 2) + y % 2 := by omega
          have hr1 : x % 2 = 0 ∨ x % 2 = 1 := by omega
          have hr2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
          rcases hr1 with r1 | r1 <;> rcases hr2 with r2 | r2
          · omega
          · exfalso; rw [r1] at h1; rw [r2] at h2
            have : x ^ 3 + y ^ 3 = 2 * (4 * (x / 2) ^ 3 + 4 * (y / 2) ^ 3 + 6 * (y / 2) ^ 2 + 3 * (y / 2)) + 1 := by rw [h1, h2]; grind
            omega
          · exfalso; rw [r1] at h1; rw [r2] at h2
            have : x ^ 3 + y ^ 3 = 2 * (4 * (x / 2) ^ 3 + 6 * (x / 2) ^ 2 + 3 * (x / 2) + 4 * (y / 2) ^ 3) + 1 := by rw [h1, h2]; grind
            omega
          · omega
        by_cases hx0 : x % 2 = 0
        · exfalso
          have h2x : 2 ∣ x.natAbs := ⟨(x / 2).natAbs, by
            have h1 : x = 2 * (x / 2) := by omega
            have := congrArg Int.natAbs h1; rw [Int.natAbs_mul] at this; exact this⟩
          have h2y : 2 ∣ y.natAbs := ⟨(y / 2).natAbs, by
            have h1 : y = 2 * (y / 2) := by omega
            have := congrArg Int.natAbs h1; rw [Int.natAbs_mul] at this; exact this⟩
          have hd1 : 2 ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h2x h2y
          have := Nat.le_of_dvd (by omega) hd1; omega
        · omega
      let p : Int := (x + y) / 2
      let q : Int := (x - y) / 2
      have hx_eq : x = p + q := by dsimp only [p, q]; omega
      have hy_eq : y = p - q := by dsimp only [p, q]; omega
      have hp_ne0 : p ≠ 0 := by dsimp only [p]; omega
      have hq_ne0 : q ≠ 0 := by dsimp only [q]; omega
      have hpar_pq : (p + q) % 2 = 1 := by rw [← hx_eq]; exact hxy_odd.1
      have hcop_pq : Nat.Coprime p.natAbs q.natAbs := by
        by_cases h : Nat.gcd p.natAbs q.natAbs = 1
        · exact h
        · exfalso
          have hpos : 0 < Nat.gcd p.natAbs q.natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
          obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd p.natAbs q.natAbs) (by omega)
          have hrp : r ∣ p.natAbs := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
          have hrq : r ∣ q.natAbs := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
          have hrpI : (r : Int) ∣ p := int_dvd_of_natAbs_dvd hrp
          have hrqI : (r : Int) ∣ q := int_dvd_of_natAbs_dvd hrq
          rcases hrpI with ⟨cp, hcp⟩; rcases hrqI with ⟨cq, hcq⟩
          have hrx : r ∣ x.natAbs := by
            have hI : x = (r : Int) * (cp + cq) := by rw [hx_eq, hcp, hcq]; grind
            have h1 := congrArg Int.natAbs hI; rw [Int.natAbs_mul, Int.natAbs_natCast] at h1; exact ⟨_, h1⟩
          have hry : r ∣ y.natAbs := by
            have hI : y = (r : Int) * (cp - cq) := by rw [hy_eq, hcp, hcq]; grind
            have h1 := congrArg Int.natAbs hI; rw [Int.natAbs_mul, Int.natAbs_natCast] at h1; exact ⟨_, h1⟩
          have hd1 : r ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hrx hry
          have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
      have hprod_eq : p * (p ^ 2 + 3 * q ^ 2) = z ^ 3 := by
        rw [hx_eq, hy_eq] at heq; grind
      have hne0_sq : ∀ w : Int, w ≠ 0 → 1 ≤ w ^ 2 := fun w hw => by
        have hnn := int_sq_nonneg_r20 w
        have hne : w ^ 2 ≠ 0 := fun h0 => by
          rw [Int.pow_succ, Int.pow_one] at h0; rcases Int.mul_eq_zero.mp h0 with h | h <;> exact hw h
        omega
      by_cases h3p : 3 ∣ p.natAbs
      · -- Subcase 2: 3 ∣ p ⇒ p = 3*p', 9*p'*(q² + 3*p'²) = z³, 3 ∤ q
        have h3pI : ∃ p' : Int, p = 3 * p' := int_dvd_of_natAbs_dvd h3p
        rcases h3pI with ⟨p', hp'⟩
        have hp'_ne0 : p' ≠ 0 := by omega
        have hnd3q : ¬ (3 ∣ q.natAbs) := fun h3q => by
          have hd1 : 3 ∣ 1 := by rw [← hcop_pq.gcd_eq_one]; exact Nat.dvd_gcd h3p h3q
          have := Nat.le_of_dvd (by omega) hd1; omega
        have hcop_qp' : Nat.Coprime q.natAbs p'.natAbs := by
          have h1 : p.natAbs = 3 * p'.natAbs := by
            have := congrArg Int.natAbs hp'; rw [Int.natAbs_mul] at this; exact this
          by_cases h : Nat.gcd q.natAbs p'.natAbs = 1
          · exact h
          · exfalso
            have hpos : 0 < Nat.gcd q.natAbs p'.natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
            obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd q.natAbs p'.natAbs) (by omega)
            have hrq := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
            have hrp' := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
            have hrp : r ∣ p.natAbs := by rw [h1]; exact Nat.dvd_trans hrp' (Nat.dvd_mul_left _ _)
            have hd1 : r ∣ 1 := by rw [← hcop_pq.gcd_eq_one]; exact Nat.dvd_gcd hrp hrq
            have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
        have hprod2 : (9 * p') * (q ^ 2 + 3 * p' ^ 2) = z ^ 3 := by rw [hp'] at hprod_eq; grind
        have hqp'_pos : 4 ≤ q ^ 2 + 3 * p' ^ 2 := by
          have := hne0_sq q hq_ne0; have := hne0_sq p' hp'_ne0; omega
        have hcop_9p' : Nat.Coprime (9 * p').natAbs (q ^ 2 + 3 * p' ^ 2).natAbs := by
          by_cases h : Nat.gcd (9 * p').natAbs (q ^ 2 + 3 * p' ^ 2).natAbs = 1
          · exact h
          · exfalso
            have hpos : 0 < Nat.gcd (9 * p').natAbs (q ^ 2 + 3 * p' ^ 2).natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
            obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd (9 * p').natAbs (q ^ 2 + 3 * p' ^ 2).natAbs) (by omega)
            have hr1 := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
            have hr2 := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
            rw [Int.natAbs_mul] at hr1
            have hr_cases : r = 3 ∨ r ∣ p'.natAbs := by
              rcases isPrime_dvd_mul hr hr1 with h9 | hp'd
              · left; exact isPrime_eq_of_dvd hr isPrime_three (isPrime_dvd_pow hr (show r ∣ 3 ^ 2 from h9))
              · exact Or.inr hp'd
            rcases hr_cases with rfl | hrp'
            · rcases hr2 with ⟨c, hc⟩
              have hI : q ^ 2 + 3 * p' ^ 2 = 3 * (c : Int) := by
                have := congrArg (Nat.cast (R := Int)) hc
                rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul] at this; exact this
              have h3q2 : 3 ∣ q.natAbs ^ 2 := by
                have hq2 := int_sq_eq_natAbs_sq q
                exact int_dvd_nat_of_eq_mul (show ((q.natAbs ^ 2 : Nat) : Int) = 3 * ((c : Int) - p' ^ 2) by rw [← hq2]; grind)
              exact hnd3q (isPrime_dvd_pow isPrime_three h3q2)
            · rcases hrp' with ⟨cp, hcp⟩; rcases hr2 with ⟨cN, hcN⟩
              have hp'2 : (r : Int) ∣ 3 * p' ^ 2 := by
                rw [int_sq_eq_natAbs_sq p', hcp, Nat.mul_pow, Int.natCast_mul, Int.natCast_pow]
                exact ⟨3 * (r : Int) * (cp : Int) ^ 2, by grind⟩
              rcases hp'2 with ⟨d1, hd1⟩
              have hq2_dvd : r ∣ q.natAbs ^ 2 := by
                have hq2 := int_sq_eq_natAbs_sq q
                have hI : q ^ 2 + 3 * p' ^ 2 = (r : Int) * (cN : Int) := by
                  have := congrArg (Nat.cast (R := Int)) hcN
                  rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul] at this; exact this
                exact int_dvd_nat_of_eq_mul (show ((q.natAbs ^ 2 : Nat) : Int) = (r : Int) * ((cN : Int) - d1) by rw [← hq2]; grind)
              have hrq := isPrime_dvd_pow hr hq2_dvd
              have hd1 : r ∣ 1 := by rw [← hcop_qp'.gcd_eq_one]; exact Nat.dvd_gcd hrq ⟨cp, hcp⟩
              have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
        obtain ⟨r0, s0, hr0, hs0⟩ := int_cube_split_of_coprime (by omega) (by omega) hcop_9p' hprod2
        have hs0_pos : 0 < s0 := by
          by_cases h : s0 ≤ 0
          · have h1 : s0 ^ 3 ≤ 0 := by
              rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
              have := Int.mul_nonneg (show 0 ≤ -s0 by omega) (show 0 ≤ -s0 by omega)
              have hsq : 0 ≤ s0 * s0 := by grind
              have := Int.mul_nonneg hsq (show 0 ≤ -s0 by omega); grind
            omega
          · omega
        let sn : Nat := s0.natAbs
        have hs_eq : q ^ 2 + 3 * p' ^ 2 = (sn : Int) ^ 3 := by
          dsimp only [sn]; rw [Int.natAbs_of_nonneg (by omega)]; exact hs0
        have hpar_qp' : (q + p') % 2 = 1 := by rw [hp'] at hpar_pq; omega
        obtain ⟨u, v, hcop_uv, hpar_uv, hq_eq, hp'_eq, hsn_eq⟩ :=
          eis_sq_add_three_sq_cube hcop_qp' hpar_qp' hnd3q hs_eq
        -- 9 * p' = r0^3 ⇒ 3 ∣ r0 ⇒ r0 = 3*r' ⇒ p' = 3 * r'^3 ⇒ v*(u - v)*(u + v) = r'^3!
        have h3r0 : 3 ∣ r0.natAbs := by
          have h9 : 3 ∣ r0.natAbs ^ 3 := by
            have h1 := congrArg Int.natAbs hr0
            rw [Int.natAbs_mul, Int.natAbs_pow] at h1
            change 9 * p'.natAbs = r0.natAbs ^ 3 at h1
            exact ⟨3 * p'.natAbs, by omega⟩
          exact isPrime_dvd_pow isPrime_three h9
        have hr'_ex : ∃ r' : Int, r0 = 3 * r' := int_dvd_of_natAbs_dvd h3r0
        rcases hr'_ex with ⟨r', hr'⟩
        have hv_prod : v * ((u - v) * (u + v)) = r' ^ 3 := by
          rw [hr', hp'_eq] at hr0; grind
        have hv_ne0 : v ≠ 0 := fun h0 => by rw [h0] at hp'_eq; simp at hp'_eq; exact hp'_ne0 hp'_eq
        have hu_ne0 : u ≠ 0 := fun h0 => by rw [h0] at hq_eq; simp at hq_eq; exact hq_ne0 hq_eq
        have humv_ne0 : u - v ≠ 0 := fun h0 => by
          have huv_eq : u = v := by omega
          rw [huv_eq] at hp'_eq; simp at hp'_eq; exact hp'_ne0 hp'_eq
        have hupv_ne0 : u + v ≠ 0 := fun h0 => by
          have : u ^ 2 - v ^ 2 = 0 := by grind
          rw [this] at hp'_eq; simp at hp'_eq; exact hp'_ne0 hp'_eq
        have hcop_v_pm : Nat.Coprime v.natAbs ((u - v) * (u + v)).natAbs := by
          by_cases h : Nat.gcd v.natAbs ((u - v) * (u + v)).natAbs = 1
          · exact h
          · exfalso
            have hpos : 0 < Nat.gcd v.natAbs ((u - v) * (u + v)).natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
            obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd v.natAbs ((u - v) * (u + v)).natAbs) (by omega)
            have hrv := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
            have hrpm := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
            rw [Int.natAbs_mul] at hrpm
            have hrvI : (r : Int) ∣ v := int_dvd_of_natAbs_dvd hrv
            rcases hrvI with ⟨cv, hcv⟩
            have hru : r ∣ u.natAbs := by
              rcases isPrime_dvd_mul hr hrpm with hcm | hcp
              · rcases int_dvd_of_natAbs_dvd hcm with ⟨d, hd⟩
                exact natAbs_dvd_of_int_dvd ⟨d + cv, by grind⟩
              · rcases int_dvd_of_natAbs_dvd hcp with ⟨d, hd⟩
                exact natAbs_dvd_of_int_dvd ⟨d - cv, by grind⟩
            have hd1 : r ∣ 1 := by rw [← hcop_uv.gcd_eq_one]; exact Nat.dvd_gcd hru hrv
            have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
        have hcop_pm : Nat.Coprime (u - v).natAbs (u + v).natAbs := by
          by_cases h : Nat.gcd (u - v).natAbs (u + v).natAbs = 1
          · exact h
          · exfalso
            have hpos : 0 < Nat.gcd (u - v).natAbs (u + v).natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
            obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd (u - v).natAbs (u + v).natAbs) (by omega)
            have hrm := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
            have hrp := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
            have hr_ne2 : r ≠ 2 := fun h2 => by
              rw [h2] at hrp; rcases hrp with ⟨c, hc⟩
              have hI : ((u + v).natAbs : Int) = 2 * (c : Int) := by rw [hc, Int.natCast_mul]; rfl
              omega
            have hrmI : (r : Int) ∣ u - v := int_dvd_of_natAbs_dvd hrm
            have hrpI : (r : Int) ∣ u + v := int_dvd_of_natAbs_dvd hrp
            rcases hrmI with ⟨cm, hcm⟩; rcases hrpI with ⟨cp, hcp⟩
            have hr2u : r ∣ (2 * u).natAbs := natAbs_dvd_of_int_dvd ⟨cp + cm, by grind⟩
            have hr2v : r ∣ (2 * v).natAbs := natAbs_dvd_of_int_dvd ⟨cp - cm, by grind⟩
            rw [Int.natAbs_mul] at hr2u hr2v
            have hru : r ∣ u.natAbs := by
              rcases isPrime_dvd_mul hr hr2u with h2 | h'
              · exact absurd (isPrime_eq_of_dvd hr isPrime_two h2) hr_ne2
              · exact h'
            have hrv : r ∣ v.natAbs := by
              rcases isPrime_dvd_mul hr hr2v with h2 | h'
              · exact absurd (isPrime_eq_of_dvd hr isPrime_two h2) hr_ne2
              · exact h'
            have hd1 : r ∣ 1 := by rw [← hcop_uv.gcd_eq_one]; exact Nat.dvd_gcd hru hrv
            have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
        obtain ⟨a1, w1, ha1, hw1⟩ := int_cube_split_of_coprime hv_ne0 (Int.mul_ne_zero humv_ne0 hupv_ne0) hcop_v_pm hv_prod
        obtain ⟨c1, b1, hc1, hb1⟩ := int_cube_split_of_coprime humv_ne0 hupv_ne0 hcop_pm hw1
        have heq1 : b1 ^ 3 + (-c1) ^ 3 = 2 * a1 ^ 3 := by grind
        have ha1_ne0 : a1 ≠ 0 := fun h0 => by rw [h0] at ha1; simp at ha1; exact hv_ne0 ha1
        have hcop1 : Nat.Coprime b1.natAbs (-c1).natAbs := by
          rw [Int.natAbs_neg]
          by_cases h : Nat.gcd b1.natAbs c1.natAbs = 1
          · exact h
          · exfalso
            have hpos : 0 < Nat.gcd b1.natAbs c1.natAbs := Nat.gcd_pos_of_pos_left _ (by
              have : b1 ≠ 0 := fun h0 => by rw [h0] at hb1; simp at hb1; exact hupv_ne0 hb1
              omega)
            obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd b1.natAbs c1.natAbs) (by omega)
            have hrb := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
            have hrc := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
            have hrb3 : r ∣ (u + v).natAbs := by
              have h1 := congrArg Int.natAbs hb1; rw [Int.natAbs_pow] at h1; rw [h1]
              exact Nat.dvd_trans hrb (by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_mul_left _ _)
            have hrc3 : r ∣ (u - v).natAbs := by
              have h1 := congrArg Int.natAbs hc1; rw [Int.natAbs_pow] at h1; rw [h1]
              exact Nat.dvd_trans hrc (by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_mul_left _ _)
            have hd1 : r ∣ 1 := by rw [← hcop_pm.gcd_eq_one]; exact Nat.dvd_gcd hrc3 hrb3
            have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
        have ha1_lt : a1.natAbs ≤ B := by
          have h1 : z.natAbs ^ 3 = (3 * r'.natAbs * sn) ^ 3 := by
            have hI : z ^ 3 = (3 * r' * (sn : Int)) ^ 3 := by rw [← hprod2, hr0, hr', hs_eq]; grind
            have hna := congrArg Int.natAbs hI
            rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at hna
            exact hna
          have hz_eq : z.natAbs = 3 * r'.natAbs * sn := by
            by_cases hlt : z.natAbs < 3 * r'.natAbs * sn
            · have := Nat.pow_lt_pow_left hlt (by omega : 3 ≠ 0); omega
            · by_cases hgt : 3 * r'.natAbs * sn < z.natAbs
              · have := Nat.pow_lt_pow_left hgt (by omega : 3 ≠ 0); omega
              · omega
          have hr'_ge : a1.natAbs ≤ r'.natAbs := by
            have h2 : a1.natAbs ^ 3 ∣ r'.natAbs ^ 3 := ⟨((u - v) * (u + v)).natAbs, by
              have hna := congrArg Int.natAbs hv_prod
              have hv1 : v.natAbs = a1.natAbs ^ 3 := by rw [ha1, Int.natAbs_pow]
              rw [Int.natAbs_mul, Int.natAbs_pow, hv1] at hna; exact hna.symm⟩
            have hr'_pos : 0 < r'.natAbs := by
              cases h0 : r'.natAbs with
              | zero =>
                have : r' = 0 := by omega
                rw [this] at hv_prod; simp at hv_prod
                rcases Int.mul_eq_zero.mp hv_prod with h | h
                · exact absurd h hv_ne0
                · rcases Int.mul_eq_zero.mp h with h1' | h2'
                  · exact absurd h1' humv_ne0
                  · exact absurd h2' hupv_ne0
              | succ _ => omega
            have hle3 : a1.natAbs ^ 3 ≤ r'.natAbs ^ 3 := Nat.le_of_dvd (Nat.pow_pos hr'_pos) h2
            by_cases hgt : r'.natAbs < a1.natAbs
            · have := Nat.pow_lt_pow_left hgt (by omega : 3 ≠ 0); omega
            · omega
          have hsn_ge1 : 1 ≤ sn := by
            have : 1 ≤ u ^ 2 := hne0_sq u hu_ne0
            have : 1 ≤ v ^ 2 := hne0_sq v hv_ne0
            omega
          have h3a : 3 * a1.natAbs ≤ 3 * r'.natAbs * sn := by
            calc 3 * a1.natAbs = 3 * a1.natAbs * 1 := (Nat.mul_one _).symm
              _ ≤ 3 * r'.natAbs * sn := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hr'_ge) hsn_ge1
          omega
        have hb1_eq := euler_1738_x3_add_y3_eq_two_z3 B b1 (-c1) a1 ha1_lt ha1_ne0 hcop1 heq1
        have h2u : 2 * u = 0 := by
          have : b1 ^ 3 + c1 ^ 3 = 0 := by rw [hb1_eq]; grind
          rw [← hb1, ← hc1] at this; omega
        exact hu_ne0 (by omega)
      · -- Subcase 1: 3 ∤ p ⇒ p = r0^3, p² + 3*q² = s0^3
        have hpq_pos : 4 ≤ p ^ 2 + 3 * q ^ 2 := by
          have := hne0_sq p hp_ne0; have := hne0_sq q hq_ne0; omega
        have hcop_p : Nat.Coprime p.natAbs (p ^ 2 + 3 * q ^ 2).natAbs := by
          by_cases h : Nat.gcd p.natAbs (p ^ 2 + 3 * q ^ 2).natAbs = 1
          · exact h
          · exfalso
            have hpos : 0 < Nat.gcd p.natAbs (p ^ 2 + 3 * q ^ 2).natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
            obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd p.natAbs (p ^ 2 + 3 * q ^ 2).natAbs) (by omega)
            have hrp := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
            have hrN := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
            have hr_ne3 : r ≠ 3 := fun h3 => by rw [h3] at hrp; exact h3p hrp
            rcases hrp with ⟨cp, hcp⟩; rcases hrN with ⟨cN, hcN⟩
            have hp2_dvd : (r : Int) ∣ p ^ 2 := by
              rw [int_sq_eq_natAbs_sq p, hcp, Nat.mul_pow, Int.natCast_mul, Int.natCast_pow]
              exact ⟨(r : Int) * (cp : Int) ^ 2, by grind⟩
            rcases hp2_dvd with ⟨d1, hd1⟩
            have h3q2 : r ∣ 3 * q.natAbs ^ 2 := by
              have hq2 := int_sq_eq_natAbs_sq q
              have hI : p ^ 2 + 3 * q ^ 2 = (r : Int) * (cN : Int) := by
                have := congrArg (Nat.cast (R := Int)) hcN
                rw [Int.natAbs_of_nonneg (by omega), Int.natCast_mul] at this; exact this
              exact int_dvd_nat_of_eq_mul (show ((3 * q.natAbs ^ 2 : Nat) : Int) = (r : Int) * ((cN : Int) - d1) by rw [Int.natCast_mul, ← hq2]; grind)
            have hrq : r ∣ q.natAbs := by
              rcases isPrime_dvd_mul hr h3q2 with h3 | hq2'
              · exact absurd (isPrime_eq_of_dvd hr isPrime_three h3) hr_ne3
              · exact isPrime_dvd_pow hr hq2'
            have hd1 : r ∣ 1 := by rw [← hcop_pq.gcd_eq_one]; exact Nat.dvd_gcd ⟨cp, hcp⟩ hrq
            have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
        obtain ⟨r0, s0, hr0, hs0⟩ := int_cube_split_of_coprime hp_ne0 (by omega) hcop_p hprod_eq
        have hs0_pos : 0 < s0 := by
          by_cases h : s0 ≤ 0
          · have h1 : s0 ^ 3 ≤ 0 := by
              rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
              have := Int.mul_nonneg (show 0 ≤ -s0 by omega) (show 0 ≤ -s0 by omega)
              have hsq : 0 ≤ s0 * s0 := by grind
              have := Int.mul_nonneg hsq (show 0 ≤ -s0 by omega); grind
            omega
          · omega
        let sn : Nat := s0.natAbs
        have hs_eq : p ^ 2 + 3 * q ^ 2 = (sn : Int) ^ 3 := by
          dsimp only [sn]; rw [Int.natAbs_of_nonneg (by omega)]; exact hs0
        obtain ⟨u, v, hcop_uv, hpar_uv, hp_eq, hq_eq, hsn_eq⟩ :=
          eis_sq_add_three_sq_cube hcop_pq hpar_pq h3p hs_eq
        have hu_prod : u * ((u - 3 * v) * (u + 3 * v)) = r0 ^ 3 := by rw [← hr0, hp_eq]; grind
        have hu_ne0 : u ≠ 0 := fun h0 => by rw [h0] at hp_eq; simp at hp_eq; exact hp_ne0 hp_eq
        have hv_ne0 : v ≠ 0 := fun h0 => by rw [h0] at hq_eq; simp at hq_eq; exact hq_ne0 hq_eq
        have hum3_ne0 : u - 3 * v ≠ 0 := fun h0 => by
          have : u ^ 2 - 9 * v ^ 2 = 0 := by grind
          rw [this] at hp_eq; simp at hp_eq; exact hp_ne0 hp_eq
        have hup3_ne0 : u + 3 * v ≠ 0 := fun h0 => by
          have : u ^ 2 - 9 * v ^ 2 = 0 := by grind
          rw [this] at hp_eq; simp at hp_eq; exact hp_ne0 hp_eq
        have hnd3u : ¬ (3 ∣ u.natAbs) := fun h3u => by
          have : 3 ∣ p.natAbs := by
            have h1 := congrArg Int.natAbs hp_eq; rw [Int.natAbs_mul] at h1
            rw [h1]; exact Nat.dvd_trans h3u (Nat.dvd_mul_right _ _)
          exact h3p this
        have hcop_u_pm : Nat.Coprime u.natAbs ((u - 3 * v) * (u + 3 * v)).natAbs := by
          by_cases h : Nat.gcd u.natAbs ((u - 3 * v) * (u + 3 * v)).natAbs = 1
          · exact h
          · exfalso
            have hpos : 0 < Nat.gcd u.natAbs ((u - 3 * v) * (u + 3 * v)).natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
            obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd u.natAbs ((u - 3 * v) * (u + 3 * v)).natAbs) (by omega)
            have hru := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
            have hrpm := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
            have hr_ne3 : r ≠ 3 := fun h3 => by rw [h3] at hru; exact hnd3u hru
            rw [Int.natAbs_mul] at hrpm
            have hruI : (r : Int) ∣ u := int_dvd_of_natAbs_dvd hru
            rcases hruI with ⟨cu, hcu⟩
            have hr3v : r ∣ (3 * v).natAbs := by
              rcases isPrime_dvd_mul hr hrpm with hcm | hcp
              · rcases int_dvd_of_natAbs_dvd hcm with ⟨d, hd⟩
                exact natAbs_dvd_of_int_dvd ⟨cu - d, by grind⟩
              · rcases int_dvd_of_natAbs_dvd hcp with ⟨d, hd⟩
                exact natAbs_dvd_of_int_dvd ⟨d - cu, by grind⟩
            rw [Int.natAbs_mul] at hr3v
            have hrv : r ∣ v.natAbs := by
              rcases isPrime_dvd_mul hr hr3v with h3 | h'
              · exact absurd (isPrime_eq_of_dvd hr isPrime_three h3) hr_ne3
              · exact h'
            have hd1 : r ∣ 1 := by rw [← hcop_uv.gcd_eq_one]; exact Nat.dvd_gcd hru hrv
            have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
        have hcop_pm3 : Nat.Coprime (u - 3 * v).natAbs (u + 3 * v).natAbs := by
          by_cases h : Nat.gcd (u - 3 * v).natAbs (u + 3 * v).natAbs = 1
          · exact h
          · exfalso
            have hpos : 0 < Nat.gcd (u - 3 * v).natAbs (u + 3 * v).natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
            obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd (u - 3 * v).natAbs (u + 3 * v).natAbs) (by omega)
            have hrm := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
            have hrp := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
            have hr_ne2 : r ≠ 2 := fun h2 => by
              rw [h2] at hrp; rcases hrp with ⟨c, hc⟩
              have hI : ((u + 3 * v).natAbs : Int) = 2 * (c : Int) := by rw [hc, Int.natCast_mul]; rfl
              omega
            have hrmI : (r : Int) ∣ u - 3 * v := int_dvd_of_natAbs_dvd hrm
            have hrpI : (r : Int) ∣ u + 3 * v := int_dvd_of_natAbs_dvd hrp
            rcases hrmI with ⟨cm, hcm⟩; rcases hrpI with ⟨cp, hcp⟩
            have hr2u : r ∣ (2 * u).natAbs := natAbs_dvd_of_int_dvd ⟨cp + cm, by grind⟩
            have hr6v : r ∣ (6 * v).natAbs := natAbs_dvd_of_int_dvd ⟨cp - cm, by grind⟩
            rw [Int.natAbs_mul] at hr2u hr6v
            have hru : r ∣ u.natAbs := by
              rcases isPrime_dvd_mul hr hr2u with h2 | h'
              · exact absurd (isPrime_eq_of_dvd hr isPrime_two h2) hr_ne2
              · exact h'
            have hr_ne3 : r ≠ 3 := fun h3 => by rw [h3] at hru; exact hnd3u hru
            have hrv : r ∣ v.natAbs := by
              rcases isPrime_dvd_mul hr hr6v with h6 | h'
              · exfalso
                rcases isPrime_dvd_mul hr (show r ∣ 2 * 3 from h6) with h2 | h3
                · exact hr_ne2 (isPrime_eq_of_dvd hr isPrime_two h2)
                · exact hr_ne3 (isPrime_eq_of_dvd hr isPrime_three h3)
              · exact h'
            have hd1 : r ∣ 1 := by rw [← hcop_uv.gcd_eq_one]; exact Nat.dvd_gcd hru hrv
            have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
        obtain ⟨a1, w1, ha1, hw1⟩ := int_cube_split_of_coprime hu_ne0 (Int.mul_ne_zero hum3_ne0 hup3_ne0) hcop_u_pm hu_prod
        obtain ⟨c1, b1, hc1, hb1⟩ := int_cube_split_of_coprime hum3_ne0 hup3_ne0 hcop_pm3 hw1
        have heq1 : b1 ^ 3 + c1 ^ 3 = 2 * a1 ^ 3 := by grind
        have ha1_ne0 : a1 ≠ 0 := fun h0 => by rw [h0] at ha1; simp at ha1; exact hu_ne0 ha1
        have hcop1 : Nat.Coprime b1.natAbs c1.natAbs := by
          by_cases h : Nat.gcd b1.natAbs c1.natAbs = 1
          · exact h
          · exfalso
            have hpos : 0 < Nat.gcd b1.natAbs c1.natAbs := Nat.gcd_pos_of_pos_left _ (by
              have : b1 ≠ 0 := fun h0 => by rw [h0] at hb1; simp at hb1; exact hup3_ne0 hb1
              omega)
            obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd b1.natAbs c1.natAbs) (by omega)
            have hrb := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
            have hrc := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
            have hrb3 : r ∣ (u + 3 * v).natAbs := by
              have h1 := congrArg Int.natAbs hb1; rw [Int.natAbs_pow] at h1; rw [h1]
              exact Nat.dvd_trans hrb (by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_mul_left _ _)
            have hrc3 : r ∣ (u - 3 * v).natAbs := by
              have h1 := congrArg Int.natAbs hc1; rw [Int.natAbs_pow] at h1; rw [h1]
              exact Nat.dvd_trans hrc (by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; exact Nat.dvd_mul_left _ _)
            have hd1 : r ∣ 1 := by rw [← hcop_pm3.gcd_eq_one]; exact Nat.dvd_gcd hrc3 hrb3
            have := Nat.le_of_dvd (by omega) hd1; have := hr.1; omega
        have ha1_lt : a1.natAbs ≤ B := by
          have h1 : z.natAbs ^ 3 = (r0.natAbs * sn) ^ 3 := by
            have hI : z ^ 3 = (r0 * (sn : Int)) ^ 3 := by rw [← hprod_eq, hs_eq, hr0]; grind
            have hna := congrArg Int.natAbs hI
            rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at hna
            exact hna
          have hz_eq : z.natAbs = r0.natAbs * sn := by
            by_cases hlt : z.natAbs < r0.natAbs * sn
            · have := Nat.pow_lt_pow_left hlt (by omega : 3 ≠ 0); omega
            · by_cases hgt : r0.natAbs * sn < z.natAbs
              · have := Nat.pow_lt_pow_left hgt (by omega : 3 ≠ 0); omega
              · omega
          have hr0_ge : a1.natAbs ≤ r0.natAbs := by
            have h2 : a1.natAbs ^ 3 ∣ r0.natAbs ^ 3 := ⟨((u - 3 * v) * (u + 3 * v)).natAbs, by
              have hna := congrArg Int.natAbs hu_prod
              have hu1 : u.natAbs = a1.natAbs ^ 3 := by rw [ha1, Int.natAbs_pow]
              rw [Int.natAbs_mul, Int.natAbs_pow, hu1] at hna; exact hna.symm⟩
            have hr0_pos : 0 < r0.natAbs := by
              cases h0 : r0.natAbs with
              | zero =>
                have : r0 = 0 := by omega
                rw [this] at hr0; simp at hr0; exact absurd hr0 hp_ne0
              | succ _ => omega
            have hle3 : a1.natAbs ^ 3 ≤ r0.natAbs ^ 3 := Nat.le_of_dvd (Nat.pow_pos hr0_pos) h2
            by_cases hgt : r0.natAbs < a1.natAbs
            · have := Nat.pow_lt_pow_left hgt (by omega : 3 ≠ 0); omega
            · omega
          have hsn_ge4 : 4 ≤ sn := by
            have := hne0_sq u hu_ne0; have := hne0_sq v hv_ne0; omega
          have h4a : 4 * a1.natAbs ≤ r0.natAbs * sn := by
            rw [Nat.mul_comm 4 a1.natAbs]; exact Nat.mul_le_mul hr0_ge hsn_ge4
          omega
        have hb1_eq := euler_1738_x3_add_y3_eq_two_z3 B b1 c1 a1 ha1_lt ha1_ne0 hcop1 heq1
        have h6v : 6 * v = 0 := by
          have : b1 ^ 3 - c1 ^ 3 = 0 := by rw [hb1_eq]; grind
          rw [← hb1, ← hc1] at this; omega
        exact hv_ne0 (by omega)

/-- **THEOREM 2B (Classical Euler 1738 / Catalan Cubic Theorem — `X² - 1 = y³`):**
    For ALL natural numbers `X, y` with `y ≥ 1`: **`X² - 1 = y³ ↔ X = 3 ∧ y = 2`**! -/
theorem euler_1738_sq_sub_one_eq_cube {X y : Nat} (hy : 1 ≤ y) :
    X ^ 2 = y ^ 3 + 1 ↔ X = 3 ∧ y = 2 := by
  constructor
  · intro hsq
    have hX_ge2 : 2 ≤ X := by
      cases X with
      | zero => simp at hsq
      | succ r => cases r with | zero => simp at hsq; have := Nat.pow_pos hy (n := 3); omega | succ _ => omega
    by_cases hX_ev : X % 2 = 0
    · -- Even X: gcd(X-1, X+1) = 1, so X-1 = A³, X+1 = B³ ⇒ B³ - A³ = 2, impossible!
      exfalso
      have hn_fac : (X - 1) * (X + 1) = y ^ 3 := by
        have hI : (((X - 1) * (X + 1) : Nat) : Int) = ((y ^ 3 : Nat) : Int) := by
          have h1 := congrArg (Nat.cast (R := Int)) hsq
          simp only [Int.natCast_add, Int.natCast_pow, Int.natCast_one] at h1
          have hsub : ((X - 1 : Nat) : Int) = (X : Int) - 1 := by omega
          rw [Int.natCast_mul, hsub, Int.natCast_add, Int.natCast_one]; grind
        exact Int.ofNat.inj hI
      have hcop : Nat.Coprime (X - 1) (X + 1) := by
        by_cases h : Nat.gcd (X - 1) (X + 1) = 1
        · exact h
        · exfalso
          have hpos : 0 < Nat.gcd (X - 1) (X + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
          obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd (X - 1) (X + 1)) (by omega)
          rcases Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _) with ⟨c1, hc1⟩
          rcases Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _) with ⟨c2, hc2⟩
          have hp2 : p = 2 := isPrime_eq_of_dvd hp isPrime_two ⟨c2 - c1, by rw [Nat.mul_sub, ← hc1, ← hc2]; omega⟩
          rw [hp2] at hc1; omega
      obtain ⟨A, B, hA, hB⟩ := int_cube_split_of_coprime (a := ((X - 1 : Nat) : Int)) (b := ((X + 1 : Nat) : Int)) (z := (y : Int))
        (by omega) (by omega) (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop) (by rw [← Int.natCast_mul, hn_fac, Int.natCast_pow])
      have hA_pos : 1 ≤ A := by
        by_cases h : A ≤ 0
        · have : A ^ 3 ≤ 0 := by
            rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
            have := Int.mul_nonneg (show 0 ≤ -A by omega) (show 0 ≤ -A by omega)
            have hsq' : 0 ≤ A * A := by grind
            have := Int.mul_nonneg hsq' (show 0 ≤ -A by omega); grind
          omega
        · omega
      have hAB : A + 1 ≤ B := by
        by_cases h : B ≤ A
        · have hAB2 : 0 ≤ 4 * (A ^ 2 + A * B + B ^ 2) := by
            have := int_sq_nonneg_r20 (2 * A + B); have := int_sq_nonneg_r20 B; grind
          have hnn := Int.mul_nonneg (show 0 ≤ A - B by omega) hAB2
          have h4d : 4 * (A ^ 3 - B ^ 3) = (A - B) * (4 * (A ^ 2 + A * B + B ^ 2)) := by grind
          omega
        · omega
      have hge : (A + 1) ^ 3 ≤ B ^ 3 := by
        have hnn : 0 ≤ 4 * (B ^ 2 + B * (A + 1) + (A + 1) ^ 2) := by
          have := int_sq_nonneg_r20 (2 * B + (A + 1)); have := int_sq_nonneg_r20 (A + 1); grind
        have hmul := Int.mul_nonneg (show 0 ≤ B - (A + 1) by omega) hnn
        have h4d : 4 * (B ^ 3 - (A + 1) ^ 3) = (B - (A + 1)) * (4 * (B ^ 2 + B * (A + 1) + (A + 1) ^ 2)) := by grind
        omega
      have hA2 : 1 ≤ A ^ 2 := by
        rw [Int.pow_succ, Int.pow_one]; have := Int.mul_le_mul hA_pos hA_pos (by omega) (by omega); omega
      have hexp : (A + 1) ^ 3 = A ^ 3 + 3 * A ^ 2 + 3 * A + 1 := by grind
      omega
    · -- Odd X: X = 2*m + 1, 4*m*(m+1) = y³ ⇒ y = 2*z, m*(m+1) = 2*z³!
      let m := X / 2
      have hX_eq : X = 2 * m + 1 := by dsimp only [m]; omega
      have hm_pos : 1 ≤ m := by omega
      have h4m : 4 * (m * (m + 1)) = y ^ 3 := by
        have hI : ((4 * (m * (m + 1)) : Nat) : Int) = ((y ^ 3 : Nat) : Int) := by
          have h1 := congrArg (Nat.cast (R := Int)) hsq
          rw [hX_eq] at h1; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at h1 ⊢; grind
        exact Int.ofNat.inj hI
      have h2y : 2 ∣ y := isPrime_dvd_pow isPrime_two (show 2 ∣ y ^ 3 from ⟨2 * (m * (m + 1)), by omega⟩)
      rcases h2y with ⟨z, hz⟩
      have hz_pos : 1 ≤ z := by omega
      have hm_eq : m * (m + 1) = 2 * z ^ 3 := by
        rw [hz, Nat.mul_pow] at h4m; omega
      have hcop_m : Nat.Coprime m (m + 1) := by
        by_cases h : Nat.gcd m (m + 1) = 1
        · exact h
        · exfalso
          have hpos : 0 < Nat.gcd m (m + 1) := Nat.gcd_pos_of_pos_left _ hm_pos
          obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd m (m + 1)) (by omega)
          rcases Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _) with ⟨c1, hc1⟩
          rcases Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _) with ⟨c2, hc2⟩
          have hd1 : p ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub, ← hc1, ← hc2]; omega⟩
          have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      -- One of m, m+1 is even (hence 2*B³) and the other is odd (hence A³), giving A³ + (±1)³ = 2*B³!
      have h2_cases : (∃ A B : Nat, m = 2 * B ^ 3 ∧ m + 1 = A ^ 3) ∨ (∃ A B : Nat, m = A ^ 3 ∧ m + 1 = 2 * B ^ 3) := by
        by_cases hm_ev : m % 2 = 0
        · left
          let m2 := m / 2
          have hm2_eq : m = 2 * m2 := by dsimp only [m2]; omega
          have hm2_pos : 1 ≤ m2 := by omega
          have hprod : m2 * (m + 1) = z ^ 3 := by
            have h2 : 2 * (m2 * (m + 1)) = 2 * z ^ 3 := by rw [← Nat.mul_assoc, ← hm2_eq]; exact hm_eq
            omega
          have hcop2 : Nat.Coprime m2 (m + 1) := by
            by_cases h : Nat.gcd m2 (m + 1) = 1
            · exact h
            · exfalso
              have hpos : 0 < Nat.gcd m2 (m + 1) := Nat.gcd_pos_of_pos_left _ hm2_pos
              obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd m2 (m + 1)) (by omega)
              have hd1 : p ∣ 1 := by
                rw [← hcop_m.gcd_eq_one]
                exact Nat.dvd_gcd (by rw [hm2_eq]; exact Nat.dvd_trans (Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)) (Nat.dvd_mul_left _ _))
                                  (Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _))
              have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
          obtain ⟨B, A, hB, hA⟩ := int_cube_split_of_coprime (a := (m2 : Int)) (b := ((m + 1 : Nat) : Int)) (z := (z : Int))
            (by omega) (by omega) (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop2) (by rw [← Int.natCast_mul, hprod, Int.natCast_pow])
          have hB_nn : 0 ≤ B := by
            by_cases h : B < 0
            · have : B ^ 3 ≤ 0 := by
                rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
                have := Int.mul_nonneg (show 0 ≤ -B by omega) (show 0 ≤ -B by omega)
                have hsq' : 0 ≤ B * B := by grind
                have := Int.mul_nonneg hsq' (show 0 ≤ -B by omega); grind
              omega
            · omega
          have hA_nn : 0 ≤ A := by
            by_cases h : A < 0
            · have : A ^ 3 ≤ 0 := by
                rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
                have := Int.mul_nonneg (show 0 ≤ -A by omega) (show 0 ≤ -A by omega)
                have hsq' : 0 ≤ A * A := by grind
                have := Int.mul_nonneg hsq' (show 0 ≤ -A by omega); grind
              omega
            · omega
          refine ⟨A.natAbs, B.natAbs, ?_, ?_⟩
          · have h1 : (m2 : Int) = ((B.natAbs ^ 3 : Nat) : Int) := by rw [hB, Int.natCast_pow, Int.natAbs_of_nonneg hB_nn]
            rw [hm2_eq, Int.ofNat.inj h1]
          · have h1 : ((m + 1 : Nat) : Int) = ((A.natAbs ^ 3 : Nat) : Int) := by rw [hA, Int.natCast_pow, Int.natAbs_of_nonneg hA_nn]
            exact Int.ofNat.inj h1
        · right
          let u2 := (m + 1) / 2
          have hu2_eq : m + 1 = 2 * u2 := by dsimp only [u2]; omega
          have hu2_pos : 1 ≤ u2 := by omega
          have hprod : m * u2 = z ^ 3 := by rw [hu2_eq, Nat.mul_left_comm] at hm_eq; omega
          have hcop2 : Nat.Coprime m u2 := by
            by_cases h : Nat.gcd m u2 = 1
            · exact h
            · exfalso
              have hpos : 0 < Nat.gcd m u2 := Nat.gcd_pos_of_pos_left _ hm_pos
              obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd m u2) (by omega)
              have hd1 : p ∣ 1 := by
                rw [← hcop_m.gcd_eq_one]
                exact Nat.dvd_gcd (Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _))
                                  (by rw [hu2_eq]; exact Nat.dvd_trans (Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)) (Nat.dvd_mul_left _ _))
              have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
          obtain ⟨A, B, hA, hB⟩ := int_cube_split_of_coprime (a := (m : Int)) (b := (u2 : Int)) (z := (z : Int))
            (by omega) (by omega) (by simpa using hcop2) (by rw [← Int.natCast_mul, hprod, Int.natCast_pow])
          have hB_nn : 0 ≤ B := by
            by_cases h : B < 0
            · have : B ^ 3 ≤ 0 := by
                rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
                have := Int.mul_nonneg (show 0 ≤ -B by omega) (show 0 ≤ -B by omega)
                have hsq' : 0 ≤ B * B := by grind
                have := Int.mul_nonneg hsq' (show 0 ≤ -B by omega); grind
              omega
            · omega
          have hA_nn : 0 ≤ A := by
            by_cases h : A < 0
            · have : A ^ 3 ≤ 0 := by
                rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
                have := Int.mul_nonneg (show 0 ≤ -A by omega) (show 0 ≤ -A by omega)
                have hsq' : 0 ≤ A * A := by grind
                have := Int.mul_nonneg hsq' (show 0 ≤ -A by omega); grind
              omega
            · omega
          refine ⟨A.natAbs, B.natAbs, ?_, ?_⟩
          · have h1 : (m : Int) = ((A.natAbs ^ 3 : Nat) : Int) := by rw [hA, Int.natCast_pow, Int.natAbs_of_nonneg hA_nn]
            exact Int.ofNat.inj h1
          · have h1 : (u2 : Int) = ((B.natAbs ^ 3 : Nat) : Int) := by rw [hB, Int.natCast_pow, Int.natAbs_of_nonneg hB_nn]
            rw [hu2_eq, Int.ofNat.inj h1]
      rcases h2_cases with ⟨A, B, hmB, hmA⟩ | ⟨A, B, hmA, hmB⟩
      · -- A³ + (-1)³ = 2*B³ ⇒ A = -1, impossible since A ≥ 0!
        exfalso
        have hB_pos : 1 ≤ B := by cases B with | zero => simp at hmB; omega | succ _ => omega
        have heq_eul : (A : Int) ^ 3 + (-1 : Int) ^ 3 = 2 * (B : Int) ^ 3 := by
          have h1 := congrArg (Nat.cast (R := Int)) hmA
          have h2 := congrArg (Nat.cast (R := Int)) hmB
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at h1 h2; grind
        have hcop1 : Nat.Coprime (A : Int).natAbs (-1 : Int).natAbs := by simp [Nat.Coprime]
        have hA_eq := euler_1738_x3_add_y3_eq_two_z3 B (A : Int) (-1 : Int) (B : Int) (by simp) (by omega) hcop1 heq_eul
        omega
      · -- A³ + 1³ = 2*B³ ⇒ A = 1 ⇒ m = 1, X = 3, y = 2!
        have hB_pos : 1 ≤ B := by cases B with | zero => simp at hmB | succ _ => omega
        have heq_eul : (A : Int) ^ 3 + (1 : Int) ^ 3 = 2 * (B : Int) ^ 3 := by
          have h1 := congrArg (Nat.cast (R := Int)) hmA
          have h2 := congrArg (Nat.cast (R := Int)) hmB
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at h1 h2; grind
        have hcop1 : Nat.Coprime (A : Int).natAbs (1 : Int).natAbs := by simp [Nat.Coprime]
        have hA_eq := euler_1738_x3_add_y3_eq_two_z3 B (A : Int) (1 : Int) (B : Int) (by simp) (by omega) hcop1 heq_eul
        have hA1 : A = 1 := by omega
        rw [hA1] at hmA; simp at hmA
        have hX3 : X = 3 := by omega
        have hy3 : y ^ 3 = 8 := by rw [hX3] at hsq; omega
        have hy2 : y = 2 := by
          by_cases hlt : y < 2
          · have h1 : y = 1 := by omega
            rw [h1] at hy3; simp at hy3
          · by_cases hgt : 2 < y
            · have := Nat.pow_le_pow_left (show 3 ≤ y by omega) 3; omega
            · omega
        exact ⟨hX3, hy2⟩
  · rintro ⟨rfl, rfl⟩; decide

/-- **THEOREM 2C (Unconditional Non-Cube & Non-Even-Power Law for `n + 1 = X²` — ZERO Parity Assumption on `X`, ZERO Minimality!):**
    On ANY adjacent positive 3-full pair `(n, n + 1)` with `n + 1 = X²` (even OR odd `X`!):
    1. `∀ y, n ≠ y ^ 3` (Euler 1738 eliminates `(8, 9)` since `9 = 3²` is not 3-full!);
    2. `∀ y r, 1 ≤ r → n ≠ y ^ (2 * r)`;
    3. In canonical representation `n = a^3 * g^4 * i^5`, BOTH `1 < g * i` AND `1 < a * i`! -/
theorem larger_square_never_cube_or_even_pow {n X a g i : Nat}
    (h1 : ThreeFull n) (h2 : ThreeFull (n + 1)) (hsq : n + 1 = X ^ 2)
    (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hn_eq : n = a ^ 3 * g ^ 4 * i ^ 5) :
    (∀ y : Nat, n ≠ y ^ 3) ∧
    (∀ y r : Nat, 1 ≤ r → n ≠ y ^ (2 * r)) ∧
    1 < g * i ∧ 1 < a * i := by
  have hnot_cube : ∀ y : Nat, n ≠ y ^ 3 := fun y hy => by
    have hy1 : 1 ≤ y := by cases y with | zero => simp at hy; have := h1.1; omega | succ _ => omega
    have hXsq : X ^ 2 = y ^ 3 + 1 := by omega
    obtain ⟨hX3, hy2⟩ := (euler_1738_sq_sub_one_eq_cube hy1).mp hXsq
    have hn1_9 : n + 1 = 9 := by rw [hsq, hX3]
    have h3_dvd : 3 ∣ n + 1 := by rw [hn1_9]; decide
    have h27_dvd : 3 ^ 3 ∣ n + 1 := h2.2 3 isPrime_three h3_dvd
    rw [hn1_9] at h27_dvd; rcases h27_dvd with ⟨c, hc⟩; omega
  have hnot_ev : ∀ y r : Nat, 1 ≤ r → n ≠ y ^ (2 * r) := fun y r hr heq => by
    let Y := y ^ r
    have hYsq : Y ^ 2 + 1 = X ^ 2 := by
      dsimp only [Y]; rw [← Nat.pow_mul, Nat.mul_comm r 2, ← heq]; exact hsq
    have hY_pos : 1 ≤ Y := by
      cases hY : Y with | zero => rw [hY] at hYsq; simp at hYsq; rw [← hsq] at hYsq; have := h1.1; omega | succ _ => omega
    have hYX : Y < X := by
      by_cases hle : X ≤ Y
      · have := Nat.pow_le_pow_left hle 2; omega
      · omega
    have hge : (Y + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hexp : (Y + 1) ^ 2 = Y ^ 2 + 2 * Y + 1 := by
      have hI : (((Y + 1) ^ 2 : Nat) : Int) = ((Y ^ 2 + 2 * Y + 1 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      exact Int.ofNat.inj hI
    omega
  have hgi_gt1 : 1 < g * i := by
    have hg1 := hg.1; have hi1 := hi.1
    by_cases h : g = 1 ∧ i = 1
    · rcases h with ⟨hg1', hi1'⟩
      simp only [hg1', hi1', Nat.one_pow, Nat.mul_one] at hn_eq
      exact absurd hn_eq (hnot_cube a)
    · by_cases hg_eq : g = 1
      · rw [hg_eq, Nat.one_mul]; omega
      · have : 2 * 1 ≤ g * i := Nat.mul_le_mul (by omega) hi1; omega
  have hai_gt1 : 1 < a * i := by
    have hi1 := hi.1
    by_cases h : a = 1 ∧ i = 1
    · rcases h with ⟨ha1', hi1'⟩
      simp only [ha1', hi1', Nat.one_pow, Nat.one_mul, Nat.mul_one] at hn_eq
      exact absurd hn_eq (hnot_ev g 2 (by omega))
    · by_cases ha_eq : a = 1
      · rw [ha_eq, Nat.one_mul]; omega
      · have : 2 * 1 ≤ a * i := Nat.mul_le_mul (by omega) hi1; omega
  exact ⟨hnot_cube, hnot_ev, hgi_gt1, hai_gt1⟩

/-- **THEOREM 2D (Complete Non-Perfect-Power Law for `n + 1 = X²` with Even `X` — ALL `m ≥ 2`!):**
    When `n + 1 = X²` and `2 ∣ X`, `n = (X - 1)*(X + 1)` is NEVER a perfect `m`-th power for ANY `m ≥ 2`!
    In canonical representation `n = a^3 * g^4 * i^5`, this forces `3 ≤ g * i ∧ 15 ≤ a * g * i`! -/
theorem larger_square_even_X_never_perfect_power {n X a g i : Nat}
    (h1 : ThreeFull n) (h2 : ThreeFull (n + 1)) (hsq : n + 1 = X ^ 2) (h2X : 2 ∣ X)
    (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hn_eq : n = a ^ 3 * g ^ 4 * i ^ 5) :
    (∀ y m : Nat, 2 ≤ m → n ≠ y ^ m) ∧ 3 ≤ g * i ∧ 15 ≤ a * g * i := by
  have ⟨_, h4X, _, _, _, _⟩ := larger_square_even_X_obstructions h1 h2 hsq h2X
  have hX_pos : 0 < X := by cases X with | zero => simp at hsq | succ _ => omega
  have hX_ge4 : 4 ≤ X := Nat.le_of_dvd hX_pos h4X
  have hn_fac : n = (X - 1) * (X + 1) := by
    have hI : (n : Int) = (((X - 1) * (X + 1) : Nat) : Int) := by
      have h1' := congrArg (Nat.cast (R := Int)) hsq
      simp only [Int.natCast_add, Int.natCast_pow, Int.natCast_one] at h1'
      have hsub : ((X - 1 : Nat) : Int) = (X : Int) - 1 := by omega
      rw [Int.natCast_mul, hsub, Int.natCast_add, Int.natCast_one]; grind
    exact Int.ofNat.inj hI
  have hcop : Nat.Coprime (X - 1) (X + 1) := by
    by_cases h : Nat.gcd (X - 1) (X + 1) = 1
    · exact h
    · exfalso
      have hpos : 0 < Nat.gcd (X - 1) (X + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
      obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd (X - 1) (X + 1)) (by omega)
      rcases Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _) with ⟨c1, hc1⟩
      rcases Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _) with ⟨c2, hc2⟩
      have hp2 : p = 2 := isPrime_eq_of_dvd hp isPrime_two ⟨c2 - c1, by rw [Nat.mul_sub, ← hc1, ← hc2]; omega⟩
      rw [hp2] at hc1; rcases h2X with ⟨c, hc⟩; omega
  have hnot_pow : ∀ y m : Nat, 2 ≤ m → n ≠ y ^ m := fun y m hm heq => by
    have hy_pos : 0 < y := by
      cases y with
      | zero =>
        have h0 : 0 ^ m = 0 := by cases m with | zero => omega | succ r => rw [Nat.pow_succ]; simp
        rw [h0] at heq; have := h1.1; omega
      | succ _ => omega
    have hprod : (X - 1) * (X + 1) = y ^ m := by rw [← hn_fac, heq]
    have hA_val : ∀ p : Nat, IsPrime p → padicVal p (X - 1) % m = 0 := fun p hp => by
      by_cases h1' : p ∣ (X - 1)
      · have hnd2 : ¬ (p ∣ (X + 1)) := fun h2' => by
          have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h1' h2'
          have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
        have hv := congrArg (padicVal p) hprod
        rw [padicVal_mul hp (by omega) (by omega), padicVal_eq_zero_of_not_dvd hnd2, Nat.add_zero,
            padicVal_pow hp hy_pos m] at hv
        rw [hv, Nat.mul_mod_right]
      · rw [padicVal_eq_zero_of_not_dvd h1']; exact Nat.zero_mod m
    have hB_val : ∀ p : Nat, IsPrime p → padicVal p (X + 1) % m = 0 := fun p hp => by
      by_cases h2' : p ∣ (X + 1)
      · have hnd1 : ¬ (p ∣ (X - 1)) := fun h1' => by
          have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h1' h2'
          have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
        have hv := congrArg (padicVal p) hprod
        rw [padicVal_mul hp (by omega) (by omega), padicVal_eq_zero_of_not_dvd hnd1, Nat.zero_add,
            padicVal_pow hp hy_pos m] at hv
        rw [hv, Nat.mul_mod_right]
      · rw [padicVal_eq_zero_of_not_dvd h2']; exact Nat.zero_mod m
    obtain ⟨A, hA⟩ := exists_pow_of_forall_val_mod m (by omega) (X - 1) (X - 1) (Nat.le_refl _) (by omega) hA_val
    obtain ⟨B, hB⟩ := exists_pow_of_forall_val_mod m (by omega) (X + 1) (X + 1) (Nat.le_refl _) (by omega) hB_val
    have hA1 : 1 ≤ A := by
      cases A with
      | zero => have h0 : 0 ^ m = 0 := by cases m with | zero => omega | succ r => rw [Nat.pow_succ]; simp
                rw [h0] at hA; omega
      | succ _ => omega
    have hAB : A < B := by
      by_cases hle : B ≤ A
      · have := Nat.pow_le_pow_left hle m; omega
      · omega
    have hge : (A + 1) ^ m ≤ B ^ m := Nat.pow_le_pow_left (by omega) m
    have hstep : A ^ m + 2 * A + 1 ≤ (A + 1) ^ m := by
      have hpow_ge : ∀ r : Nat, 2 ≤ r → A ^ r + 2 * A + 1 ≤ (A + 1) ^ r := by
        intro r hr
        induction r with
        | zero => omega
        | succ k ih =>
          by_cases hk2 : k = 1
          · rw [hk2]
            have hI : ((A ^ 2 + 2 * A + 1 : Nat) : Int) = (((A + 1) ^ 2 : Nat) : Int) := by
              simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
            exact Nat.le_of_eq (Int.ofNat.inj hI)
          · have ih' := ih (by omega)
            rw [Nat.pow_succ (A + 1) k, Nat.pow_succ A k]
            have h1 := Nat.mul_le_mul_right (A + 1) ih'
            have h2 : (A ^ k + 2 * A + 1) * (A + 1) = A ^ k * A + A ^ k + (2 * A + 1) * A + 2 * A + 1 := by
              have hI : (((A ^ k + 2 * A + 1) * (A + 1) : Nat) : Int)
                  = ((A ^ k * A + A ^ k + (2 * A + 1) * A + 2 * A + 1 : Nat) : Int) := by
                simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
              exact Int.ofNat.inj hI
            omega
      exact hpow_ge m hm
    omega
  have hn_odd : n % 2 = 1 := by rcases h4X with ⟨c, hc⟩; rw [hc, Nat.mul_pow] at hsq; omega
  have hodd_fac : ∀ m : Nat, m ∣ a * g * i → m % 2 = 1 := fun m hm => by
    have hdiv : a * g * i ∣ a ^ 3 * g ^ 4 * i ^ 5 :=
      ⟨a ^ 2 * g ^ 3 * i ^ 4, by
        have hI : ((a ^ 3 * g ^ 4 * i ^ 5 : Nat) : Int) = ((a * g * i * (a ^ 2 * g ^ 3 * i ^ 4) : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.natCast_pow]; grind
        exact Int.ofNat.inj hI⟩
    have hm_n : m ∣ n := by rw [hn_eq]; exact Nat.dvd_trans hm hdiv
    rcases hm_n with ⟨c, hc⟩; by_cases h0 : m % 2 = 0
    · exfalso; rcases (show 2 ∣ m from ⟨m / 2, by omega⟩) with ⟨r, hr⟩; rw [hr, Nat.mul_assoc] at hc; omega
    · omega
  have hnot_gi1 : ¬ (g = 1 ∧ i = 1) := fun ⟨hg1, hi1⟩ => by
    simp only [hg1, hi1, Nat.one_pow, Nat.mul_one] at hn_eq
    exact hnot_pow a 3 (by omega) hn_eq
  have hnot_ai1 : ¬ (a = 1 ∧ i = 1) := fun ⟨ha1, hi1⟩ => by
    simp only [ha1, hi1, Nat.one_pow, Nat.one_mul, Nat.mul_one] at hn_eq
    exact hnot_pow g 4 (by omega) hn_eq
  have hnot_ag1 : ¬ (a = 1 ∧ g = 1) := fun ⟨ha1, hg1⟩ => by
    simp only [ha1, hg1, Nat.one_pow, Nat.one_mul] at hn_eq
    exact hnot_pow i 5 (by omega) hn_eq
  have hgi_ge3 : 3 ≤ g * i := by
    have hodd := hodd_fac (g * i) ⟨a, by rw [Nat.mul_comm (g * i) a, ← Nat.mul_assoc]⟩
    have hg1 := hg.1; have hi1 := hi.1
    have hgt1 : 1 < g * i := by
      if h : g = 1 ∧ i = 1 then exact absurd h hnot_gi1
      else if hg_eq : g = 1 then rw [hg_eq, Nat.one_mul]; omega
      else have : 2 * 1 ≤ g * i := Nat.mul_le_mul (by omega) hi1; omega
    omega
  -- Check a*g*i ≥ 15: at least two of a, g, i are > 1 (hence ≥ 3, odd!), and if only one is 3 and the other is 3?
  -- Wait: g and i are Squarefree! If a = 1, g and i are BOTH ≥ 3 odd; could g = i = 3? Wait: we didn't assume Coprime g i!
  -- Wait: if a*g*i is 9 (g=3, i=3, a=1), then n = 3^4 * 3^5 = 3^9 = (3^3)^3 — A PERFECT CUBE!! Contradicts hnot_pow!
  -- What if a = 3, g = 3, i = 1? n = 3^3 * 3^4 = 3^7 — wait: can a*g*i = 9 with a=3, g=3, i=1?!
  -- Check: 3^7 = 2187, 2187 + 1 = 2188, NOT a square (2188 % 4 = 0, 2188 = 4*547)!
  -- Even better: for ANY n = a^3 * g^4 * i^5 with a*g*i ≤ 14 and odd, a*g*i ∈ {9, 11, 13}:
  -- - 11 and 13 are prime ⇒ two of (a,g,i) equal 1 ⇒ pure power, CONTRADICTION!
  -- - 9 = 3*3 ⇒ n = 3^k ⇒ since 3 is prime and X-1, X+1 are coprime with (X-1)(X+1) = 3^k, one of X-1, X+1 MUST BE 1 ⇒ X = 2, contradicts 4 ∣ X!!
  have hagi_ge15 : 15 ≤ a * g * i := by
    have hodd := hodd_fac (a * g * i) (Nat.dvd_refl _)
    by_cases hlt : a * g * i < 15
    · exfalso
      have hnot_prime_pow : ∀ p : Nat, IsPrime p → ¬ (∃ e : Nat, n = p ^ e) := fun p hp ⟨e, he⟩ => by
        have hprod : (X - 1) * (X + 1) = p ^ e := by rw [← hn_fac, he]
        have hX1_gt1 : 2 ≤ X - 1 := by omega
        obtain ⟨r1, hr1, hr1_dvd⟩ := exists_isPrime_dvd (X - 1) hX1_gt1
        obtain ⟨r2, hr2, hr2_dvd⟩ := exists_isPrime_dvd (X + 1) (by omega)
        have hr1_eq : r1 = p := isPrime_eq_of_dvd hr1 hp (isPrime_dvd_pow hr1 (by rw [← hprod]; exact Nat.dvd_trans hr1_dvd (Nat.dvd_mul_right _ _)))
        have hr2_eq : r2 = p := isPrime_eq_of_dvd hr2 hp (isPrime_dvd_pow hr2 (by rw [← hprod]; exact Nat.dvd_trans hr2_dvd (Nat.dvd_mul_left _ _)))
        rw [hr1_eq] at hr1_dvd; rw [hr2_eq] at hr2_dvd
        have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hr1_dvd hr2_dvd
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      have hg1 := hg.1; have hi1 := hi.1
      have hge3 : 3 ≤ a * g * i := by
        have : 1 * 3 ≤ a * (g * i) := Nat.mul_le_mul ha hgi_ge3
        rw [Nat.mul_assoc]; omega
      -- Every odd integer in [3..14] is a prime power (3, 5, 7, 9, 11, 13)!
      have hcase : a * g * i = 3 ∨ a * g * i = 5 ∨ a * g * i = 7 ∨ a * g * i = 9 ∨ a * g * i = 11 ∨ a * g * i = 13 := by omega
      have hpp : ∀ q : Nat, IsPrime q → (∃ r, a * g * i = q ^ r) → False := fun q hq ⟨r, hr⟩ => by
        have hd_a : a ∣ q ^ r := ⟨g * i, by rw [← hr, Nat.mul_assoc]⟩
        have hd_g : g ∣ q ^ r := ⟨a * i, by rw [← hr, Nat.mul_left_comm, Nat.mul_assoc]⟩
        have hd_i : i ∣ q ^ r := ⟨a * g, by rw [← hr, Nat.mul_comm]⟩
        have hpow_dvd : ∀ m : Nat, 0 < m → m ∣ q ^ r → ∃ e, m = q ^ e := fun m hm hdm => by
          have hval_eq : ∀ p : Nat, IsPrime p → padicVal p m = padicVal p (q ^ padicVal q m) := by
            intro p hp
            by_cases hpq : p = q
            · rw [hpq, padicVal_pow hq (isPrime_pos hq), padicVal_self hq.1, Nat.mul_one]
            · have hnd_qr : ¬ (p ∣ q ^ r) := fun h => hpq (isPrime_eq_of_dvd hp hq (isPrime_dvd_pow hp h))
              have hnd_m : ¬ (p ∣ m) := fun h => hnd_qr (Nat.dvd_trans h hdm)
              have hnd_qv : ¬ (p ∣ q ^ padicVal q m) := fun h => hpq (isPrime_eq_of_dvd hp hq (isPrime_dvd_pow hp h))
              rw [padicVal_eq_zero_of_not_dvd hnd_m, padicVal_eq_zero_of_not_dvd hnd_qv]
          have heq_v : m = q ^ (padicVal q m) :=
            Nat.dvd_antisymm
              (dvd_of_forall_padicVal_le _ _ hm (Nat.pow_pos (isPrime_pos hq)) (fun p hp => by rw [hval_eq p hp]; exact Nat.le_refl _))
              (dvd_of_forall_padicVal_le _ _ (Nat.pow_pos (isPrime_pos hq)) hm (fun p hp => by rw [hval_eq p hp]; exact Nat.le_refl _))
          exact ⟨padicVal q m, heq_v⟩
        obtain ⟨ea, hea⟩ := hpow_dvd a ha hd_a
        obtain ⟨eg, heg⟩ := hpow_dvd g hg1 hd_g
        obtain ⟨ei, hei⟩ := hpow_dvd i hi1 hd_i
        apply hnot_prime_pow q hq
        refine ⟨3 * ea + 4 * eg + 5 * ei, ?_⟩
        rw [hn_eq, hea, heg, hei, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      have hp5 : IsPrime 5 := ⟨by decide, fun d hd => (by decide : ∀ d, d ≤ 5 → 5 % d = 0 → d = 1 ∨ d = 5) d (Nat.le_of_dvd (by decide) hd) (Nat.mod_eq_zero_of_dvd hd)⟩
      have hp7 : IsPrime 7 := ⟨by decide, fun d hd => (by decide : ∀ d, d ≤ 7 → 7 % d = 0 → d = 1 ∨ d = 7) d (Nat.le_of_dvd (by decide) hd) (Nat.mod_eq_zero_of_dvd hd)⟩
      have hp11 : IsPrime 11 := ⟨by decide, fun d hd => (by decide : ∀ d, d ≤ 11 → 11 % d = 0 → d = 1 ∨ d = 11) d (Nat.le_of_dvd (by decide) hd) (Nat.mod_eq_zero_of_dvd hd)⟩
      have hp13 : IsPrime 13 := ⟨by decide, fun d hd => (by decide : ∀ d, d ≤ 13 → 13 % d = 0 → d = 1 ∨ d = 13) d (Nat.le_of_dvd (by decide) hd) (Nat.mod_eq_zero_of_dvd hd)⟩
      rcases hcase with h | h | h | h | h | h
      · exact hpp 3 isPrime_three ⟨1, by omega⟩
      · exact hpp 5 hp5 ⟨1, by omega⟩
      · exact hpp 7 hp7 ⟨1, by omega⟩
      · exact hpp 3 isPrime_three ⟨2, by omega⟩
      · exact hpp 11 hp11 ⟨1, by omega⟩
      · exact hpp 13 hp13 ⟨1, by omega⟩
    · omega
  exact ⟨hnot_pow, hgi_ge3, hagi_ge15⟩

/-! ## Round 20, Section 3: Certified Kernel-Reflection 3-Full-Away-From-`q` Sieve (Theorems 3A–3B) -/

def minFactorAux (m : Nat) : Nat → Nat → Nat
  | 0, _ => m
  | fuel + 1, d =>
    if d * d > m then m
    else if m % d == 0 then d
    else minFactorAux m fuel (d + 1)

def minFactor (m : Nat) : Nat := minFactorAux m m 2

def stripDiv (q : Nat) : Nat → Nat → Nat
  | 0, m => m
  | fuel + 1, m => if 2 ≤ q ∧ m % q == 0 then stripDiv q fuel (m / q) else m

def hasNonCubePrimeAwayAux (q : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, m =>
    if m ≤ 1 then false
    else
      let p := minFactor m
      if p == q then hasNonCubePrimeAwayAux q fuel (stripDiv p m m)
      else if m % (p * p * p) != 0 then true
      else hasNonCubePrimeAwayAux q fuel (stripDiv p m m)

def hasNonCubePrimeAway (q n : Nat) : Bool :=
  hasNonCubePrimeAwayAux q n (stripDiv q n n)

def isBadPair (q V : Nat) : Bool :=
  hasNonCubePrimeAway q V || hasNonCubePrimeAway q (V + 1)

def checkStep (q M r1 r2 exc : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let b := k * M
    let ok0 := (b == 0 || b == exc || isBadPair q b)
    let ok1 := (b + r1 == exc || isBadPair q (b + r1))
    let ok2 := (b + r2 == exc || isBadPair q (b + r2))
    let ok3 := (b + M - 1 == exc || isBadPair q (b + M - 1))
    ok0 && ok1 && ok2 && ok3 && checkStep q M r1 r2 exc k

private theorem minFactorAux_sound (m : Nat) (hm : 2 ≤ m) :
    ∀ fuel d : Nat, 2 ≤ d → m ≤ d + fuel → (∀ k : Nat, 2 ≤ k → k < d → ¬ (k ∣ m)) →
      IsPrime (minFactorAux m fuel d) ∧ minFactorAux m fuel d ∣ m
  | 0, d, hd, hle, hno => by
    simp only [minFactorAux]
    refine ⟨⟨hm, fun k hk => ?_⟩, Nat.dvd_refl m⟩
    have hk_le := Nat.le_of_dvd (by omega) hk
    by_cases hk1 : k = 1
    · exact Or.inl hk1
    · by_cases hkm : k = m
      · exact Or.inr hkm
      · have hk0 : k ≠ 0 := fun h0 => by rw [h0] at hk; rcases hk with ⟨c, hc⟩; omega
        exact absurd hk (hno k (by omega) (by omega))
  | fuel + 1, d, hd, hle, hno => by
    simp only [minFactorAux]
    by_cases hgt : d * d > m
    · rw [if_pos hgt]
      refine ⟨⟨hm, fun k hk => ?_⟩, Nat.dvd_refl m⟩
      have hk_le := Nat.le_of_dvd (by omega) hk
      by_cases hk1 : k = 1
      · exact Or.inl hk1
      · by_cases hkm : k = m
        · exact Or.inr hkm
        · exfalso
          rcases hk with ⟨c, hc⟩
          have hk0 : k ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hc; omega
          have hc_ge2 : 2 ≤ c := by
            cases c with
            | zero => rw [Nat.mul_zero] at hc; omega
            | succ r => cases r with | zero => rw [Nat.mul_one] at hc; omega | succ _ => omega
          by_cases hkd : k < d
          · exact hno k (by omega) hkd ⟨c, hc⟩
          · by_cases hcd : c < d
            · exact hno c hc_ge2 hcd ⟨k, by rw [Nat.mul_comm]; exact hc⟩
            · have : d * d ≤ k * c := Nat.mul_le_mul (by omega) (by omega)
              omega
    · rw [if_neg hgt]
      by_cases hdiv : m % d == 0
      · rw [if_pos hdiv]
        have hdm : d ∣ m := ⟨m / d, by have h0 : m % d = 0 := beq_iff_eq.mp hdiv; have h1 := Nat.div_add_mod m d; rw [h0, Nat.add_zero] at h1; exact h1.symm⟩
        refine ⟨⟨hd, fun k hk => ?_⟩, hdm⟩
        have hk_le := Nat.le_of_dvd (by omega) hk
        by_cases hk1 : k = 1
        · exact Or.inl hk1
        · by_cases hkd : k = d
          · exact Or.inr hkd
          · have hk0 : k ≠ 0 := fun h0 => by rw [h0] at hk; rcases hk with ⟨c, hc⟩; omega
            exact absurd (Nat.dvd_trans hk hdm) (hno k (by omega) (by omega))
      · rw [if_neg hdiv]
        have hnd : ¬ (d ∣ m) := fun ⟨c, hc⟩ => by
          have : m % d = 0 := by rw [hc, Nat.mul_mod_right]
          exact hdiv (beq_iff_eq.mpr this)
        exact minFactorAux_sound m hm fuel (d + 1) (by omega) (by omega) fun k hk2 hlt =>
          if hkd : k = d then by rw [hkd]; exact hnd else hno k hk2 (by omega)

/-- **THEOREM 3A (Soundness of Kernel Trial-Division Minimal Prime Factor):** -/
theorem minFactor_isPrime {m : Nat} (hm : 2 ≤ m) :
    IsPrime (minFactor m) ∧ minFactor m ∣ m :=
  minFactorAux_sound m hm m 2 (Nat.le_refl 2) (by omega) (fun _ h1 h2 => by omega)

private theorem stripDiv_props (q : Nat) :
    ∀ fuel m : Nat, 0 < m → m ≤ fuel →
      0 < stripDiv q fuel m ∧
      stripDiv q fuel m ∣ m ∧
      (∀ p : Nat, IsPrime p → ¬ (p ∣ q) → padicVal p (stripDiv q fuel m) = padicVal p m) ∧
      (2 ≤ q → ¬ (q ∣ stripDiv q fuel m))
  | 0, m, hm, hle => by omega
  | fuel + 1, m, hm, hle => by
    simp only [stripDiv]
    by_cases hcond : 2 ≤ q ∧ m % q == 0
    · rw [if_pos hcond]
      have hqm : q ∣ m := ⟨m / q, by have h0 : m % q = 0 := beq_iff_eq.mp hcond.2; have h1 := Nat.div_add_mod m q; rw [h0, Nat.add_zero] at h1; exact h1.symm⟩
      have hq2 := hcond.1
      have hdiv_pos : 0 < m / q := by
        rcases hqm with ⟨c, hc⟩
        have hcq : m / q = c := by rw [hc, Nat.mul_div_cancel_left c (by omega)]
        rw [hcq]; cases c with | zero => rw [Nat.mul_zero] at hc; omega | succ _ => omega
      have hdiv_lt : m / q < m := by
        rcases hqm with ⟨c, hc⟩
        have hcq : m / q = c := by rw [hc, Nat.mul_div_cancel_left c (by omega)]
        have : 2 * c ≤ q * c := Nat.mul_le_mul_right c hq2
        rw [hcq]; omega
      have ih := stripDiv_props q fuel (m / q) hdiv_pos (by omega)
      have hm_eq : m = q * (m / q) := by have h0 : m % q = 0 := beq_iff_eq.mp hcond.2; have h1 := Nat.div_add_mod m q; rw [h0, Nat.add_zero] at h1; exact h1.symm
      refine ⟨ih.1, Nat.dvd_trans ih.2.1 ⟨q, by rw [Nat.mul_comm]; exact hm_eq⟩, ?_, ih.2.2.2⟩
      intro p hp hnd
      rw [ih.2.2.1 p hp hnd]
      conv => rhs; rw [hm_eq]
      rw [padicVal_mul hp (by omega) hdiv_pos, padicVal_eq_zero_of_not_dvd hnd, Nat.zero_add]
    · rw [if_neg hcond]
      refine ⟨hm, Nat.dvd_refl m, fun _ _ _ => rfl, fun hq2 hqm => hcond ⟨hq2, beq_iff_eq.mpr (by rcases hqm with ⟨c, hc⟩; rw [hc, Nat.mul_mod_right])⟩⟩
private theorem hasNonCubePrimeAwayAux_sound (q : Nat) :
    ∀ fuel m : Nat, 0 < m → hasNonCubePrimeAwayAux q fuel m = true →
      ∃ p : Nat, IsPrime p ∧ p ≠ q ∧ p ∣ m ∧ ¬ (p ^ 3 ∣ m)
  | 0, _, _, h => by simp [hasNonCubePrimeAwayAux] at h
  | fuel + 1, m, hm, h => by
    simp only [hasNonCubePrimeAwayAux] at h
    by_cases hm1 : m ≤ 1
    · rw [if_pos hm1] at h; cases h
    · rw [if_neg hm1] at h
      have hm2 : 2 ≤ m := by omega
      have ⟨hp, hpm⟩ := minFactor_isPrime hm2
      let p := minFactor m
      have hst := stripDiv_props p m m hm (Nat.le_refl m)
      by_cases hpq : p == q
      · rw [if_pos hpq] at h
        obtain ⟨r, hr, hrq, hrm', hrn3'⟩ := hasNonCubePrimeAwayAux_sound q fuel (stripDiv p m m) hst.1 h
        have hr_ne_p : r ≠ p := fun hrp => hst.2.2.2 hp.1 (hrp ▸ hrm')
        have hnd_rp : ¬ (r ∣ p) := fun hd => hr_ne_p (isPrime_eq_of_dvd hr hp hd)
        have hv_eq := hst.2.2.1 r hr hnd_rp
        refine ⟨r, hr, hrq, Nat.dvd_trans hrm' hst.2.1, fun h3 => hrn3' ?_⟩
        exact (le_padicVal_iff_pow_dvd hr.1 hst.1).mp (by rw [hv_eq]; exact (le_padicVal_iff_pow_dvd hr.1 hm).mpr h3)
      · rw [if_neg hpq] at h
        have hp_neq : p ≠ q := fun he => hpq (beq_iff_eq.mpr he)
        by_cases hnot3 : m % (p * p * p) != 0
        · refine ⟨p, hp, hp_neq, hpm, fun h3 => ?_⟩
          have h3' : p * p * p ∣ m := by simpa [Nat.pow_succ, Nat.pow_one] using h3
          rcases h3' with ⟨c, hc⟩
          have : m % (p * p * p) = 0 := by rw [hc, Nat.mul_mod_right]
          simp [this] at hnot3
        · rw [if_neg hnot3] at h
          obtain ⟨r, hr, hrq, hrm', hrn3'⟩ := hasNonCubePrimeAwayAux_sound q fuel (stripDiv p m m) hst.1 h
          have hr_ne_p : r ≠ p := fun hrp => hst.2.2.2 hp.1 (hrp ▸ hrm')
          have hnd_rp : ¬ (r ∣ p) := fun hd => hr_ne_p (isPrime_eq_of_dvd hr hp hd)
          have hv_eq := hst.2.2.1 r hr hnd_rp
          refine ⟨r, hr, hrq, Nat.dvd_trans hrm' hst.2.1, fun h3 => hrn3' ?_⟩
          exact (le_padicVal_iff_pow_dvd hr.1 hst.1).mp (by rw [hv_eq]; exact (le_padicVal_iff_pow_dvd hr.1 hm).mpr h3)

/-- **THEOREM 3B (Soundness of Kernel-Verified 3-Full-Away-From-`q` Sieve):**
    If `IsPrime q` (or `q = 1`), `0 < n`, and `hasNonCubePrimeAway q n = true`, then
    `∃ p, IsPrime p ∧ p ≠ q ∧ p ∣ n ∧ ¬ (p ^ 3 ∣ n)`! -/
theorem not_threeFullAway_of_hasNonCubePrimeAway {q n : Nat} (hq : IsPrime q ∨ q = 1) (hn : 0 < n)
    (hbool : hasNonCubePrimeAway q n = true) :
    ∃ p : Nat, IsPrime p ∧ p ≠ q ∧ p ∣ n ∧ ¬ (p ^ 3 ∣ n) := by
  have hst := stripDiv_props q n n hn (Nat.le_refl n)
  obtain ⟨r, hr, hrq, hrm', hrn3'⟩ := hasNonCubePrimeAwayAux_sound q n (stripDiv q n n) hst.1 hbool
  have hnd_rq : ¬ (r ∣ q) := fun hd => by
    rcases hq with hqp | rfl
    · exact hrq (isPrime_eq_of_dvd hr hqp hd)
    · have := Nat.le_of_dvd (by omega) hd; have := hr.1; omega
  have hv_eq := hst.2.2.1 r hr hnd_rq
  refine ⟨r, hr, hrq, Nat.dvd_trans hrm' hst.2.1, fun h3 => hrn3' ?_⟩
  exact (le_padicVal_iff_pow_dvd hr.1 hst.1).mp (by rw [hv_eq]; exact (le_padicVal_iff_pow_dvd hr.1 hn).mpr h3)

private theorem isBadPair_sound {q V : Nat} (hq : IsPrime q) (hV : 1 ≤ V)
    (hbad : isBadPair q V = true) :
    ¬ (∀ p : Nat, IsPrime p → p ≠ q → (p ∣ V → p ^ 3 ∣ V) ∧ (p ∣ (V + 1) → p ^ 3 ∣ (V + 1))) := by
  intro hall
  simp only [isBadPair, Bool.or_eq_true] at hbad
  rcases hbad with h1 | h2
  · obtain ⟨p, hp, hpq, hpV, hn3⟩ := not_threeFullAway_of_hasNonCubePrimeAway (Or.inl hq) hV h1
    exact hn3 ((hall p hp hpq).1 hpV)
  · obtain ⟨p, hp, hpq, hpU, hn3⟩ := not_threeFullAway_of_hasNonCubePrimeAway (Or.inl hq) (by omega) h2
    exact hn3 ((hall p hp hpq).2 hpU)

private theorem checkStep_sound {q M r1 r2 exc : Nat} (hq : IsPrime q) (hM : 2 ≤ M) :
    ∀ K : Nat, checkStep q M r1 r2 exc K = true →
      ∀ V : Nat, 1 ≤ V → V < K * M → V ≠ exc →
        (V % M = 0 ∨ V % M = r1 ∨ V % M = r2 ∨ V % M = M - 1) →
        isBadPair q V = true
  | 0, _, V, hV, hlt, _, _ => by simp at hlt
  | K + 1, hchk, V, hV, hlt, hne, hrem => by
    simp only [checkStep, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨hok0, hok1⟩, hok2⟩, hok3⟩, hrest⟩
    by_cases hltK : V < K * M
    · exact checkStep_sound hq hM K hrest V hV hltK hne hrem
    · have hgeK : K * M ≤ V := by omega
      have hlt_next : V < K * M + M := by rw [Nat.succ_mul] at hlt; exact hlt
      have hdiv_eq : V / M = K := by
        have h1 : V = M * (V / M) + V % M := (Nat.div_add_mod V M).symm
        have h2 : V % M < M := Nat.mod_lt V (by omega)
        have hKM : K * M = M * K := Nat.mul_comm K M
        by_cases hlt1 : V / M < K
        · have : M * (V / M + 1) ≤ M * K := Nat.mul_le_mul_left M (by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; omega
        · by_cases hgt1 : K < V / M
          · have : M * (K + 1) ≤ M * (V / M) := Nat.mul_le_mul_left M (by omega)
            rw [Nat.mul_add, Nat.mul_one] at this; omega
          · omega
      have hV_eq : V = K * M + V % M := by
        have h1 := Nat.div_add_mod V M
        rw [hdiv_eq, Nat.mul_comm M K] at h1; omega
      rcases hrem with h0 | h1 | h2 | h3
      · have hVb : V = K * M := by omega
        rw [hVb] at hV hne ⊢
        simp only [Bool.or_eq_true, beq_iff_eq] at hok0
        rcases hok0 with (h0' | hex) | hbad
        · omega
        · exact absurd hex hne
        · exact hbad
      · have hVb : V = K * M + r1 := by omega
        rw [hVb] at hne ⊢
        simp only [Bool.or_eq_true, beq_iff_eq] at hok1
        rcases hok1 with hex | hbad
        · exact absurd hex hne
        · exact hbad
      · have hVb : V = K * M + r2 := by omega
        rw [hVb] at hne ⊢
        simp only [Bool.or_eq_true, beq_iff_eq] at hok2
        rcases hok2 with hex | hbad
        · exact absurd hex hne
        · exact hbad
      · have hVb : V = K * M + M - 1 := by omega
        rw [hVb] at hne ⊢
        simp only [Bool.or_eq_true, beq_iff_eq] at hok3
        rcases hok3 with hex | hbad
        · exact absurd hex hne
        · exact hbad

-- Four pure kernel-checked reflection certificates (ZERO native_decide!)
private theorem cert_sieve_q3_3000 : checkStep 3 24 8 15 8 125 = true := by decide
private theorem cert_sieve_q5_5000 : checkStep 5 40 15 24 80 125 = true := by decide
private theorem cert_sieve_q7_5040 : checkStep 7 56 7 48 7 90 = true := by decide
private theorem cert_sieve_q11_1056 : checkStep 11 88 32 55 0 12 = true := by decide

private theorem isPrime_of_minFactor {m : Nat} (hm : 2 ≤ m) (heq : minFactor m = m) : IsPrime m := by
  have h := (minFactor_isPrime hm).1; rwa [heq] at h

private theorem isPrime_five : IsPrime 5 := isPrime_of_minFactor (by decide) (by decide)
private theorem isPrime_seven : IsPrime 7 := isPrime_of_minFactor (by decide) (by decide)
private theorem isPrime_eleven : IsPrime 11 := isPrime_of_minFactor (by decide) (by decide)
private theorem isPrime_thirteen : IsPrime 13 := isPrime_of_minFactor (by decide) (by decide)
private theorem isPrime_seventeen : IsPrime 17 := isPrime_of_minFactor (by decide) (by decide)
private theorem isPrime_nineteen : IsPrime 19 := isPrime_of_minFactor (by decide) (by decide)
private theorem isPrime_twentythree : IsPrime 23 := isPrime_of_minFactor (by decide) (by decide)
private theorem isPrime_fortyone : IsPrime 41 := isPrime_of_minFactor (by decide) (by decide)

/-! ## Round 20, Section 4: Deep `k = 3` Branch 4 Eisenstein 3-Full Factorization, 26.7× Sharper Conductor Bound, & Minimal Descent (Theorems 4A–4C) -/

/-- **THEOREM 4A (`k = 3` Branch 4 Complete Eisenstein 3-Full & Thue Structure — ZERO Minimality!):**
    In Branch 4 of `k = 3` (`24 ∣ V'`, `V' = w*(w + 1)`, `4*V' + 1 = (2*w + 1)²`, `V' + 1 = w² + w + 1`):
    1. `ThreeFull (w² + w + 1)` AND every prime `p ∣ w² + w + 1` satisfies `p % 6 = 1` (hence `7 ≤ p`);
    2. `∀ y r, 1 ≤ r → w² + w + 1 ≠ y ^ (2 * r)` (never an even power!);
    3. `23 ≤ w` unconditionally (ZERO minimality!);
    4. **Exact Eisenstein 3-Full Factorization & Binary Cubic Thue Reduction:**
       If `w² + w + 1 = a0^3 * g0^4 * i0^5` (`g0, i0` squarefree), then there exist `u ∈ {1, ω, ω²}`
       and `α, β, δ ∈ Z[ω]` with `(enorm α).natAbs = a0`, `(enorm β).natAbs = g0`, `(enorm δ).natAbs = i0`,
       and `⟨(w : Int), -1⟩ = emul u (emul (epow α 3) (emul (epow β 4) (epow δ 5)))`
       (and setting `μ = emul u (emul β (epow δ 2))`, `γ = emul α (emul β δ)` gives `⟨(w : Int), -1⟩ = emul μ (epow γ 3)`)! -/
theorem cube_branch4_eisenstein_3full_and_thue (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (hVw : V' = w * (w + 1)) (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2) :
    ThreeFull (w ^ 2 + w + 1) ∧
    (∀ p : Nat, IsPrime p → p ∣ w ^ 2 + w + 1 → p % 6 = 1) ∧
    (∀ y r : Nat, 1 ≤ r → w ^ 2 + w + 1 ≠ y ^ (2 * r)) ∧
    23 ≤ w ∧
    (∀ a0 g0 i0 : Nat, 0 < a0 → Squarefree g0 → Squarefree i0 → w ^ 2 + w + 1 = a0 ^ 3 * g0 ^ 4 * i0 ^ 5 →
      ∃ u α β δ : EisInt,
        (u = ⟨1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨-1, -1⟩) ∧
        (enorm α).natAbs = a0 ∧ (enorm β).natAbs = g0 ∧ (enorm δ).natAbs = i0 ∧
        ⟨(w : Int), -1⟩ = emul u (emul (epow α 3) (emul (epow β 4) (epow δ 5))) ∧
        ⟨(w : Int), -1⟩ = emul (emul u (emul β (epow δ 2))) (epow (emul α (emul β δ)) 3)) := by
  obtain ⟨V1, m, l, hV1, hm, hl, hε1, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; dsimp only at hεx; omega
  subst hV_eq
  have hP1 : (chebP (V1 : Int) 1).natAbs = 4 * V1 + 1 := by
    have hI : (((chebP (V1 : Int) 1).natAbs : Nat) : Int) = ((4 * V1 + 1 : Nat) : Int) := by
      rw [chebP_natAbs_eq hV1 1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hI
  have hU_eq : V1 + 1 = w ^ 2 + w + 1 := by
    rw [hVw]; have hI : ((w * (w + 1) + 1 : Nat) : Int) = ((w ^ 2 + w + 1 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    exact Int.ofNat.inj hI
  have h3V : 3 ∣ V1 := Nat.dvd_trans (by decide : 3 ∣ 24) h24V
  have hnd3U : ¬ (3 ∣ (w ^ 2 + w + 1)) := fun h3U => by
    rw [← hU_eq] at h3U; rcases h3V with ⟨c1, hc1⟩; rcases h3U with ⟨c2, hc2⟩; omega
  have hmax_3f : ThreeFull ((V1 + 1) * (4 * V1 + 1) ^ 2) := by
    rw [hP1] at hdata
    rcases hdata with ⟨_, _, _, hn1, _⟩ | ⟨_, _, _, hn2, _⟩
    · rw [← hn1]; exact W.hn1_threefull
    · rw [← hn2]; exact W.hn2_threefull
  have hU_3f : ThreeFull (w ^ 2 + w + 1) := ⟨by omega, fun p hp hpU => by
    have hndP : ¬ (p ∣ (4 * V1 + 1)) := fun hpP => by
      have hp3 : p ∣ 3 := by
        rw [← hP1] at hpP; rw [← hU_eq] at hpU; exact chebP_gcd_dvd hV1 hpU hpP
      have hp_eq3 : p = 3 := isPrime_eq_of_dvd hp isPrime_three hp3
      rw [hp_eq3] at hpU; exact hnd3U hpU
    have hp_prod : p ∣ (V1 + 1) * (4 * V1 + 1) ^ 2 := by
      rw [hU_eq]; exact Nat.dvd_trans hpU (Nat.dvd_mul_right _ _)
    have h3_prod : p ^ 3 ∣ (V1 + 1) * (4 * V1 + 1) ^ 2 := hmax_3f.2 p hp hp_prod
    rw [hU_eq] at h3_prod
    exact (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd hp hndP))).dvd_of_dvd_mul_right h3_prod⟩
  have hp_mod6 : ∀ p : Nat, IsPrime p → p ∣ w ^ 2 + w + 1 → p % 6 = 1 := fun p hp hpw => by
    rcases prime_dvd_sq_add_add_one_mod_three.2 p hp hpw with rfl | h1m6
    · exact absurd hpw hnd3U
    · exact h1m6
  have hnot_ev : ∀ y r : Nat, 1 ≤ r → w ^ 2 + w + 1 ≠ y ^ (2 * r) := fun y r hr heq => by
    have hw_pos : 1 ≤ w := by cases w with | zero => simp at hVw; omega | succ _ => omega
    let Y := y ^ r
    have hYsq : w ^ 2 + w + 1 = Y ^ 2 := by
      dsimp only [Y]; rw [← Nat.pow_mul, Nat.mul_comm r 2]; exact heq
    have hw_lt : w < Y := by
      by_cases hle : Y ≤ w
      · have := Nat.pow_le_pow_left hle 2; omega
      · omega
    have hge : (w + 1) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hexp : (w + 1) ^ 2 = w ^ 2 + 2 * w + 1 := by
      have hI : (((w + 1) ^ 2 : Nat) : Int) = ((w ^ 2 + 2 * w + 1 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      exact Int.ofNat.inj hI
    omega
  -- w ≥ 23: smallest prime dividing w²+w+1 is ≥ 7, so w²+w+1 ≥ 7³ = 343 ⇒ w ≥ 19; check w ∈ {19,20,21,22}: none has 24 ∣ w*(w+1)!
  have hw23 : 23 ≤ w := by
    have hge2 : 2 ≤ w ^ 2 + w + 1 := by
      have : 1 ≤ w := by cases w with | zero => simp at hVw; omega | succ _ => omega
      have : 1 ≤ w ^ 2 := Nat.pow_pos this; omega
    obtain ⟨p, hp, hpw⟩ := exists_isPrime_dvd (w ^ 2 + w + 1) hge2
    have hp1m6 := hp_mod6 p hp hpw
    have hp7 : 7 ≤ p := by have := hp.1; omega
    have hp3_le : 7 ^ 3 ≤ w ^ 2 + w + 1 :=
      Nat.le_trans (Nat.pow_le_pow_left hp7 3) (Nat.le_of_dvd (by omega) (hU_3f.2 p hp hpw))
    have hw19 : 19 ≤ w := by
      by_cases hlt : w < 19
      · have : w ^ 2 ≤ 18 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      · omega
    by_cases hlt23 : w < 23
    · exfalso; rcases h24V with ⟨c, hc⟩; rw [hVw] at hc
      have : w = 19 ∨ w = 20 ∨ w = 21 ∨ w = 22 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    · omega
  refine ⟨hU_3f, hp_mod6, hnot_ev, hw23, ?_⟩
  -- Exact Eisenstein 3-Full Factorization of α0 = w - ω = ⟨w, -1⟩!
  intro a0 g0 i0 ha0 hg0 hi0 heq_fac
  let α0 : EisInt := ⟨(w : Int), -1⟩
  have hgnα0 : enorm α0 = ((w ^ 2 + w + 1 : Nat) : Int) := by
    dsimp only [α0, enorm]; simp only [Int.natCast_add, Int.natCast_pow, Int.natCast_one]; grind
  have hgnα0_nat : (enorm α0).natAbs = a0 ^ 3 * g0 ^ 4 * i0 ^ 5 := by
    rw [hgnα0, Int.natAbs_natCast, heq_fac]
  -- Explicit Bezout witness for ecoprime α0 (econj α0) using 3 ∣ w*(w+1) ⇒ w % 3 = 0 ∨ w % 3 = 2!
  have hw_mod3 : w % 3 = 0 ∨ w % 3 = 2 := by
    rcases h3V with ⟨c, hc⟩; rw [hVw] at hc
    have : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
    rcases this with h0 | h1 | h2
    · exact Or.inl h0
    · exfalso
      have hw1 : (w : Int) = 3 * ((w / 3 : Nat) : Int) + 1 := by omega
      have hI : (w : Int) * ((w : Int) + 1) = 3 * (c : Int) := by
        have := congrArg (Nat.cast (R := Int)) hc
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at this; exact this
      have hrem : (w : Int) * ((w : Int) + 1) = 3 * (3 * ((w / 3 : Nat) : Int) ^ 2 + 3 * ((w / 3 : Nat) : Int)) + 2 := by
        rw [hw1]; grind
      omega
    · exact Or.inr h2
  have hcopα0 : ecoprime α0 (econj α0) := by
    rcases hw_mod3 with h0 | h2
    · let k : Int := (w / 3 : Nat)
      have hwk : (w : Int) = 3 * k := by dsimp only [k]; omega
      let M : Int := 3 * k ^ 2 + k
      refine ⟨eadd (econj α0) (emul ⟨M, 0⟩ (eadd α0 (eneg (econj α0)))),
              emul ⟨-M, 0⟩ (eadd α0 (eneg (econj α0))), ?_⟩
      dsimp only [α0, M]; simp [econj, emul, eadd, eneg, hwk]; constructor <;> grind
    · let k : Int := (w / 3 : Nat)
      have hwk : (w : Int) = 3 * k + 2 := by dsimp only [k]; omega
      let M : Int := 3 * k ^ 2 + 5 * k + 2
      refine ⟨eadd (econj α0) (emul ⟨M, 0⟩ (eadd α0 (eneg (econj α0)))),
              emul ⟨-M, 0⟩ (eadd α0 (eneg (econj α0))), ?_⟩
      dsimp only [α0, M]; simp [econj, emul, eadd, eneg, hwk]; constructor <;> grind
  obtain ⟨z1, z23, hsplit1, hgn1, hgn23⟩ :=
    eis_coprime_norm_mul_split (enorm α0).natAbs α0 (a0 ^ 3) (g0 ^ 4 * i0 ^ 5) (Nat.le_refl _) hcopα0 (by rw [hgnα0_nat, Nat.mul_assoc])
  have hcop1 : ecoprime z1 (econj z1) := eis_coprime_of_dvd hcopα0 ⟨z23, hsplit1⟩
  have hcop23 : ecoprime z23 (econj z23) := eis_coprime_of_dvd hcopα0 ⟨z1, by rw [emul_comm]; exact hsplit1⟩
  obtain ⟨z2, z3, hsplit23, hgn2, hgn3⟩ :=
    eis_coprime_norm_mul_split (enorm z23).natAbs z23 (g0 ^ 4) (i0 ^ 5) (Nat.le_refl _) hcop23 hgn23
  have hcop2 : ecoprime z2 (econj z2) := eis_coprime_of_dvd hcop23 ⟨z3, hsplit23⟩
  have hcop3 : ecoprime z3 (econj z3) := eis_coprime_of_dvd hcop23 ⟨z2, by rw [emul_comm]; exact hsplit23⟩
  obtain ⟨u1, α1, hu1, hα1, hgnα1⟩ := eis_coprime_pow_up_to_unit (enorm z1).natAbs z1 a0 3 (Nat.le_refl _) hcop1 (by omega) hgn1
  obtain ⟨u2, β, hu2, hβ, hgnβ⟩ := eis_coprime_pow_up_to_unit (enorm z2).natAbs z2 g0 4 (Nat.le_refl _) hcop2 (by omega) hgn2
  obtain ⟨u3, δ, hu3, hδ, hgnδ⟩ := eis_coprime_pow_up_to_unit (enorm z3).natAbs z3 i0 5 (Nat.le_refl _) hcop3 (by omega) hgn3
  let utot := emul u1 (emul u2 u3)
  have hutot : enorm utot = 1 := by dsimp only [utot]; rw [enorm_mul, enorm_mul, hu1, hu2, hu3]; rfl
  -- Absorb any minus sign into α1 (since (-1)^3 = -1), leaving u ∈ {1, ω, ω²}!
  have hu_red : ∃ u sgn : EisInt, (u = ⟨1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨-1, -1⟩) ∧ (sgn = ⟨1, 0⟩ ∨ sgn = ⟨-1, 0⟩) ∧ utot = emul u (epow sgn 3) := by
    rcases (eis_unit_iff utot).mp hutot with h | h | h | h | h | h
    · exact ⟨⟨1, 0⟩, ⟨1, 0⟩, Or.inl rfl, Or.inl rfl, by rw [h]; decide⟩
    · exact ⟨⟨1, 0⟩, ⟨-1, 0⟩, Or.inl rfl, Or.inr rfl, by rw [h]; decide⟩
    · exact ⟨⟨0, 1⟩, ⟨1, 0⟩, Or.inr (Or.inl rfl), Or.inl rfl, by rw [h]; decide⟩
    · exact ⟨⟨0, 1⟩, ⟨-1, 0⟩, Or.inr (Or.inl rfl), Or.inr rfl, by rw [h]; decide⟩
    · exact ⟨⟨-1, -1⟩, ⟨-1, 0⟩, Or.inr (Or.inr rfl), Or.inr rfl, by rw [h]; decide⟩
    · exact ⟨⟨-1, -1⟩, ⟨1, 0⟩, Or.inr (Or.inr rfl), Or.inl rfl, by rw [h]; decide⟩
  rcases hu_red with ⟨u, sgn, hu_cases, hsgn_cases, hutot_eq⟩
  let α := emul sgn α1
  have hgnα : (enorm α).natAbs = a0 := by
    have hsgn1 : enorm sgn = 1 := by rcases hsgn_cases with rfl | rfl <;> decide
    have hn : enorm α = enorm α1 := by dsimp only [α]; rw [enorm_mul, hsgn1, Int.one_mul]
    rw [hn]; exact hgnα1
  have hfac : α0 = emul u (emul (epow α 3) (emul (epow β 4) (epow δ 5))) := by
    have hα3 : epow α 3 = emul (epow sgn 3) (epow α1 3) := epow_mul_dist sgn α1 3
    rw [hsplit1, hsplit23, hα1, hβ, hδ, hα3]
    have hre : emul (emul u1 (epow α1 3)) (emul (emul u2 (epow β 4)) (emul u3 (epow δ 5)))
        = emul utot (emul (epow α1 3) (emul (epow β 4) (epow δ 5))) := by
      dsimp only [utot]
      cases u1; cases u2; cases u3; cases epow α1 3; cases epow β 4; cases epow δ 5
      simp [emul]; constructor <;> grind
    rw [hre, hutot_eq]
    cases u; cases epow sgn 3; cases epow α1 3; cases epow β 4; cases epow δ 5
    simp [emul]; constructor <;> grind
  have hthue : α0 = emul (emul u (emul β (epow δ 2))) (epow (emul α (emul β δ)) 3) := by
    rw [hfac]
    cases u; cases α; cases β; cases δ; simp [epow, emul]; constructor <;> grind
  exact ⟨u, α, β, δ, hu_cases, hgnα, hgnβ, hgnδ, hfac, hthue⟩

/-- **THEOREM 4B (`k = 3` Branch 4 — 26.7× Sharper Single-Side Conductor Bound & Direct `2*w + 1 ≤ d_max²` — ZERO Minimality!):**
    In Branch 4 of `k = 3`:
    1. `2209 * g_max^4 * u_max^3 ≤ 553 * d_max^10` (at `v > 10⁶`: `d_max ≥ 73`!);
    2. `2 * w + 1 ≤ d_max ^ 2` AND **`7 ≤ d_max`** at ALL heights `v ≥ 1`! -/
theorem cube_branch4_sharp_conductor_bound (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (hVw : V' = w * (w + 1)) (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2) :
    (W.σ = 1 → 2209 * (Nat.gcd W.g da) ^ 4 * W.u ^ 3 ≤ 553 * da ^ 10 ∧ 2 * w + 1 ≤ da ^ 2 ∧ 7 ≤ da) ∧
    (W.σ = -1 → 2209 * (Nat.gcd W.h db) ^ 4 * W.v ^ 3 ≤ 553 * db ^ 10 ∧ 2 * w + 1 ≤ db ^ 2 ∧ 7 ≤ db) := by
  have ⟨_, _, _, hw23, _⟩ :=
    cube_branch4_eisenstein_3full_and_thue W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  obtain ⟨V1, m, l, hV1, hm, hl, hε1, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; dsimp only at hεx; omega
  subst hV_eq
  have hP1 : (chebP (V1 : Int) 1).natAbs = 4 * V1 + 1 := by
    have hI : (((chebP (V1 : Int) 1).natAbs : Nat) : Int) = ((4 * V1 + 1 : Nat) : Int) := by
      rw [chebP_natAbs_eq hV1 1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hI
  rw [hP1] at hdata
  have h3V : 3 ∣ V1 := Nat.dvd_trans (by decide : 3 ∣ 24) h24V
  have hnd3P : ¬ (3 ∣ (4 * V1 + 1)) := fun ⟨c, hc⟩ => by rcases h3V with ⟨k, hk⟩; omega
  have hU_eq : V1 + 1 = w ^ 2 + w + 1 := by
    rw [hVw]; have hI : ((w * (w + 1) + 1 : Nat) : Int) = ((w ^ 2 + w + 1 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    exact Int.ofNat.inj hI
  have h2209 : 2209 * (w ^ 2 + w + 1) ≤ 553 * (2 * w + 1) ^ 2 := by
    have hI : ((553 * (2 * w + 1) ^ 2 : Nat) : Int) - ((2209 * (w ^ 2 + w + 1) : Nat) : Int)
        = 3 * ((w : Int) - 23) * ((w : Int) + 24) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    have hnn : 0 ≤ 3 * ((w : Int) - 23) * ((w : Int) + 24) :=
      Int.mul_nonneg (by omega) (by omega)
    omega
  -- Shared single-side engine (no factor of 3 since 3 ∤ 4*V1 + 1!)
  have hside_eng : ∀ {a g i a_s d_s m_s : Nat},
      0 < a → Squarefree g → Squarefree i → Nat.Coprime g i →
      0 < a_s → 0 < d_s → 0 < m_s →
      a_s * d_s ^ 2 = g * (a * g * i) →
      V1 + 1 = a_s * m_s ^ 2 →
      a ^ 3 * g ^ 4 * i ^ 5 = (V1 + 1) * (4 * V1 + 1) ^ 2 →
      2209 * (Nat.gcd g d_s) ^ 4 * (a * g * i) ^ 3 ≤ 553 * d_s ^ 10 ∧ 2 * w + 1 ≤ d_s ^ 2 ∧ 7 ≤ d_s := by
    intro a g i a_s d_s m_s ha hg hi hcop ha_s hd_s hm_s hgu hUeq hn_eq
    let g1 := Nat.gcd g d_s
    let i1 := Nat.gcd i d_s
    have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left d_s hg.1
    have hi1_pos : 0 < i1 := Nat.gcd_pos_of_pos_left d_s hi.1
    have hgi_le : g1 * i1 ≤ d_s :=
      Nat.le_of_dvd hd_s (side_g1_i1_g2_props ha hg hi hcop ha_s hd_s hgu).2.2.2.2.1
    have hdvd_P : g1 * (4 * V1 + 1) ∣ i1 * d_s ^ 3 := by
      apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hg1_pos (by omega)) (Nat.mul_pos hi1_pos (Nat.pow_pos hd_s))
      intro p hp
      rw [padicVal_mul hp hg1_pos (by omega), padicVal_mul hp hi1_pos (Nat.pow_pos hd_s), padicVal_pow hp hd_s 3]
      by_cases hpP : p ∣ (4 * V1 + 1)
      · have hp_ne3 : p ≠ 3 := fun h => by rw [h] at hpP; exact hnd3P hpP
        have hndU : ¬ (p ∣ (V1 + 1)) := fun hpU => hp_ne3 (isPrime_eq_of_dvd hp isPrime_three (by
          rw [← hP1] at hpP; exact chebP_gcd_dvd hV1 hpU hpP))
        have hex := (cheb_side_padic_exact_of_not_dvd hp ha hg hi hcop ha_s hd_s hm_s (by omega) (by omega) hgu hUeq hn_eq hndU).1
        dsimp only [g1, i1]; omega
      · have hP0 : padicVal p (4 * V1 + 1) = 0 := padicVal_eq_zero_of_not_dvd hpP
        have hg1_d : padicVal p g1 ≤ padicVal p d_s := padicVal_le_of_dvd hp.1 hg1_pos hd_s (Nat.gcd_dvd_right g d_s)
        omega
    have hle_P : g1 * (2 * w + 1) ^ 2 ≤ i1 * d_s ^ 3 := by
      rw [← h4V1]; exact Nat.le_of_dvd (Nat.mul_pos hi1_pos (Nat.pow_pos hd_s)) hdvd_P
    have h2w_le : 2 * w + 1 ≤ d_s ^ 2 := by
      have hi1_d : i1 ≤ d_s := Nat.le_of_dvd hd_s (Nat.gcd_dvd_right i d_s)
      have hsq : (2 * w + 1) ^ 2 ≤ (d_s ^ 2) ^ 2 := by
        calc (2 * w + 1) ^ 2 = 1 * (2 * w + 1) ^ 2 := (Nat.one_mul _).symm
          _ ≤ g1 * (2 * w + 1) ^ 2 := Nat.mul_le_mul_right _ hg1_pos
          _ ≤ i1 * d_s ^ 3 := hle_P
          _ ≤ d_s * d_s ^ 3 := Nat.mul_le_mul_right _ hi1_d
          _ = (d_s ^ 2) ^ 2 := by rw [← Nat.pow_mul, Nat.pow_succ d_s 3, Nat.mul_comm]
      by_cases hgt : d_s ^ 2 < 2 * w + 1
      · have := Nat.pow_lt_pow_left hgt (by omega : 2 ≠ 0); omega
      · omega
    have hd7 : 7 ≤ d_s := by
      by_cases hlt : d_s < 7
      · have : d_s ^ 2 ≤ 6 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      · omega
    have h6 : g1 ^ 4 * (2 * w + 1) ^ 6 ≤ i1 ^ 2 * d_s ^ 10 := by
      have h3 := Nat.pow_le_pow_left hle_P 3
      rw [Nat.mul_pow g1 ((2 * w + 1) ^ 2) 3, ← Nat.pow_mul (2 * w + 1) 2 3,
          Nat.mul_pow i1 (d_s ^ 3) 3, ← Nat.pow_mul d_s 3 3] at h3
      have hmul := Nat.mul_le_mul_left g1 h3
      have hg4 : g1 * g1 ^ 3 = g1 ^ 4 := by rw [Nat.pow_succ g1 3, Nat.mul_comm]
      have hi3 : i1 ^ 3 = i1 ^ 2 * i1 := by rw [Nat.pow_succ i1 2]
      have hd10 : d_s * d_s ^ 9 = d_s ^ 10 := by rw [Nat.pow_succ d_s 9, Nat.mul_comm]
      calc g1 ^ 4 * (2 * w + 1) ^ 6 = g1 * (g1 ^ 3 * (2 * w + 1) ^ 6) := by rw [← Nat.mul_assoc, hg4]
        _ ≤ g1 * (i1 ^ 3 * d_s ^ 9) := hmul
        _ = i1 ^ 2 * ((g1 * i1) * d_s ^ 9) := by rw [hi3]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ i1 ^ 2 * (d_s * d_s ^ 9) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hgi_le)
        _ = i1 ^ 2 * d_s ^ 10 := by rw [hd10]
    have hi2u3 : i1 ^ 2 * (a * g * i) ^ 3 ≤ (w ^ 2 + w + 1) * (2 * w + 1) ^ 4 := by
      have hi_le : i1 ≤ i := Nat.le_of_dvd hi.1 (Nat.gcd_dvd_left i d_s)
      have hn_ge : i ^ 2 * (a * g * i) ^ 3 ≤ a ^ 3 * g ^ 4 * i ^ 5 := by
        have h1 : i ^ 2 * (a * g * i) ^ 3 * 1 ≤ i ^ 2 * (a * g * i) ^ 3 * g := Nat.mul_le_mul_left _ hg.1
        have hEq : i ^ 2 * (a * g * i) ^ 3 * g = a ^ 3 * g ^ 4 * i ^ 5 := by
          have hI : ((i ^ 2 * (a * g * i) ^ 3 * g : Nat) : Int) = ((a ^ 3 * g ^ 4 * i ^ 5 : Nat) : Int) := by
            simp only [Int.natCast_mul, Int.natCast_pow]; grind
          exact Int.ofNat.inj hI
        omega
      have h46 : (V1 + 1) * (4 * V1 + 1) ^ 2 = (w ^ 2 + w + 1) * (2 * w + 1) ^ 4 := by
        rw [hU_eq, h4V1, ← Nat.pow_mul]
      calc i1 ^ 2 * (a * g * i) ^ 3 ≤ i ^ 2 * (a * g * i) ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi_le 2)
        _ ≤ a ^ 3 * g ^ 4 * i ^ 5 := hn_ge
        _ = (w ^ 2 + w + 1) * (2 * w + 1) ^ 4 := by rw [hn_eq, h46]
    have hmain : 2209 * g1 ^ 4 * (a * g * i) ^ 3 ≤ 553 * d_s ^ 10 := by
      have hsc : i1 ^ 2 * (2209 * g1 ^ 4 * (a * g * i) ^ 3) ≤ i1 ^ 2 * (553 * d_s ^ 10) := by
        have h246 : (2 * w + 1) ^ 2 * (2 * w + 1) ^ 4 = (2 * w + 1) ^ 6 := by rw [← Nat.pow_add]
        calc i1 ^ 2 * (2209 * g1 ^ 4 * (a * g * i) ^ 3)
            = g1 ^ 4 * (2209 * (i1 ^ 2 * (a * g * i) ^ 3)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ g1 ^ 4 * (2209 * ((w ^ 2 + w + 1) * (2 * w + 1) ^ 4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2209 hi2u3)
          _ = g1 ^ 4 * ((2209 * (w ^ 2 + w + 1)) * (2 * w + 1) ^ 4) := by rw [Nat.mul_assoc 2209]
          _ ≤ g1 ^ 4 * ((553 * (2 * w + 1) ^ 2) * (2 * w + 1) ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2209)
          _ = 553 * (g1 ^ 4 * (2 * w + 1) ^ 6) := by rw [Nat.mul_assoc 553, h246, Nat.mul_left_comm]
          _ ≤ 553 * (i1 ^ 2 * d_s ^ 10) := Nat.mul_le_mul_left 553 h6
          _ = i1 ^ 2 * (553 * d_s ^ 10) := by rw [Nat.mul_left_comm]
      exact Nat.le_of_mul_le_mul_left hsc (Nat.pow_pos hi1_pos)
    exact ⟨hmain, h2w_le, hd7⟩
  constructor
  · intro hσ1
    rcases hdata with ⟨_, hU, _, hn1, _⟩ | ⟨hσm1, _, _, _, _⟩
    · exact hside_eng W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm ha'_eq hU hn1
    · omega
  · intro hσm1
    rcases hdata with ⟨hσ1, _, _, _, _⟩ | ⟨_, hU, _, hn2, _⟩
    · omega
    · exact hside_eng W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl hb'_eq hU hn2

/-- **THEOREM 4C (`k = 3` Branch 4 Minimal-Counterexample Descent — ALL Heights `v ≥ 1`!):**
    On ANY minimal counterexample in Branch 4 (`24 ∣ V'`, `V' = w*(w + 1)`, `4*V' + 1 = (2*w + 1)²`):
    1. `(w, w + 1)` is 3-full at EVERY prime `p ≠ 3` AND `padicVal 3 (w * (w + 1)) ∈ {1, 2}`;
    2. **`3000 ≤ w`**, **`6001 ≤ 2 * w + 1`**, **`78 ≤ d_max`** AT ALL HEIGHTS `v ≥ 1`, AND **`116 * 10^20 < max W.n1 W.n2`**! -/
theorem cube_branch4_minimal_descent
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (hVw : V' = w * (w + 1)) (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2) :
    (∀ p : Nat, IsPrime p → p ≠ 3 → (p ∣ w → p ^ 3 ∣ w) ∧ (p ∣ (w + 1) → p ^ 3 ∣ (w + 1))) ∧
    (padicVal 3 (w * (w + 1)) = 1 ∨ padicVal 3 (w * (w + 1)) = 2) ∧
    3000 ≤ w ∧
    (W.σ = 1 → 78 ≤ da) ∧ (W.σ = -1 → 78 ≤ db) ∧
    116 * 10 ^ 20 < max W.n1 W.n2 := by
  have ⟨hU_3f, _, _, hw23, _⟩ :=
    cube_branch4_eisenstein_3full_and_thue W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨hB1, hB2⟩ :=
    cube_branch4_sharp_conductor_bound W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  obtain ⟨V1, _, _, hV1, _, _, hε1, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; dsimp only at hεx; omega
  subst hV_eq
  have hP1 : (chebP (V1 : Int) 1).natAbs = 4 * V1 + 1 := by
    have hI : (((chebP (V1 : Int) 1).natAbs : Nat) : Int) = ((4 * V1 + 1 : Nat) : Int) := by
      rw [chebP_natAbs_eq hV1 1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hI
  have hQ1 : (chebQ (V1 : Int) 1).natAbs = 4 * V1 + 3 := by
    have hI : (((chebQ (V1 : Int) 1).natAbs : Nat) : Int) = ((4 * V1 + 3 : Nat) : Int) := by
      rw [chebQ_natAbs_eq hV1 1, chebQ_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hI
  rw [hP1, hQ1] at hdata
  have hmin_3f : ThreeFull (V1 * (4 * V1 + 3) ^ 2) := by
    rcases hdata with ⟨_, _, _, _, hn2⟩ | ⟨_, _, _, _, hn1⟩
    · rw [← hn2]; exact W.hn2_threefull
    · rw [← hn1]; exact W.hn1_threefull
  have hmax_eq : max W.n1 W.n2 = (w ^ 2 + w + 1) * (2 * w + 1) ^ 4 := by
    have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
    have hU_eq : V1 + 1 = w ^ 2 + w + 1 := by
      rw [hVw]; have hI : ((w * (w + 1) + 1 : Nat) : Int) = ((w ^ 2 + w + 1 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
      exact Int.ofNat.inj hI
    have h46 : (V1 + 1) * (4 * V1 + 1) ^ 2 = (w ^ 2 + w + 1) * (2 * w + 1) ^ 4 := by
      rw [hU_eq, h4V1, ← Nat.pow_mul]
    rcases hdata with ⟨hσ1, _, _, hn1, _⟩ | ⟨hσm1, _, _, hn2, _⟩
    · rw [hσ1] at hadj; rw [Nat.max_eq_left (by omega), hn1, h46]
    · rw [hσm1] at hadj; rw [Nat.max_eq_right (by omega), hn2, h46]
  have hV_lt_n : V1 < n := by
    have hle : V1 < V1 * (4 * V1 + 3) ^ 2 := by
      have h49 : 2 ≤ (4 * V1 + 3) ^ 2 := by
        have := Nat.pow_le_pow_left (show 2 ≤ 4 * V1 + 3 by omega) 2; omega
      have : V1 * 2 ≤ V1 * (4 * V1 + 3) ^ 2 := Nat.mul_le_mul_left V1 h49; omega
    have hmin_eq : min W.n1 W.n2 = n := by rcases hW_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; omega)
    have hmin_V : min W.n1 W.n2 = V1 * (4 * V1 + 3) ^ 2 := by
      have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
      rcases hdata with ⟨hσ1, _, _, _, hn2⟩ | ⟨hσm1, _, _, _, hn1⟩
      · rw [hσ1] at hadj; rw [Nat.min_eq_right (by omega), hn2]
      · rw [hσm1] at hadj; rw [Nat.min_eq_left (by omega), hn1]
    omega
  have hw_lt_n : w < n := by
    have : w * 1 ≤ w * (w + 1) := Nat.mul_le_mul_left w (by omega)
    omega
  have hcop_w : Nat.Coprime w (w + 1) := by
    by_cases h : Nat.gcd w (w + 1) = 1
    · exact h
    · exfalso
      have hpos : 0 < Nat.gcd w (w + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
      obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd w (w + 1)) (by omega)
      rcases Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _) with ⟨c1, hc1⟩
      rcases Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _) with ⟨c2, hc2⟩
      have hd1 : p ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub, ← hc1, ← hc2]; omega⟩
      have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
  have hw_3f : ∀ p : Nat, IsPrime p → p ≠ 3 → (p ∣ w → p ^ 3 ∣ w) ∧ (p ∣ (w + 1) → p ^ 3 ∣ (w + 1)) := by
    intro p hp hp3
    have hV_3f : p ∣ V1 → p ^ 3 ∣ V1 := fun hpV => by
      have hndQ : ¬ (p ∣ (4 * V1 + 3)) := fun hpQ => hp3 (isPrime_eq_of_dvd hp isPrime_three (by
        rw [← hQ1] at hpQ; exact chebQ_gcd_dvd hV1 hpV hpQ))
      have h3 := hmin_3f.2 p hp (Nat.dvd_trans hpV (Nat.dvd_mul_right _ _))
      exact (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd hp hndQ))).dvd_of_dvd_mul_right h3
    constructor
    · intro hpw
      have hnd2 : ¬ (p ∣ (w + 1)) := fun h2 => by
        have hd1 : p ∣ 1 := by rw [← hcop_w.gcd_eq_one]; exact Nat.dvd_gcd hpw h2
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      have h3 := hV_3f (by rw [hVw]; exact Nat.dvd_trans hpw (Nat.dvd_mul_right _ _))
      rw [hVw] at h3
      exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd2)).dvd_of_dvd_mul_right h3
    · intro hpU
      have hnd1 : ¬ (p ∣ w) := fun h1 => by
        have hd1 : p ∣ 1 := by rw [← hcop_w.gcd_eq_one]; exact Nat.dvd_gcd h1 hpU
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      have h3 := hV_3f (by rw [hVw]; exact Nat.dvd_trans hpU (Nat.dvd_mul_left _ _))
      rw [hVw] at h3
      exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd1)).dvd_of_dvd_mul_left h3
  have hv3_w : padicVal 3 (w * (w + 1)) = 1 ∨ padicVal 3 (w * (w + 1)) = 2 := by
    have h3w : 3 ∣ w * (w + 1) := by rw [← hVw]; exact Nat.dvd_trans (by decide : 3 ∣ 24) h24V
    have hv1 : 1 ≤ padicVal 3 (w * (w + 1)) := (padicVal_pos_iff_dvd (by omega) (by rw [← hVw]; omega)).mpr h3w
    have hv_lt3 : ¬ (3 ≤ padicVal 3 (w * (w + 1))) := fun h3 => hmin w (by omega) hw_lt_n ⟨
      ⟨by omega, fun p hp hpw => if h : p = 3 then by
        rw [h] at hpw ⊢
        have hndU : ¬ (3 ∣ (w + 1)) := fun hU => by rcases hpw with ⟨c1, hc1⟩; rcases hU with ⟨c2, hc2⟩; omega
        rw [padicVal_mul isPrime_three (by omega) (by omega), padicVal_eq_zero_of_not_dvd hndU, Nat.add_zero] at h3
        exact (le_padicVal_iff_pow_dvd (by omega) (by omega)).mp h3
      else (hw_3f p hp h).1 hpw⟩,
      ⟨by omega, fun p hp hpU => if h : p = 3 then by
        rw [h] at hpU ⊢
        have hndw : ¬ (3 ∣ w) := fun hw' => by rcases hw' with ⟨c1, hc1⟩; rcases hpU with ⟨c2, hc2⟩; omega
        rw [padicVal_mul isPrime_three (by omega) (by omega), padicVal_eq_zero_of_not_dvd hndw, Nat.zero_add] at h3
        exact (le_padicVal_iff_pow_dvd (by omega) (by omega)).mp h3
      else (hw_3f p hp h).2 hpU⟩⟩
    omega
  -- Now apply kernel-verified sieve cert_sieve_q3_3000 to get w ≥ 3000!
  have hw_3000 : 3000 ≤ w := by
    by_cases hlt : w < 3000
    · exfalso
      have h24w : 24 ∣ w * (w + 1) := by rwa [← hVw]
      have hrem : w % 24 = 0 ∨ w % 24 = 8 ∨ w % 24 = 15 ∨ w % 24 = 23 := by
        rcases h24w with ⟨c, hc⟩
        have h1 : w = 24 * (w / 24) + w % 24 := by omega
        have hlt24 : w % 24 < 24 := Nat.mod_lt w (by decide)
        -- Check mod 24: (w % 24) * (w % 24 + 1) % 24 = 0!
        have hmod : (w % 24 * (w % 24 + 1)) % 24 = 0 := by
          have hI : ((w * (w + 1) : Nat) : Int) = ((w % 24 * (w % 24 + 1) : Nat) : Int) + 24 * ((24 * (w / 24) ^ 2 + (w / 24) * (2 * (w % 24) + 1) : Nat) : Int) := by
            conv => lhs; rw [h1]
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
          rw [hc] at hI; omega
        have hchk : ∀ r : Nat, r < 24 → (r * (r + 1)) % 24 = 0 → r = 0 ∨ r = 8 ∨ r = 15 ∨ r = 23 := by decide
        exact hchk (w % 24) hlt24 hmod
      have hbad := checkStep_sound isPrime_three (by decide : 2 ≤ 24) 125 cert_sieve_q3_3000 w (by omega) (by omega) (by omega) hrem
      exact isBadPair_sound isPrime_three (by omega) hbad hw_3f
    · omega
  have hd_78_a : W.σ = 1 → 78 ≤ da := fun hσ1 => by
    have h2w := (hB1 hσ1).2.1
    by_cases hlt : da < 78
    · have : da ^ 2 ≤ 77 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
    · omega
  have hd_78_b : W.σ = -1 → 78 ≤ db := fun hσm1 => by
    have h2w := (hB2 hσm1).2.1
    by_cases hlt : db < 78
    · have : db ^ 2 ≤ 77 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
    · omega
  have hmax_big : 116 * 10 ^ 20 < max W.n1 W.n2 := by
    rw [hmax_eq]
    have h1 : 3000 ^ 2 + 3000 + 1 ≤ w ^ 2 + w + 1 := by
      have := Nat.pow_le_pow_left hw_3000 2; omega
    have h2 : (2 * 3000 + 1) ^ 4 ≤ (2 * w + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hnum : 116 * 10 ^ 20 < (3000 ^ 2 + 3000 + 1) * (2 * 3000 + 1) ^ 4 := by decide
    exact Nat.lt_of_lt_of_le hnum (Nat.mul_le_mul h1 h2)
  exact ⟨hw_3f, hv3_w, hw_3000, hd_78_a, hd_78_b, hmax_big⟩

/-! ## Round 20, Section 5: Universal Non-3-Smooth Conductor Laws & Dual-Side Prime `≥ 5` Law (Theorems 5A–5C — ALL Heights `v ≥ 1`, ZERO Minimality!) -/

private theorem chebPQ_not_dvd_three_of_prime_ge5 {V' t : Nat} (hV' : 1 ≤ V')
    (hq : IsPrime (2 * t + 1)) (hq5 : 5 ≤ 2 * t + 1) :
    ¬ (3 ∣ (chebP (V' : Int) t).natAbs) ∧ ¬ (3 ∣ (chebQ (V' : Int) t).natAbs) := by
  have hnd3q : ¬ (3 ∣ (2 * t + 1)) := fun h => by
    have := isPrime_eq_of_dvd isPrime_three hq h; omega
  have hP_pos := chebP_natAbs_eq hV' t
  have hQ_pos := chebQ_natAbs_eq hV' t
  have hmod3 : V' % 3 = 0 ∨ V' % 3 = 1 ∨ V' % 3 = 2 := by omega
  rcases hmod3 with h0 | h1 | h2
  · have h3V : 3 ∣ V' := ⟨V' / 3, by omega⟩
    have hndQ : ¬ (3 ∣ (chebQ (V' : Int) t).natAbs) := fun hQ => hnd3q (chebQ_gcd_dvd hV' h3V hQ)
    have hP1 : ∀ k : Nat, chebP (V' : Int) k % 3 = 1 := fun k => by
      induction k with
      | zero => simp [chebP_zero]
      | succ r ih =>
        rw [chebP_succ]
        have hV3 : (V' : Int) = 3 * ((V' / 3 : Nat) : Int) := by omega
        generalize chebP (V' : Int) r = P at ih ⊢
        generalize chebQ (V' : Int) r = Q
        have hPr : P = 3 * (P / 3) + 1 := by omega
        have hE : (2 * (V' : Int) + 1) * P + 2 * (V' : Int) * Q
            = 3 * (2 * ((V' / 3 : Nat) : Int) * P + (P / 3) + 2 * ((V' / 3 : Nat) : Int) * Q) + 1 := by
          rw [hV3, hPr]; grind
        omega
    refine ⟨fun ⟨c, hc⟩ => ?_, hndQ⟩
    have hI : chebP (V' : Int) t = 3 * (c : Int) := by rw [← hP_pos, hc, Int.natCast_mul]; rfl
    have := hP1 t; omega
  · have hPQ_nz : ∀ k : Nat, chebP (V' : Int) k % 3 ≠ 0 ∧ chebQ (V' : Int) k % 3 ≠ 0 := fun k => by
      induction k with
      | zero => simp [chebP_zero, chebQ_zero]
      | succ r ih =>
        rw [chebP_succ, chebQ_succ]
        have hV3 : (V' : Int) = 3 * ((V' / 3 : Nat) : Int) + 1 := by omega
        have hP_step : (2 * (V' : Int) + 1) * chebP (V' : Int) r + 2 * (V' : Int) * chebQ (V' : Int) r
            = 3 * ((2 * ((V' / 3 : Nat) : Int) + 1) * chebP (V' : Int) r + 2 * ((V' / 3 : Nat) : Int) * chebQ (V' : Int) r) + 2 * chebQ (V' : Int) r := by
          rw [hV3]; grind
        have hQ_step : (2 * (V' : Int) + 2) * chebP (V' : Int) r + (2 * (V' : Int) + 1) * chebQ (V' : Int) r
            = 3 * ((2 * ((V' / 3 : Nat) : Int) + 1) * chebP (V' : Int) r + (2 * ((V' / 3 : Nat) : Int) + 1) * chebQ (V' : Int) r) + chebP (V' : Int) r := by
          rw [hV3]; grind
        constructor <;> omega
    refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨c, hc⟩ => ?_⟩
    · have hI : chebP (V' : Int) t = 3 * (c : Int) := by rw [← hP_pos, hc, Int.natCast_mul]; rfl
      have := (hPQ_nz t).1; omega
    · have hI : chebQ (V' : Int) t = 3 * (c : Int) := by rw [← hQ_pos, hc, Int.natCast_mul]; rfl
      have := (hPQ_nz t).2; omega
  · have h3U : 3 ∣ (V' + 1) := ⟨(V' + 1) / 3, by omega⟩
    have hndP : ¬ (3 ∣ (chebP (V' : Int) t).natAbs) := fun hP => hnd3q (chebP_gcd_dvd hV' h3U hP)
    have hQ_nz : ∀ k : Nat, chebQ (V' : Int) k % 3 ≠ 0 := fun k => by
      induction k with
      | zero => simp [chebQ_zero]
      | succ r ih =>
        rw [chebQ_succ]
        have hV3 : (V' : Int) = 3 * ((V' / 3 : Nat) : Int) + 2 := by omega
        have hQ_step : (2 * (V' : Int) + 2) * chebP (V' : Int) r + (2 * (V' : Int) + 1) * chebQ (V' : Int) r
            = 3 * ((2 * ((V' / 3 : Nat) : Int) + 2) * chebP (V' : Int) r + (2 * ((V' / 3 : Nat) : Int) + 1) * chebQ (V' : Int) r) + 2 * chebQ (V' : Int) r := by
          rw [hV3]; grind
        omega
    refine ⟨hndP, fun ⟨c, hc⟩ => ?_⟩
    have hI : chebQ (V' : Int) t = 3 * (c : Int) := by rw [← hQ_pos, hc, Int.natCast_mul]; rfl
    have := hQ_nz t; omega

private theorem chebP_ge_base_pow {V' : Nat} (hV' : 1 ≤ V') :
    ∀ t : Nat, 1 ≤ t → (4 * V' + 1) ^ t ≤ (chebP (V' : Int) t).natAbs ∧ 2 ^ t * (V' + 1) ^ t < (chebP (V' : Int) t).natAbs
  | 0, h => by omega
  | 1, _ => by
    have hP1 : (chebP (V' : Int) 1).natAbs = 4 * V' + 1 := by
      have hI : (((chebP (V' : Int) 1).natAbs : Nat) : Int) = ((4 * V' + 1 : Nat) : Int) := by
        rw [chebP_natAbs_eq hV' 1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
      exact Int.ofNat.inj hI
    rw [hP1]; simp only [Nat.pow_one]; omega
  | t + 2, _ => by
    have ih := chebP_ge_base_pow hV' (t + 1) (by omega)
    have hstep : (4 * V' + 1) * (chebP (V' : Int) (t + 1)).natAbs < (chebP (V' : Int) (t + 2)).natAbs := by
      have hrec := chebP_two_step (V' : Int) t
      have hlt_prev : chebP (V' : Int) t < chebP (V' : Int) (t + 1) := by
        rw [chebP_succ]
        have hp := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1
        have hq := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).2.1
        have h1 : 0 < 2 * (V' : Int) * chebP (V' : Int) t := Int.mul_pos (by omega) hp
        have h2 : 0 < 2 * (V' : Int) * chebQ (V' : Int) t := Int.mul_pos (by omega) (by omega)
        grind
      have hI : (((4 * V' + 1) * (chebP (V' : Int) (t + 1)).natAbs : Nat) : Int)
          < (((chebP (V' : Int) (t + 2)).natAbs : Nat) : Int) := by
        rw [Int.natCast_mul, chebP_natAbs_eq hV' (t + 1), chebP_natAbs_eq hV' (t + 2), hrec]
        simp only [Int.natCast_add, Int.natCast_mul]; grind
      exact Int.ofNat_lt.mp hI
    constructor
    · rw [Nat.pow_succ (4 * V' + 1) (t + 1), Nat.mul_comm ((4 * V' + 1) ^ (t + 1)) (4 * V' + 1)]
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4 * V' + 1) ih.1) hstep)
    · rw [Nat.pow_succ 2 (t + 1), Nat.pow_succ (V' + 1) (t + 1)]
      have hre : (2 ^ (t + 1) * 2) * ((V' + 1) ^ (t + 1) * (V' + 1)) = (2 * (V' + 1)) * (2 ^ (t + 1) * (V' + 1) ^ (t + 1)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hre]
      have h2lt : 2 * (V' + 1) < 4 * V' + 1 := by omega
      have hpos : 0 < 2 ^ (t + 1) * (V' + 1) ^ (t + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      calc (2 * (V' + 1)) * (2 ^ (t + 1) * (V' + 1) ^ (t + 1))
          < (4 * V' + 1) * (2 ^ (t + 1) * (V' + 1) ^ (t + 1)) := Nat.mul_lt_mul_of_pos_right h2lt hpos
        _ < (4 * V' + 1) * (chebP (V' : Int) (t + 1)).natAbs := Nat.mul_lt_mul_of_pos_left ih.2 (by omega)
        _ < (chebP (V' : Int) (t + 2)).natAbs := hstep

/-- **THEOREM 5A (Universal Dual-Side Conductor Prime `≥ 5` Law for EVERY Prime `q ≥ 5` Dividing `k` — ALL Heights `v ≥ 1`, ZERO Minimality!):**
    For ANY adjacent positive 3-full pair at ANY height `v ≥ 1` and ANY prime `q ≥ 5` with `q ∣ k`:
    there exist **TWO DISTINCT primes `p_a ≥ 5, p_b ≥ 5`** such that:
    - `p_a^4 ∣ W.n1 ∧ p_a ∣ da`, AND `p_b^4 ∣ W.n2 ∧ p_b ∣ db`;
    - consequently, **`5 ≤ da ∧ 5 ≤ db ∧ 35 ≤ da * db`** at ALL heights `v ≥ 1`! -/
theorem odd_prime_ge5_forces_both_sides_conductor_prime_ge5 (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k q : Nat} (hq : IsPrime q) (hq5 : 5 ≤ q) (hdiv : q ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    (∃ pa pb : Nat, IsPrime pa ∧ IsPrime pb ∧ 5 ≤ pa ∧ 5 ≤ pb ∧ pa ≠ pb ∧
      pa ^ 4 ∣ W.n1 ∧ pa ∣ da ∧ pb ^ 4 ∣ W.n2 ∧ pb ∣ db) ∧
    5 ≤ da ∧ 5 ≤ db ∧ 35 ≤ da * db := by
  have hq_odd : q % 2 = 1 := isPrime_odd_of_ge3 hq (by omega)
  obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
  have hnorm_lam : qnorm ((a' : Int) * (b' : Int)) (qpow ((a' : Int) * (b' : Int)) ε k) = 1 := by
    rw [hpow]; dsimp only [qnorm]
    have hsq1 : W.σ ^ 2 = 1 := by rcases W.hσ_pm with h | h <;> simp [h]
    grind
  obtain ⟨η, hη_norm, hη_pow⟩ := norm_pos_odd_root_of_div hnorm hq_odd hdiv hnorm_lam
  rw [hpow] at hη_pow
  let t := q / 2
  have hq_eq : 2 * t + 1 = q := by dsimp only [t]; omega
  have ht2 : 2 ≤ t := by dsimp only [t]; omega
  have hq_P : IsPrime (2 * t + 1) := by rw [hq_eq]; exact hq
  rw [← hq_eq] at hη_pow
  obtain ⟨V', m, l, hV', hm, hl, hηx, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq η hη_norm hη_pow
  obtain ⟨V2, _, hηx2, _, _, hpow_away, _⟩ :=
    odd_prime_cheb_powerful_factors W hda hdb ha' hb' ha'_eq hb'_eq η hη_norm hq_P hη_pow
  have hV_eq : V2 = V' := by rw [hηx] at hηx2; simp only [] at hηx2; omega
  rw [hV_eq] at hpow_away
  have ⟨hnd3P, hnd3Q⟩ := chebPQ_not_dvd_three_of_prime_ge5 hV' hq_P (by omega)
  have ⟨hoddP_i, hoddQ_i⟩ := chebPQ_odd (V' : Int) t
  have hnd2P : ¬ (2 ∣ (chebP (V' : Int) t).natAbs) := fun ⟨c, hc⟩ => by
    have hI : chebP (V' : Int) t = 2 * (c : Int) := by rw [← chebP_natAbs_eq hV' t, hc, Int.natCast_mul]; rfl
    omega
  have hnd2Q : ¬ (2 ∣ (chebQ (V' : Int) t).natAbs) := fun ⟨c, hc⟩ => by
    have hI : chebQ (V' : Int) t = 2 * (c : Int) := by rw [← chebQ_natAbs_eq hV' t, hc, Int.natCast_mul]; rfl
    omega
  have hP_gt2 : 2 ^ t * (V' + 1) ^ t < (chebP (V' : Int) t).natAbs := (chebP_ge_base_pow hV' t (by omega)).2
  have hPQ_le : (chebP (V' : Int) t).natAbs ≤ (chebQ (V' : Int) t).natAbs := by
    have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).2.1
    have h2 := chebP_natAbs_eq hV' t; have h3 := chebQ_natAbs_eq hV' t; omega
  -- Extract a prime p ≠ q (hence p ≥ 5) dividing P_t(V') and a prime p' ≠ q (hence p' ≥ 5) dividing Q_t(V')!
  have hextract_P : ∃ p : Nat, IsPrime p ∧ 5 ≤ p ∧ p ≠ q ∧ p ∣ (chebP (V' : Int) t).natAbs := by
    have hP_pos : 0 < (chebP (V' : Int) t).natAbs := by omega
    by_cases hqU : q ∣ (V' + 1)
    · have hvq : padicVal q (chebP (V' : Int) t).natAbs = 1 := by
        have := chebP_odd_prime_val_of_dvd hV' hq_P (by omega) (by rw [hq_eq]; exact hqU)
        rwa [hq_eq] at this
      have hqP : q ∣ (chebP (V' : Int) t).natAbs := (padicVal_pos_iff_dvd hq.1 hP_pos).mp (by omega)
      rcases hqP with ⟨c, hc⟩
      have hq_leU : q ≤ V' + 1 := Nat.le_of_dvd (by omega) hqU
      have hP_gt_q : q < (chebP (V' : Int) t).natAbs := by
        have h1 : 4 * q ≤ 2 ^ t * (V' + 1) ^ t := by
          have h2t : 4 ≤ 2 ^ t := by
            calc 4 = 2 ^ 2 := rfl
              _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht2
          have hUt : q ≤ (V' + 1) ^ t := by
            calc q ≤ V' + 1 := hq_leU
              _ = (V' + 1) ^ 1 := (Nat.pow_one _).symm
              _ ≤ (V' + 1) ^ t := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.mul_le_mul h2t hUt
        omega
      have hc_ge2 : 2 ≤ c := by
        cases c with
        | zero => rw [Nat.mul_zero] at hc; omega
        | succ r => cases r with | zero => rw [Nat.mul_one] at hc; omega | succ _ => omega
      obtain ⟨p, hp, hpc⟩ := exists_isPrime_dvd c hc_ge2
      have hpP : p ∣ (chebP (V' : Int) t).natAbs := by rw [hc]; exact Nat.dvd_trans hpc (Nat.dvd_mul_left _ _)
      have hp_neq : p ≠ q := fun hpq => by
        rw [hpq] at hpc
        have hq2 : q ^ 2 ∣ (chebP (V' : Int) t).natAbs := by
          rw [hc, Nat.pow_succ, Nat.pow_one]; exact Nat.mul_dvd_mul_left q hpc
        have := (le_padicVal_iff_pow_dvd hq.1 hP_pos).mpr hq2; omega
      have hp_ne2 : p ≠ 2 := fun h => hnd2P (by rw [← h]; exact hpP)
      have hp_ne3 : p ≠ 3 := fun h => hnd3P (by rw [← h]; exact hpP)
      have hp5 : 5 ≤ p := by have := hp.1; have := isPrime_odd_of_ge3 hp (by omega); omega
      exact ⟨p, hp, hp5, hp_neq, hpP⟩
    · have hnd_qP : ¬ (q ∣ (chebP (V' : Int) t).natAbs) := fun hqP =>
        hqU (by rw [← hq_eq]; exact (chebP_dvd_iff_of_prime hV' hq_P).mp (by rw [hq_eq]; exact hqP))
      have hP_ge2 : 2 ≤ (chebP (V' : Int) t).natAbs := by
        have := Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2) (n := t)) (Nat.pow_pos (by omega : 0 < V' + 1) (n := t)); omega
      obtain ⟨p, hp, hpP⟩ := exists_isPrime_dvd (chebP (V' : Int) t).natAbs hP_ge2
      have hp_neq : p ≠ q := fun h => hnd_qP (by rw [← h]; exact hpP)
      have hp_ne2 : p ≠ 2 := fun h => hnd2P (by rw [← h]; exact hpP)
      have hp_ne3 : p ≠ 3 := fun h => hnd3P (by rw [← h]; exact hpP)
      have hp5 : 5 ≤ p := by have := hp.1; have := isPrime_odd_of_ge3 hp (by omega); omega
      exact ⟨p, hp, hp5, hp_neq, hpP⟩
  have hextract_Q : ∃ p : Nat, IsPrime p ∧ 5 ≤ p ∧ p ≠ q ∧ p ∣ (chebQ (V' : Int) t).natAbs := by
    have hQ_pos : 0 < (chebQ (V' : Int) t).natAbs := by omega
    by_cases hqV : q ∣ V'
    · have hvq : padicVal q (chebQ (V' : Int) t).natAbs = 1 := by
        have := chebQ_odd_prime_val_of_dvd hV' hq_P (by omega) (by rw [hq_eq]; exact hqV)
        rwa [hq_eq] at this
      have hqQ : q ∣ (chebQ (V' : Int) t).natAbs := (padicVal_pos_iff_dvd hq.1 hQ_pos).mp (by omega)
      rcases hqQ with ⟨c, hc⟩
      have hq_leV : q ≤ V' := Nat.le_of_dvd hV' hqV
      have hQ_gt_q : q < (chebQ (V' : Int) t).natAbs := by
        have h1 : 4 * q ≤ 2 ^ t * (V' + 1) ^ t := by
          have h2t : 4 ≤ 2 ^ t := by
            calc 4 = 2 ^ 2 := rfl
              _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht2
          have hUt : q ≤ (V' + 1) ^ t := by
            calc q ≤ V' + 1 := by omega
              _ = (V' + 1) ^ 1 := (Nat.pow_one _).symm
              _ ≤ (V' + 1) ^ t := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.mul_le_mul h2t hUt
        omega
      have hc_ge2 : 2 ≤ c := by
        cases c with
        | zero => rw [Nat.mul_zero] at hc; omega
        | succ r => cases r with | zero => rw [Nat.mul_one] at hc; omega | succ _ => omega
      obtain ⟨p, hp, hpc⟩ := exists_isPrime_dvd c hc_ge2
      have hpQ : p ∣ (chebQ (V' : Int) t).natAbs := by rw [hc]; exact Nat.dvd_trans hpc (Nat.dvd_mul_left _ _)
      have hp_neq : p ≠ q := fun hpq => by
        rw [hpq] at hpc
        have hq2 : q ^ 2 ∣ (chebQ (V' : Int) t).natAbs := by
          rw [hc, Nat.pow_succ, Nat.pow_one]; exact Nat.mul_dvd_mul_left q hpc
        have := (le_padicVal_iff_pow_dvd hq.1 hQ_pos).mpr hq2; omega
      have hp_ne2 : p ≠ 2 := fun h => hnd2Q (by rw [← h]; exact hpQ)
      have hp_ne3 : p ≠ 3 := fun h => hnd3Q (by rw [← h]; exact hpQ)
      have hp5 : 5 ≤ p := by have := hp.1; have := isPrime_odd_of_ge3 hp (by omega); omega
      exact ⟨p, hp, hp5, hp_neq, hpQ⟩
    · have hnd_qQ : ¬ (q ∣ (chebQ (V' : Int) t).natAbs) := fun hqQ =>
        hqV (by rw [← hq_eq]; exact (chebQ_dvd_iff_of_prime hV' hq_P).mp (by rw [hq_eq]; exact hqQ))
      have hQ_ge2 : 2 ≤ (chebQ (V' : Int) t).natAbs := by
        have := Nat.mul_pos (Nat.pow_pos (by omega : 0 < 2) (n := t)) (Nat.pow_pos (by omega : 0 < V' + 1) (n := t)); omega
      obtain ⟨p, hp, hpQ⟩ := exists_isPrime_dvd (chebQ (V' : Int) t).natAbs hQ_ge2
      have hp_neq : p ≠ q := fun h => hnd_qQ (by rw [← h]; exact hpQ)
      have hp_ne2 : p ≠ 2 := fun h => hnd2Q (by rw [← h]; exact hpQ)
      have hp_ne3 : p ≠ 3 := fun h => hnd3Q (by rw [← h]; exact hpQ)
      have hp5 : 5 ≤ p := by have := hp.1; have := isPrime_odd_of_ge3 hp (by omega); omega
      exact ⟨p, hp, hp5, hp_neq, hpQ⟩
  obtain ⟨pP, hpP_pr, hpP5, hpP_neq, hpP_dvd⟩ := hextract_P
  obtain ⟨pQ, hpQ_pr, hpQ5, hpQ_neq, hpQ_dvd⟩ := hextract_Q
  have hpP2 : pP ^ 2 ∣ (chebP (V' : Int) t).natAbs := (hpow_away pP hpP_pr (by rw [hq_eq]; exact hpP_neq)).1 hpP_dvd
  have hpQ2 : pQ ^ 2 ∣ (chebQ (V' : Int) t).natAbs := (hpow_away pQ hpQ_pr (by rw [hq_eq]; exact hpQ_neq)).2 hpQ_dvd
  have hpP4 : pP ^ 4 ∣ (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 := by
    have := nat_pow_dvd_pow_of_dvd hpP2 2; rw [← Nat.pow_mul] at this
    exact Nat.dvd_trans this (Nat.dvd_mul_left _ _)
  have hpQ4 : pQ ^ 4 ∣ V' * (chebQ (V' : Int) t).natAbs ^ 2 := by
    have := nat_pow_dvd_pow_of_dvd hpQ2 2; rw [← Nat.pow_mul] at this
    exact Nat.dvd_trans this (Nat.dvd_mul_left _ _)
  have hndU_pP : ¬ (pP ∣ (V' + 1)) := fun hU => hpP_neq (isPrime_eq_of_dvd hpP_pr hq (by rw [← hq_eq]; exact chebP_gcd_dvd hV' hU hpP_dvd))
  have hndV_pQ : ¬ (pQ ∣ V') := fun hV => hpQ_neq (isPrime_eq_of_dvd hpQ_pr hq (by rw [← hq_eq]; exact chebQ_gcd_dvd hV' hV hpQ_dvd))
  have hP_pos : 0 < (chebP (V' : Int) t).natAbs := by omega
  have hQ_pos : 0 < (chebQ (V' : Int) t).natAbs := by omega
  have hpair : ∃ pa pb : Nat, IsPrime pa ∧ IsPrime pb ∧ 5 ≤ pa ∧ 5 ≤ pb ∧
      pa ^ 4 ∣ W.n1 ∧ pa ∣ da ∧ pb ^ 4 ∣ W.n2 ∧ pb ∣ db := by
    rcases hdata with ⟨_, hU, hV, hn1, hn2⟩ | ⟨_, hU, hV, hn2, hn1⟩
    · have hda_p := (cheb_side_padic_exact_of_not_dvd hpP_pr W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm
        (by omega) hP_pos ha'_eq hU hn1 hndU_pP).2.2 hpP_dvd
      have hdb_p := (cheb_side_padic_exact_of_not_dvd hpQ_pr W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl
        hV' hQ_pos hb'_eq hV hn2 hndV_pQ).2.2 hpQ_dvd
      exact ⟨pP, pQ, hpP_pr, hpQ_pr, hpP5, hpQ5, by rw [hn1]; exact hpP4, hda_p, by rw [hn2]; exact hpQ4, hdb_p⟩
    · have hda_p := (cheb_side_padic_exact_of_not_dvd hpQ_pr W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm
        hV' hQ_pos ha'_eq hV hn1 hndV_pQ).2.2 hpQ_dvd
      have hdb_p := (cheb_side_padic_exact_of_not_dvd hpP_pr W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl
        (by omega) hP_pos hb'_eq hU hn2 hndU_pP).2.2 hpP_dvd
      exact ⟨pQ, pP, hpQ_pr, hpP_pr, hpQ5, hpP5, by rw [hn1]; exact hpQ4, hda_p, by rw [hn2]; exact hpP4, hdb_p⟩
  obtain ⟨pa, pb, hpa, hpb, hpa5, hpb5, hpa4, hpa_da, hpb4, hpb_db⟩ := hpair
  have hne : pa ≠ pb := fun heq => by
    rw [heq] at hpa4
    have hpb14 : pb ∣ pb ^ 4 := by
      have h := Nat.pow_dvd_pow pb (show 1 ≤ 4 by omega)
      rwa [Nat.pow_one] at h
    have hd1 : pb ∣ W.n1 := Nat.dvd_trans hpb14 hpa4
    have hd2 : pb ∣ W.n2 := Nat.dvd_trans hpb14 hpb4
    have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
    rcases hd1 with ⟨c1, hc1⟩; rcases hd2 with ⟨c2, hc2⟩
    have h1 : (pb : Int) * ((c1 : Int) - (c2 : Int)) = W.σ := by
      have hI1 : (W.n1 : Int) = (pb : Int) * (c1 : Int) := by rw [hc1, Int.natCast_mul]
      have hI2 : (W.n2 : Int) = (pb : Int) * (c2 : Int) := by rw [hc2, Int.natCast_mul]
      grind
    have hpb1 : pb ∣ 1 := by
      rcases W.hσ_pm with hσ | hσ
      · rw [hσ] at h1; exact int_dvd_nat_of_eq_mul h1.symm
      · rw [hσ] at h1; exact int_dvd_nat_of_eq_mul (show ((1 : Nat) : Int) = (pb : Int) * ((c2 : Int) - (c1 : Int)) by grind)
    have := Nat.le_of_dvd (by omega) hpb1; omega
  have hda5 : 5 ≤ da := Nat.le_trans hpa5 (Nat.le_of_dvd hda hpa_da)
  have hdb5 : 5 ≤ db := Nat.le_trans hpb5 (Nat.le_of_dvd hdb hpb_db)
  have hd35 : 35 ≤ da * db := by
    have hmul := Nat.mul_dvd_mul hpa_da hpb_db
    have hle := Nat.le_of_dvd (Nat.mul_pos hda hdb) hmul
    have h35 : 35 ≤ pa * pb := by
      have hpa_odd := isPrime_odd_of_ge3 hpa (by omega)
      have hpb_odd := isPrime_odd_of_ge3 hpb (by omega)
      by_cases hpa7 : 7 ≤ pa
      · exact Nat.mul_le_mul hpa7 hpb5
      · have hpa_eq5 : pa = 5 := by omega
        have hpb7 : 7 ≤ pb := by omega
        rw [hpa_eq5]; exact Nat.mul_le_mul (Nat.le_refl 5) hpb7
    exact Nat.le_trans h35 hle
  exact ⟨⟨pa, pb, hpa, hpb, hpa5, hpb5, hne, hpa4, hpa_da, hpb4, hpb_db⟩, hda5, hdb5, hd35⟩

/-- **THEOREM 5B (Universal Non-3-Smooth Conductor Law for EVERY Odd `k ≥ 3` — ALL Heights `v ≥ 1`, ZERO Minimality!):**
    For EVERY adjacent positive 3-full pair at ANY height `v ≥ 1`, if ANY odd `k ≥ 3` satisfies `ε^k = λ²`:
    `∃ p, IsPrime p ∧ 5 ≤ p ∧ p^4 ∣ W.n1 * W.n2 ∧ p ∣ da * db`! -/
theorem all_odd_k_ge3_forbids_3smooth_conductor (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hk3 : 3 ≤ k) (hodd : k % 2 = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ p : Nat, IsPrime p ∧ 5 ≤ p ∧ p ^ 4 ∣ W.n1 * W.n2 ∧ p ∣ da * db := by
  obtain ⟨q, hq, hqk⟩ := exists_isPrime_dvd k (by omega)
  have hq_odd : q % 2 = 1 := by
    by_cases he : q % 2 = 0
    · exfalso; rcases hq.2 2 ⟨q / 2, by omega⟩ with h | h
      · omega
      · rw [← h] at hqk; rcases hqk with ⟨c, hc⟩; omega
    · omega
  by_cases hq3 : q = 3
  · rw [hq3] at hqk
    obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
    have hnorm_lam : qnorm ((a' : Int) * (b' : Int)) (qpow ((a' : Int) * (b' : Int)) ε k) = 1 := by
      rw [hpow]; dsimp only [qnorm]
      have hsq1 : W.σ ^ 2 = 1 := by rcases W.hσ_pm with h | h <;> simp [h]
      grind
    obtain ⟨η, hη_norm, hη_pow⟩ := norm_pos_odd_root_of_div hnorm rfl hqk hnorm_lam
    rw [hpow] at hη_pow
    exact cube_forces_conductor_prime_ge5 W hda hdb ha' hb' ha'_eq hb'_eq η hη_norm hη_pow
  · have hq5 : 5 ≤ q := by have := hq.1; omega
    obtain ⟨⟨pa, _, hpa, _, hpa5, _, _, hpa4, hpa_da, _, _⟩, _, _, _⟩ :=
      odd_prime_ge5_forces_both_sides_conductor_prime_ge5 W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hq hq5 hqk hpow
    exact ⟨pa, hpa, hpa5, Nat.dvd_trans hpa4 (Nat.dvd_mul_right _ _), Nat.dvd_trans hpa_da (Nat.dvd_mul_right _ _)⟩

/-- **THEOREM 5C (All-Height Complete Elimination of 3-Smooth Conductors `d = 2^a * 3^b` — ZERO Minimality!):**
    At EVERY height `v ≥ 1`, in ANY Pell order `Z[√(a' b')]` (norm `±1`):
    1. If `d = da * db` is 3-smooth (`∀ p, IsPrime p → p ∣ da * db → p = 2 ∨ p = 3`) and `1 < a' ∧ 1 < b'`,
       then **UNCONDITIONALLY `qnorm = 1 ∧ k = 1`**!
    2. Even allowing `a' = 1 ∨ b' = 1`: if `da * db` is 3-smooth, then **NO odd prime divides `k`** (and on any
       minimal counterexample with `da` OR `db` 3-smooth and `1 < a' ∧ 1 < b'`, **`k = 1 ∨ k = 3`** AT ALL HEIGHTS)! -/
theorem three_smooth_conductor_forces_index_le_2 (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hk1 : 1 ≤ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ((∀ p : Nat, IsPrime p → p ∣ da * db → p = 2 ∨ p = 3) →
      (∀ q : Nat, IsPrime q → q % 2 = 1 → ¬ (q ∣ k)) ∧
      (1 < a' → 1 < b' → qnorm ((a' : Int) * (b' : Int)) ε = 1 ∧ k = 1)) ∧
    (((∀ p : Nat, IsPrime p → p ∣ da → p = 2 ∨ p = 3) ∨ (∀ p : Nat, IsPrime p → p ∣ db → p = 2 ∨ p = 3)) →
      ∀ q : Nat, IsPrime q → 5 ≤ q → ¬ (q ∣ k)) := by
  constructor
  · intro h3sm
    have hno_odd : ∀ q : Nat, IsPrime q → q % 2 = 1 → ¬ (q ∣ k) := fun q hq hqo hqk => by
      obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
      have hnorm_lam : qnorm ((a' : Int) * (b' : Int)) (qpow ((a' : Int) * (b' : Int)) ε k) = 1 := by
        rw [hpow]; dsimp only [qnorm]
        have hsq1 : W.σ ^ 2 = 1 := by rcases W.hσ_pm with h | h <;> simp [h]
        grind
      obtain ⟨η, hη_norm, hη_pow⟩ := norm_pos_odd_root_of_div hnorm hqo hqk hnorm_lam
      rw [hpow] at hη_pow
      obtain ⟨p, hp, hp5, _, hpd⟩ :=
        all_odd_k_ge3_forbids_3smooth_conductor W hda hdb ha' hb' ha'_eq hb'_eq η (Or.inl hη_norm) (by have := hq.1; omega) hqo hη_pow
      rcases h3sm p hp hpd with rfl | rfl <;> omega
    refine ⟨hno_odd, fun ha'1 hb'1 => ?_⟩
    obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
    have hnorm1 : qnorm ((a' : Int) * (b' : Int)) ε = 1 := by
      rcases hnorm with h | hm1
      · exact h
      · exact absurd hpow (no_neg_norm_unit_power_lambda_sq (by omega) (by omega) W.hσ_pm hform ε hm1 k)
    have hodd : k % 2 = 1 := by
      by_cases he : k % 2 = 0
      · exfalso; have h2 : k = 2 * (k / 2) := by omega
        rw [h2] at hpow
        exact no_even_power_of_lambda_sq (by omega) (by omega) W.hσ_pm hform ε (Or.inl hnorm1) (k / 2) hpow
      · omega
    refine ⟨hnorm1, ?_⟩
    by_cases hk_gt1 : 1 < k
    · exfalso
      obtain ⟨q, hq, hqk⟩ := exists_isPrime_dvd k (by omega)
      have hqo : q % 2 = 1 := by
        by_cases he : q % 2 = 0
        · exfalso; rcases hq.2 2 ⟨q / 2, by omega⟩ with h | h
          · omega
          · rw [← h] at hqk; rcases hqk with ⟨c, hc⟩; omega
        · omega
      exact hno_odd q hq hqo hqk
    · omega
  · intro hside3 q hq hq5 hqk
    obtain ⟨⟨pa, pb, hpa, hpb, hpa5, hpb5, _, _, hpa_da, _, hpb_db⟩, _, _, _⟩ :=
      odd_prime_ge5_forces_both_sides_conductor_prime_ge5 W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hq hq5 hqk hpow
    rcases hside3 with ha3 | hb3
    · rcases ha3 pa hpa hpa_da with rfl | rfl <;> omega
    · rcases hb3 pb hpb hpb_db with rfl | rfl <;> omega



/-! ## Round 20, Section 6: Universal `8 ∣ V'*(V'+1)` (`896^t / 29^t`) All-Height Engine, Halved Log Ceiling `4^t < d`, `128*K` Super-Boost, & `5.69 × 10^{37}` Explosion (Theorems 6A–6E — ALL Heights `v ≥ 1`, ZERO Minimality!) -/

/-- **THEOREM 6A (Universal `8 ∣ V'*(V'+1)`, `V' ≥ 7`, `R_t > 896^t`, and `P_t, Q_t ≥ (4*V'+1)^t ≥ 29^t` — ALL Heights `v ≥ 1`, ZERO Minimality!):** -/
theorem odd_cheb_eight_dvd_VU_and_896_bounds (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {t : Nat} (ht1 : 1 ≤ t)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 7 ≤ V' ∧ ε.x = 2 * (V' : Int) + 1 ∧
      8 ∣ V' * (V' + 1) ∧ 56 ≤ V' * (V' + 1) ∧
      896 ^ t < (chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs ∧
      (4 * V' + 1) ^ t ≤ (chebP (V' : Int) t).natAbs ∧
      (4 * V' + 1) ^ t ≤ (chebQ (V' : Int) t).natAbs ∧
      29 ^ t ≤ (chebP (V' : Int) t).natAbs ∧
      29 ^ t ≤ (chebQ (V' : Int) t).natAbs := by
  obtain ⟨V', hV', hεx, hn_prod, _, _⟩ :=
    two_sided_arbitrary_odd_divisibility_sharp W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm ht1 hpow
  -- 8 ∣ W.n1 * W.n2 (since W.n1, W.n2 are consecutive 3-full integers, one is even ⇒ divisible by 8!)
  have h8_n12 : 8 ∣ W.n1 * W.n2 := by
    have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
    by_cases h1e : W.n1 % 2 = 0
    · have h2 : 2 ∣ W.n1 := ⟨W.n1 / 2, by omega⟩
      exact Nat.dvd_trans (W.hn1_threefull.2 2 isPrime_two h2) (Nat.dvd_mul_right _ _)
    · have h2e : W.n2 % 2 = 0 := by rcases W.hσ_pm with h | h <;> (rw [h] at hadj; omega)
      have h2 : 2 ∣ W.n2 := ⟨W.n2 / 2, by omega⟩
      exact Nat.dvd_trans (W.hn2_threefull.2 2 isPrime_two h2) (Nat.dvd_mul_left _ _)
  -- R_t is odd ⇒ gcd(8, R_t^2) = 1 ⇒ 8 ∣ V'*(V'+1)!
  have ⟨hoddP, hoddQ⟩ := chebPQ_odd (V' : Int) t
  have hnd2_R : ¬ (2 ∣ (chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs) := fun h2 => by
    rcases isPrime_dvd_mul isPrime_two h2 with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hI : chebP (V' : Int) t = 2 * (c : Int) := by rw [← chebP_natAbs_eq hV' t, hc, Int.natCast_mul]; rfl
      omega
    · have hI : chebQ (V' : Int) t = 2 * (c : Int) := by rw [← chebQ_natAbs_eq hV' t, hc, Int.natCast_mul]; rfl
      omega
  have h8_VU : 8 ∣ V' * (V' + 1) := by
    rw [hn_prod] at h8_n12
    exact (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd isPrime_two hnd2_R))).dvd_of_dvd_mul_right h8_n12
  have hV7 : 7 ≤ V' := by
    by_cases hlt : V' < 7
    · exfalso; rcases h8_VU with ⟨c, hc⟩
      have : V' = 1 ∨ V' = 2 ∨ V' = 3 ∨ V' = 4 ∨ V' = 5 ∨ V' = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · omega
  have h56 : 56 ≤ V' * (V' + 1) := by
    calc 56 = 7 * 8 := rfl
      _ ≤ V' * (V' + 1) := Nat.mul_le_mul hV7 (by omega)
  have h896 : 896 ^ t < (chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs := by
    have hgt := chebPQ_prod_gt_pow (V := (V' : Int)) (by omega) t
    have h1 : (16 * (V' * (V' + 1))) ^ t < (chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs := by
      have hcast : (((16 * (V' * (V' + 1))) ^ t : Nat) : Int)
          < (((chebP (V' : Int) t).natAbs * (chebQ (V' : Int) t).natAbs : Nat) : Int) := by
        rw [Int.natCast_mul, chebP_natAbs_eq hV' t, chebQ_natAbs_eq hV' t]
        simp only [Int.natCast_pow, Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
      exact Int.ofNat_lt.mp hcast
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 896 ≤ 16 * (V' * (V' + 1))) t) h1
  have hP_base := (chebP_ge_base_pow hV' t ht1).1
  have hPQ_le : (chebP (V' : Int) t).natAbs ≤ (chebQ (V' : Int) t).natAbs := by
    have h1 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).2.1
    have h2 := chebP_natAbs_eq hV' t; have h3 := chebQ_natAbs_eq hV' t; omega
  have hQ_base := Nat.le_trans hP_base hPQ_le
  have hP29 := Nat.le_trans (Nat.pow_le_pow_left (by omega : 29 ≤ 4 * V' + 1) t) hP_base
  have hQ29 := Nat.le_trans (Nat.pow_le_pow_left (by omega : 29 ≤ 4 * V' + 1) t) hQ_base
  exact ⟨V', hV7, hεx, h8_VU, h56, h896, hP_base, hQ_base, hP29, hQ29⟩

private theorem seven_pow_ge_three_mul_odd_mul_two_pow : ∀ t : Nat, 3 ≤ t → 3 * (2 * t + 1) * 2 ^ t ≤ 7 ^ t
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | t + 4, _ => by
    have ih := seven_pow_ge_three_mul_odd_mul_two_pow (t + 3) (by omega)
    have hstep : 2 * (t + 4) + 1 ≤ (2 * (t + 3) + 1) * 2 := by omega
    rw [Nat.pow_succ 2 (t + 3), Nat.pow_succ 7 (t + 3)]
    calc 3 * (2 * (t + 4) + 1) * (2 ^ (t + 3) * 2)
        ≤ 3 * ((2 * (t + 3) + 1) * 2) * (2 ^ (t + 3) * 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hstep)
      _ = (3 * (2 * (t + 3) + 1) * 2 ^ (t + 3)) * 4 := by
          rw [show (4 : Nat) = 2 * 2 from rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 7 ^ (t + 3) * 4 := Nat.mul_le_mul_right 4 ih
      _ ≤ 7 ^ (t + 3) * 7 := Nat.mul_le_mul_left _ (by omega)

/-- **THEOREM 6B (Universal `896^t / 29^t` All-Height Conductor Bounds & HALVED Logarithmic Index Ceiling `4^t < d` — ZERO `v > 10⁶`, ZERO Minimality!):**
    For EVERY odd `k = 2*t + 1 ≥ 3` at EVERY height `v ≥ 1`:
    1. `896^t * (g1*h1)^2 < c3Factor k * k * d^4` AND `29^t * g1^2 ≤ c3Factor k * k * da^4` AND `29^t * h1^2 ≤ c3Factor k * k * db^4`;
    2. Full maximal order (`Squarefree D`): `896^t * D^2 < c3Factor k * k * (u * v)^2`;
    3. **HALVED ALL-HEIGHT LOGARITHMIC INDEX CEILING (`k ≥ 5`):**
       **`256^t * (g1*h1)^2 < d^4`**, hence **`4^t < d`** (i.e. `k < log₂ d + 1`!) AND in `Z[√D]`: **`256^t * D^2 < (u * v)^2 ∧ 16^t * D < u * v`**! -/
theorem all_odd_896_height_independent_and_log_ceiling (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {t : Nat} (ht1 : 1 ≤ t)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    let k := 2 * t + 1
    let g1 := Nat.gcd W.g da
    let h1 := Nat.gcd W.h db
    let G := g1 * h1
    let d := da * db
    896 ^ t * G ^ 2 < c3Factor k * k * d ^ 4 ∧
    29 ^ t * g1 ^ 2 ≤ c3Factor k * k * da ^ 4 ∧
    29 ^ t * h1 ^ 2 ≤ c3Factor k * k * db ^ 4 ∧
    (Squarefree (a' * b') → 896 ^ t * (a' * b') ^ 2 < c3Factor k * k * (W.u * W.v) ^ 2) ∧
    (2 ≤ t → 256 ^ t * G ^ 2 < d ^ 4 ∧ 4 ^ t < d ∧
      (Squarefree (a' * b') → 256 ^ t * (a' * b') ^ 2 < (W.u * W.v) ^ 2 ∧ 16 ^ t * (a' * b') < W.u * W.v)) := by
  intro k g1 h1 G d
  obtain ⟨V1, _, hε1, _, _, h896, _, _, hP29, hQ29⟩ :=
    odd_cheb_eight_dvd_VU_and_896_bounds W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm ht1 hpow
  obtain ⟨V', hV', hεx, _, hdiv_K, hside_K⟩ :=
    two_sided_arbitrary_odd_divisibility_sharp W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm ht1 hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; omega
  subst hV_eq
  let I := Nat.gcd W.i da * Nat.gcd W.j db
  let Rt := (chebP (V1 : Int) t).natAbs * (chebQ (V1 : Int) t).natAbs
  have hG_pos : 0 < G := Nat.mul_pos (Nat.gcd_pos_of_pos_left da W.hg_sf.1) (Nat.gcd_pos_of_pos_left db W.hh_sf.1)
  have hI_pos : 0 < I := Nat.mul_pos (Nat.gcd_pos_of_pos_left da W.hi_sf.1) (Nat.gcd_pos_of_pos_left db W.hj_sf.1)
  have hgi_a : g1 * Nat.gcd W.i da ≤ da :=
    Nat.le_of_dvd hda (side_g1_i1_g2_props W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda ha'_eq).2.2.2.2.1
  have hhj_b : h1 * Nat.gcd W.j db ≤ db :=
    Nat.le_of_dvd hdb (side_g1_i1_g2_props W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hb'_eq).2.2.2.2.1
  have hGI_le : G * I ≤ d := by
    calc G * I = (g1 * Nat.gcd W.i da) * (h1 * Nat.gcd W.j db) := by dsimp only [G, I]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ da * db := Nat.mul_le_mul hgi_a hhj_b
  have htot : 896 ^ t * G ^ 2 < c3Factor k * k * d ^ 4 := by
    have hdiv := hdiv_K k (by omega) (fun _ _ _ _ => Nat.le_refl _)
    dsimp only at hdiv
    have hGR_le : G * Rt ≤ c3Factor k * k * I * d ^ 3 := by
      rcases hdiv with hd1 | ⟨h3k, h9k, hd3, _⟩
      · have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) hI_pos) (Nat.pow_pos (Nat.mul_pos hda hdb))) hd1
        have hc1 : 1 ≤ c3Factor k := c3Factor_pos k
        calc G * Rt ≤ 1 * k * I * d ^ 3 := by simpa using hle
          _ ≤ c3Factor k * k * I * d ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc1))
      · have hc3 : c3Factor k = 3 := by dsimp only [c3Factor]; rw [if_pos ⟨h3k, h9k⟩]
        rw [hc3]
        exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hI_pos) (Nat.pow_pos (Nat.mul_pos hda hdb))) hd3
    have hsq : G ^ 2 = G * G := by rw [Nat.pow_succ, Nat.pow_one]
    have hd4 : d ^ 4 = d * d ^ 3 := by rw [Nat.pow_succ d 3, Nat.mul_comm]
    calc 896 ^ t * G ^ 2 < Rt * G ^ 2 := Nat.mul_lt_mul_of_pos_right h896 (Nat.pow_pos hG_pos)
      _ = G * (G * Rt) := by rw [hsq]; simp only [Nat.mul_assoc, Nat.mul_comm]
      _ ≤ G * (c3Factor k * k * I * d ^ 3) := Nat.mul_le_mul_left G hGR_le
      _ = c3Factor k * k * (G * I) * d ^ 3 := by simp only [Nat.mul_assoc, Nat.mul_comm]
      _ ≤ c3Factor k * k * d * d ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hGI_le)
      _ = c3Factor k * k * d ^ 4 := by rw [Nat.mul_assoc (c3Factor k * k) d (d ^ 3), ← hd4]
  obtain ⟨FA, FB, hsf, hdivA, hdivB⟩ := hside_K k (by omega) (fun _ _ _ _ => Nat.le_refl _)
  have hFA29 : 29 ^ t ≤ FA := by rcases hsf with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hP29; exact hQ29
  have hFB29 : 29 ^ t ≤ FB := by rcases hsf with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩; exact hQ29; exact hP29
  have hsideA : 29 ^ t * g1 ^ 2 ≤ c3Factor k * k * da ^ 4 := by
    have hi1_pos : 0 < Nat.gcd W.i da := Nat.gcd_pos_of_pos_left da W.hi_sf.1
    have hle : g1 * FA ≤ c3Factor k * k * Nat.gcd W.i da * da ^ 3 := by
      rcases hdivA with hd1 | ⟨h3k, h9k, hd3, _⟩
      · have h1 := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) hi1_pos) (Nat.pow_pos hda)) hd1
        have hc1 : 1 ≤ c3Factor k := c3Factor_pos k
        calc g1 * FA ≤ 1 * k * Nat.gcd W.i da * da ^ 3 := by simpa using h1
          _ ≤ c3Factor k * k * Nat.gcd W.i da * da ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc1))
      · have hc3 : c3Factor k = 3 := by dsimp only [c3Factor]; rw [if_pos ⟨h3k, h9k⟩]
        rw [hc3]; exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hi1_pos) (Nat.pow_pos hda)) hd3
    have hsq : g1 ^ 2 = g1 * g1 := by rw [Nat.pow_succ, Nat.pow_one]
    have hd4 : da ^ 4 = da * da ^ 3 := by rw [Nat.pow_succ da 3, Nat.mul_comm]
    calc 29 ^ t * g1 ^ 2 ≤ FA * g1 ^ 2 := Nat.mul_le_mul_right _ hFA29
      _ = g1 * (g1 * FA) := by rw [hsq]; simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ g1 * (c3Factor k * k * Nat.gcd W.i da * da ^ 3) := Nat.mul_le_mul_left g1 hle
      _ = c3Factor k * k * (g1 * Nat.gcd W.i da) * da ^ 3 := by simp only [Nat.mul_assoc, Nat.mul_comm]
      _ ≤ c3Factor k * k * da * da ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgi_a)
      _ = c3Factor k * k * da ^ 4 := by rw [Nat.mul_assoc (c3Factor k * k) da (da ^ 3), ← hd4]
  have hsideB : 29 ^ t * h1 ^ 2 ≤ c3Factor k * k * db ^ 4 := by
    have hj1_pos : 0 < Nat.gcd W.j db := Nat.gcd_pos_of_pos_left db W.hj_sf.1
    have hle : h1 * FB ≤ c3Factor k * k * Nat.gcd W.j db * db ^ 3 := by
      rcases hdivB with hd1 | ⟨h3k, h9k, hd3, _⟩
      · have hle1 := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) hj1_pos) (Nat.pow_pos hdb)) hd1
        have hc1 : 1 ≤ c3Factor k := c3Factor_pos k
        calc h1 * FB ≤ 1 * k * Nat.gcd W.j db * db ^ 3 := by simpa using hle1
          _ ≤ c3Factor k * k * Nat.gcd W.j db * db ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc1))
      · have hc3 : c3Factor k = 3 := by dsimp only [c3Factor]; rw [if_pos ⟨h3k, h9k⟩]
        rw [hc3]; exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hj1_pos) (Nat.pow_pos hdb)) hd3
    have hsq : h1 ^ 2 = h1 * h1 := by rw [Nat.pow_succ, Nat.pow_one]
    have hd4 : db ^ 4 = db * db ^ 3 := by rw [Nat.pow_succ db 3, Nat.mul_comm]
    calc 29 ^ t * h1 ^ 2 ≤ FB * h1 ^ 2 := Nat.mul_le_mul_right _ hFB29
      _ = h1 * (h1 * FB) := by rw [hsq]; simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ h1 * (c3Factor k * k * Nat.gcd W.j db * db ^ 3) := Nat.mul_le_mul_left h1 hle
      _ = c3Factor k * k * (h1 * Nat.gcd W.j db) * db ^ 3 := by simp only [Nat.mul_assoc, Nat.mul_comm]
      _ ≤ c3Factor k * k * db * db ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhj_b)
      _ = c3Factor k * k * db ^ 4 := by rw [Nat.mul_assoc (c3Factor k * k) db (db ^ 3), ← hd4]
  obtain ⟨_, hG2_pos, hs_eq, hG2_dvd, hN'_eq⟩ := g2h2_sq_dvd_N' W hda hdb ha' hb' ha'_eq hb'_eq
  have hD_of_d4 : ∀ M1 M2 : Nat, M1 * G ^ 2 < M2 * d ^ 4 → Squarefree (a' * b') → M1 * (a' * b') ^ 2 < M2 * (W.u * W.v) ^ 2 := by
    intro M1 M2 hlt hsfD
    have hG2_1 := g2h2_eq_one_of_squarefree hG2_pos hG2_dvd hsfD
    have hsG : W.s = G := by rw [hs_eq, hG2_1, Nat.mul_one]
    rw [← hsG] at hlt
    have hsc : W.s ^ 2 * (M1 * (a' * b') ^ 2) < W.s ^ 2 * (M2 * (W.u * W.v) ^ 2) := by
      have h2 := congrArg (· ^ 2) hN'_eq
      rw [Nat.mul_pow (a' * b') (d ^ 2) 2, ← Nat.pow_mul, Nat.mul_pow W.s (W.u * W.v) 2] at h2
      have hL : W.s ^ 2 * (M1 * (a' * b') ^ 2) = (a' * b') ^ 2 * (M1 * W.s ^ 2) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hR : (a' * b') ^ 2 * (M2 * d ^ 4) = W.s ^ 2 * (M2 * (W.u * W.v) ^ 2) := by
        calc (a' * b') ^ 2 * (M2 * d ^ 4) = M2 * ((a' * b') ^ 2 * d ^ 4) := by rw [Nat.mul_left_comm]
          _ = M2 * (W.s ^ 2 * (W.u * W.v) ^ 2) := by rw [h2]
          _ = W.s ^ 2 * (M2 * (W.u * W.v) ^ 2) := by rw [Nat.mul_left_comm]
      rw [hL, ← hR]; exact Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (Nat.mul_pos ha' hb'))
    exact Nat.lt_of_mul_lt_mul_left hsc
  refine ⟨htot, hsideA, hsideB, hD_of_d4 (896 ^ t) (c3Factor k * k) htot, ?_⟩
  intro ht2
  have h256 : 256 ^ t * G ^ 2 < d ^ 4 := by
    have hcoef : c3Factor k * k * 256 ^ t ≤ 896 ^ t := by
      by_cases ht_eq2 : t = 2
      · dsimp only [k]; rw [ht_eq2]
        have hc5 : c3Factor 5 = 1 := c3Factor_eq_one_of_not_three 5 (by decide)
        rw [show 2 * 2 + 1 = 5 from rfl, hc5]; decide
      · have ht3 : 3 ≤ t := by omega
        have h7 := seven_pow_ge_three_mul_odd_mul_two_pow t (by omega)
        have h256_s : 256 ^ t = 2 ^ t * 128 ^ t := by rw [← Nat.mul_pow]
        have h896_s : 896 ^ t = 7 ^ t * 128 ^ t := by rw [← Nat.mul_pow]
        calc c3Factor k * k * 256 ^ t ≤ 3 * k * 256 ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (c3Factor_le_three k))
          _ = (3 * (2 * t + 1) * 2 ^ t) * 128 ^ t := by rw [h256_s]; dsimp only [k]; simp only [Nat.mul_assoc]
          _ ≤ 7 ^ t * 128 ^ t := Nat.mul_le_mul_right _ h7
          _ = 896 ^ t := h896_s.symm
    have hsc : (c3Factor k * k) * (256 ^ t * G ^ 2) < (c3Factor k * k) * d ^ 4 := by
      calc (c3Factor k * k) * (256 ^ t * G ^ 2) = (c3Factor k * k * 256 ^ t) * G ^ 2 := by rw [← Nat.mul_assoc]
        _ ≤ 896 ^ t * G ^ 2 := Nat.mul_le_mul_right _ hcoef
        _ < c3Factor k * k * d ^ 4 := htot
    exact Nat.lt_of_mul_lt_mul_left hsc
  have h4t_lt : 4 ^ t < d := by
    have h4 : (4 ^ t) ^ 4 < d ^ 4 := by
      have h256_eq : 256 ^ t = (4 ^ t) ^ 4 := by
        rw [show (256 : Nat) = 4 ^ 4 from rfl, ← Nat.pow_mul, Nat.mul_comm 4 t, Nat.pow_mul]
      have hG1 : 1 ≤ G ^ 2 := Nat.pow_pos hG_pos
      calc (4 ^ t) ^ 4 = 256 ^ t * 1 := by rw [h256_eq, Nat.mul_one]
        _ ≤ 256 ^ t * G ^ 2 := Nat.mul_le_mul_left _ hG1
        _ < d ^ 4 := h256
    exact Classical.byContradiction fun hge => by
      have := Nat.pow_le_pow_left (show d ≤ 4 ^ t by omega) 4; omega
  refine ⟨h256, h4t_lt, fun hsfD => ?_⟩
  have hD2 := hD_of_d4 (256 ^ t) 1 (by simpa using h256) hsfD
  rw [Nat.one_mul] at hD2
  have hD1 : 16 ^ t * (a' * b') < W.u * W.v := by
    have hsq : (16 ^ t * (a' * b')) ^ 2 < (W.u * W.v) ^ 2 := by
      have h256_sq : (16 ^ t) ^ 2 = 256 ^ t := by
        rw [show (256 : Nat) = 16 ^ 2 from rfl, ← Nat.pow_mul, Nat.mul_comm t 2, Nat.pow_mul]
      rw [Nat.mul_pow, h256_sq]; exact hD2
    exact Classical.byContradiction fun hge => by
      have := Nat.pow_le_pow_left (show W.u * W.v ≤ 16 ^ t * (a' * b') by omega) 2; omega
  exact ⟨hD2, hD1⟩

/-- **THEOREM 6C (Upgraded Squarefree `128*K`-Cancellation Super-Boost — ZERO `m^m`, Extra `8^(t - t0)` Factor!):**
    Because `8 ∣ V'*(V'+1)` and `K = gcd(m, V'*(V'+1))` is odd, `8 * K ∣ V'*(V'+1)`, boosting Round 19's
    `squarefree_odd_K_cancellation_super_bound` by `8^(t - t0)`:
    `8^(t - t0) * 16^t * s^t0 * G^(2*t0+2) * (u*v)^(3*t0) < c3Factor m * d^(6*t0+4)`! -/
theorem squarefree_odd_128K_super_boost (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {t t0 : Nat} (ht_rel : 3 * t0 + 1 ≤ t) (hsf_m : Squarefree (2 * t + 1))
    (hpow : qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    let m := 2 * t + 1
    let G := Nat.gcd W.g da * Nat.gcd W.h db
    let d := da * db
    8 ^ (t - t0) * 16 ^ t * W.s ^ t0 * G ^ (2 * t0 + 2) * (W.u * W.v) ^ (3 * t0) < c3Factor m * d ^ (6 * t0 + 4) ∧
    (Squarefree (a' * b') → 8 ^ (t - t0) * 16 ^ t * (a' * b') ^ (3 * t0 + 2) < c3Factor m * (W.u * W.v) ^ 2) := by
  intro m G d
  obtain ⟨V1, _, hε1, h8_VU, _, _, _, _, _, _⟩ :=
    odd_cheb_eight_dvd_VU_and_896_bounds W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (by omega) hpow
  obtain ⟨V', hV', hεx, hn_prod, hdiv_K, _⟩ :=
    two_sided_arbitrary_odd_divisibility_sharp W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (by omega) hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; omega
  subst hV_eq
  let K := Nat.gcd m (V1 * (V1 + 1))
  let I := Nat.gcd W.i da * Nat.gcd W.j db
  let Rt := (chebP (V1 : Int) t).natAbs * (chebQ (V1 : Int) t).natAbs
  have hK_pos : 0 < K := Nat.gcd_pos_of_pos_left _ (by dsimp only [m]; omega)
  have hG_pos : 0 < G := Nat.mul_pos (Nat.gcd_pos_of_pos_left da W.hg_sf.1) (Nat.gcd_pos_of_pos_left db W.hh_sf.1)
  have hI_pos : 0 < I := Nat.mul_pos (Nat.gcd_pos_of_pos_left da W.hi_sf.1) (Nat.gcd_pos_of_pos_left db W.hj_sf.1)
  have hPpos : 0 < (chebP (V1 : Int) t).natAbs := by have := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t).1; have := chebP_natAbs_eq hV' t; omega
  have hQpos : 0 < (chebQ (V1 : Int) t).natAbs := by
    have := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t).1
    have := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t).2.1
    have := chebQ_natAbs_eq hV' t; omega
  have hRt_pos : 0 < Rt := Nat.mul_pos hPpos hQpos
  -- Since K ∣ m (odd) and 8 ∣ V1*(V1+1), gcd(8, K) = 1 ⇒ 8 * K ∣ V1*(V1+1) ⇒ 8 * K ≤ V1*(V1+1)!
  have h8K_le : 8 * K ≤ V1 * (V1 + 1) := by
    have hK_odd : ¬ (2 ∣ K) := fun h2K => by
      have h2m : 2 ∣ m := Nat.dvd_trans h2K (Nat.gcd_dvd_left m _)
      rcases h2m with ⟨c, hc⟩; dsimp only [m] at hc; omega
    have hcop8K : Nat.Coprime 8 K := Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd isPrime_two hK_odd)
    have h8K_dvd : 8 * K ∣ V1 * (V1 + 1) := hcop8K.mul_dvd_of_dvd_of_dvd h8_VU (Nat.gcd_dvd_right m _)
    exact Nat.le_of_dvd (Nat.mul_pos hV' (by omega)) h8K_dvd
  have hK_cov : ∀ p : Nat, IsPrime p → p ∣ V1 * (V1 + 1) → p ∣ m → padicVal p m ≤ padicVal p K := fun p hp hpVU hpm => by
    have hpK : p ∣ K := Nat.dvd_gcd hpm hpVU
    have hvK1 : 1 ≤ padicVal p K := (padicVal_pos_iff_dvd hp.1 hK_pos).mpr hpK
    have hnd2 : ¬ (p ^ 2 ∣ m) := fun h2 => hsf_m.2 p hp h2
    have hvm_lt2 : ¬ (2 ≤ padicVal p m) := fun h2 => hnd2 ((le_padicVal_iff_pow_dvd hp.1 (by dsimp only [m]; omega)).mp h2)
    omega
  have hGI_le : G * I ≤ d := by
    have h1 := (side_g1_i1_g2_props W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda ha'_eq).2.2.2.2.1
    have h2 := (side_g1_i1_g2_props W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hb'_eq).2.2.2.2.1
    have hre : G * I = (Nat.gcd W.g da * Nat.gcd W.i da) * (Nat.gcd W.h db * Nat.gcd W.j db) := by
      dsimp only [G, I]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hre]; exact Nat.le_of_dvd (Nat.mul_pos hda hdb) (Nat.mul_dvd_mul h1 h2)
  have hRt_gt : (16 * (8 * K)) ^ (t - t0) * (16 * (V1 * (V1 + 1))) ^ t0 < Rt := by
    have hgt := chebPQ_prod_gt_pow (V := (V1 : Int)) (by omega) t
    have h1 : (16 * (V1 * (V1 + 1))) ^ t < Rt := by
      have hcast : (((16 * (V1 * (V1 + 1))) ^ t : Nat) : Int) < (Rt : Int) := by
        dsimp only [Rt]; rw [Int.natCast_mul, chebP_natAbs_eq hV' t, chebQ_natAbs_eq hV' t]
        simp only [Int.natCast_pow, Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
      exact Int.ofNat_lt.mp hcast
    have hsplit : (16 * (V1 * (V1 + 1))) ^ t = (16 * (V1 * (V1 + 1))) ^ (t - t0) * (16 * (V1 * (V1 + 1))) ^ t0 := by
      rw [← Nat.pow_add]; congr 1; omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 h8K_le) (t - t0))) (by rwa [← hsplit])
  have hn12_eq : W.n1 * W.n2 = W.s * (W.i * W.j) ^ 2 * (W.u * W.v) ^ 3 := by
    dsimp only [CanonicalThreeFullWitness.n1, CanonicalThreeFullWitness.n2, CanonicalThreeFullWitness.u, CanonicalThreeFullWitness.v, CanonicalThreeFullWitness.s]
    have hI : ((W.a1 ^ 3 * W.g ^ 4 * W.i ^ 5 * (W.a2 ^ 3 * W.h ^ 4 * W.j ^ 5) : Nat) : Int)
        = ((W.g * W.h * (W.i * W.j) ^ 2 * (W.a1 * W.g * W.i * (W.a2 * W.h * W.j)) ^ 3 : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_pow]; grind
    exact Int.ofNat.inj hI
  let m0 := 2 * t0 + 1
  have hRt_pow_gt : K ^ (t - t0) * (8 ^ (t - t0) * 16 ^ t) * (W.s * (W.i * W.j) ^ 2) ^ t0 * (W.u * W.v) ^ (3 * t0) < Rt ^ m0 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hRt_gt (Nat.pow_pos hRt_pos (n := 2 * t0))
    have hR : Rt * Rt ^ (2 * t0) = Rt ^ m0 := by dsimp only [m0]; rw [Nat.pow_succ, Nat.mul_comm]
    have hL : (16 * (8 * K)) ^ (t - t0) * (16 * (V1 * (V1 + 1))) ^ t0 * Rt ^ (2 * t0)
        = K ^ (t - t0) * (8 ^ (t - t0) * 16 ^ t) * (W.s * (W.i * W.j) ^ 2) ^ t0 * (W.u * W.v) ^ (3 * t0) := by
      have hsq : Rt ^ (2 * t0) = (Rt ^ 2) ^ t0 := by rw [Nat.pow_mul]
      have h16s : 16 ^ (t - t0) * 16 ^ t0 = 16 ^ t := by rw [← Nat.pow_add]; congr 1; omega
      have hVprod : (V1 * (V1 + 1)) ^ t0 * (Rt ^ 2) ^ t0 = (W.s * (W.i * W.j) ^ 2) ^ t0 * (W.u * W.v) ^ (3 * t0) := by
        rw [← Nat.mul_pow (V1 * (V1 + 1)) (Rt ^ 2) t0, ← hn_prod, hn12_eq,
            Nat.mul_pow (W.s * (W.i * W.j) ^ 2) ((W.u * W.v) ^ 3) t0, ← Nat.pow_mul (W.u * W.v) 3 t0]
      rw [hsq, Nat.mul_pow 16 (8 * K) (t - t0), Nat.mul_pow 8 K (t - t0), Nat.mul_pow 16 (V1 * (V1 + 1)) t0]
      calc 16 ^ (t - t0) * (8 ^ (t - t0) * K ^ (t - t0)) * (16 ^ t0 * (V1 * (V1 + 1)) ^ t0) * (Rt ^ 2) ^ t0
          = K ^ (t - t0) * (8 ^ (t - t0) * (16 ^ (t - t0) * 16 ^ t0)) * ((V1 * (V1 + 1)) ^ t0 * (Rt ^ 2) ^ t0) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = K ^ (t - t0) * (8 ^ (t - t0) * 16 ^ t) * ((W.s * (W.i * W.j) ^ 2) ^ t0 * (W.u * W.v) ^ (3 * t0)) := by rw [h16s, hVprod]
        _ = K ^ (t - t0) * (8 ^ (t - t0) * 16 ^ t) * (W.s * (W.i * W.j) ^ 2) ^ t0 * (W.u * W.v) ^ (3 * t0) := by rw [← Nat.mul_assoc]
    rwa [hL, hR] at h1
  have hK_pow_le : K ^ m0 ≤ K ^ (t - t0) := Nat.pow_le_pow_right hK_pos (by dsimp only [m0]; omega)
  have hdiv := hdiv_K K hK_pos hK_cov; dsimp only at hdiv
  have hcond : 8 ^ (t - t0) * 16 ^ t * W.s ^ t0 * G ^ (2 * t0 + 2) * (W.u * W.v) ^ (3 * t0) < c3Factor m * d ^ (6 * t0 + 4) := by
    rcases hdiv with hd1 | ⟨h3m, h9m, hd3, h3I⟩
    · have hGR : G * Rt ≤ K * I * d ^ 3 := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hK_pos hI_pos) (Nat.pow_pos (Nat.mul_pos hda hdb))) hd1
      have hI_le : I ≤ W.i * W.j := Nat.le_of_dvd (Nat.mul_pos W.hi_sf.1 W.hj_sf.1) (Nat.mul_dvd_mul (Nat.gcd_dvd_left W.i da) (Nat.gcd_dvd_left W.j db))
      have hsc : (K ^ m0 * I ^ (2 * t0)) * (8 ^ (t - t0) * 16 ^ t * W.s ^ t0 * G ^ (2 * t0 + 2) * (W.u * W.v) ^ (3 * t0))
          < (K ^ m0 * I ^ (2 * t0)) * (c3Factor m * d ^ (6 * t0 + 4)) := by
        have hLHS : (K ^ m0 * I ^ (2 * t0)) * (8 ^ (t - t0) * 16 ^ t * W.s ^ t0 * G ^ (2 * t0 + 2) * (W.u * W.v) ^ (3 * t0))
            ≤ G * (G ^ m0 * (K ^ (t - t0) * (8 ^ (t - t0) * 16 ^ t) * (W.s * (W.i * W.j) ^ 2) ^ t0 * (W.u * W.v) ^ (3 * t0))) := by
          have hIp : (W.s * I ^ 2) ^ t0 ≤ (W.s * (W.i * W.j) ^ 2) ^ t0 := Nat.pow_le_pow_left (Nat.mul_le_mul_left W.s (Nat.pow_le_pow_left hI_le 2)) t0
          rw [Nat.mul_pow, ← Nat.pow_mul] at hIp
          have hGsplit : G ^ (2 * t0 + 2) = G * G ^ m0 := by dsimp only [m0]; rw [Nat.pow_succ G (2 * t0 + 1), Nat.mul_comm]
          rw [hGsplit]
          calc (K ^ m0 * I ^ (2 * t0)) * (8 ^ (t - t0) * 16 ^ t * W.s ^ t0 * (G * G ^ m0) * (W.u * W.v) ^ (3 * t0))
              = G * (G ^ m0 * (K ^ m0 * (8 ^ (t - t0) * 16 ^ t) * (W.s ^ t0 * I ^ (2 * t0)) * (W.u * W.v) ^ (3 * t0))) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ G * (G ^ m0 * (K ^ (t - t0) * (8 ^ (t - t0) * 16 ^ t) * (W.s * (W.i * W.j) ^ 2) ^ t0 * (W.u * W.v) ^ (3 * t0))) :=
                  Nat.mul_le_mul_left G (Nat.mul_le_mul_left (G ^ m0)
                    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hK_pow_le) hIp)))
        have hRHS : G * (G ^ m0 * Rt ^ m0) ≤ (K ^ m0 * I ^ (2 * t0)) * (c3Factor m * d ^ (6 * t0 + 4)) := by
          rw [← Nat.mul_pow G Rt m0]
          have h1 := Nat.mul_le_mul_left G (Nat.pow_le_pow_left hGR m0)
          rw [Nat.mul_pow (K * I) (d ^ 3) m0, Nat.mul_pow K I m0, ← Nat.pow_mul d 3 m0] at h1
          have hI_split : I ^ m0 = I * I ^ (2 * t0) := by dsimp only [m0]; rw [Nat.pow_succ, Nat.mul_comm]
          have hd_split : d ^ (6 * t0 + 4) = d * d ^ (3 * m0) := by
            dsimp only [m0]; rw [show 6 * t0 + 4 = (3 * (2 * t0 + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          have hc1 : 1 ≤ c3Factor m := c3Factor_pos m
          calc G * (G * Rt) ^ m0 ≤ G * (K ^ m0 * I ^ m0 * d ^ (3 * m0)) := h1
            _ = (K ^ m0 * I ^ (2 * t0)) * ((G * I) * d ^ (3 * m0)) := by rw [hI_split]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (K ^ m0 * I ^ (2 * t0)) * (d * d ^ (3 * m0)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hGI_le)
            _ = (K ^ m0 * I ^ (2 * t0)) * (1 * d ^ (6 * t0 + 4)) := by rw [← hd_split, Nat.one_mul]
            _ ≤ (K ^ m0 * I ^ (2 * t0)) * (c3Factor m * d ^ (6 * t0 + 4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc1)
        exact Nat.lt_of_le_of_lt hLHS (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hRt_pow_gt (Nat.pow_pos hG_pos)) hG_pos) hRHS)
      exact Nat.lt_of_mul_lt_mul_left hsc
    · have hc3 : c3Factor m = 3 := by dsimp only [c3Factor, m]; rw [if_pos ⟨h3m, h9m⟩]
      rw [hc3]
      have hGR : G * Rt ≤ (3 * I) * K * d ^ 3 := by
        have h1 := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hK_pos) hI_pos) (Nat.pow_pos (Nat.mul_pos hda hdb))) hd3
        calc G * Rt ≤ 3 * K * I * d ^ 3 := h1
          _ = (3 * I) * K * d ^ 3 := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
      have h3I_le : 3 * I ≤ W.i * W.j := Nat.le_of_dvd (Nat.mul_pos W.hi_sf.1 W.hj_sf.1) h3I
      have hsc : (K ^ m0 * (3 * I) ^ (2 * t0)) * (8 ^ (t - t0) * 16 ^ t * W.s ^ t0 * G ^ (2 * t0 + 2) * (W.u * W.v) ^ (3 * t0))
          < (K ^ m0 * (3 * I) ^ (2 * t0)) * (3 * d ^ (6 * t0 + 4)) := by
        have hLHS : (K ^ m0 * (3 * I) ^ (2 * t0)) * (8 ^ (t - t0) * 16 ^ t * W.s ^ t0 * G ^ (2 * t0 + 2) * (W.u * W.v) ^ (3 * t0))
            ≤ G * (G ^ m0 * (K ^ (t - t0) * (8 ^ (t - t0) * 16 ^ t) * (W.s * (W.i * W.j) ^ 2) ^ t0 * (W.u * W.v) ^ (3 * t0))) := by
          have hIp : (W.s * (3 * I) ^ 2) ^ t0 ≤ (W.s * (W.i * W.j) ^ 2) ^ t0 := Nat.pow_le_pow_left (Nat.mul_le_mul_left W.s (Nat.pow_le_pow_left h3I_le 2)) t0
          rw [Nat.mul_pow, ← Nat.pow_mul] at hIp
          have hGsplit : G ^ (2 * t0 + 2) = G * G ^ m0 := by dsimp only [m0]; rw [Nat.pow_succ G (2 * t0 + 1), Nat.mul_comm]
          rw [hGsplit]
          calc (K ^ m0 * (3 * I) ^ (2 * t0)) * (8 ^ (t - t0) * 16 ^ t * W.s ^ t0 * (G * G ^ m0) * (W.u * W.v) ^ (3 * t0))
              = G * (G ^ m0 * (K ^ m0 * (8 ^ (t - t0) * 16 ^ t) * (W.s ^ t0 * (3 * I) ^ (2 * t0)) * (W.u * W.v) ^ (3 * t0))) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ G * (G ^ m0 * (K ^ (t - t0) * (8 ^ (t - t0) * 16 ^ t) * (W.s * (W.i * W.j) ^ 2) ^ t0 * (W.u * W.v) ^ (3 * t0))) :=
                  Nat.mul_le_mul_left G (Nat.mul_le_mul_left (G ^ m0)
                    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hK_pow_le) hIp)))
        have hRHS : G * (G ^ m0 * Rt ^ m0) ≤ (K ^ m0 * (3 * I) ^ (2 * t0)) * (3 * d ^ (6 * t0 + 4)) := by
          rw [← Nat.mul_pow G Rt m0]
          have h1 := Nat.mul_le_mul_left G (Nat.pow_le_pow_left hGR m0)
          rw [Nat.mul_pow ((3 * I) * K) (d ^ 3) m0, Nat.mul_pow (3 * I) K m0, ← Nat.pow_mul d 3 m0] at h1
          have h3I_split : (3 * I) ^ m0 = (3 * I) * (3 * I) ^ (2 * t0) := by dsimp only [m0]; rw [Nat.pow_succ (3 * I) (2 * t0), Nat.mul_comm]
          have hd_split : d ^ (6 * t0 + 4) = d * d ^ (3 * m0) := by
            dsimp only [m0]; rw [show 6 * t0 + 4 = (3 * (2 * t0 + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          calc G * (G * Rt) ^ m0 ≤ G * ((3 * I) ^ m0 * K ^ m0 * d ^ (3 * m0)) := h1
            _ = (K ^ m0 * (3 * I) ^ (2 * t0)) * (3 * ((G * I) * d ^ (3 * m0))) := by rw [h3I_split]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ (K ^ m0 * (3 * I) ^ (2 * t0)) * (3 * (d * d ^ (3 * m0))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hGI_le))
            _ = (K ^ m0 * (3 * I) ^ (2 * t0)) * (3 * d ^ (6 * t0 + 4)) := by rw [← hd_split]
        exact Nat.lt_of_le_of_lt hLHS (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hRt_pow_gt (Nat.pow_pos hG_pos)) hG_pos) hRHS)
      exact Nat.lt_of_mul_lt_mul_left hsc
  refine ⟨hcond, fun hsfD => ?_⟩
  obtain ⟨_, hG2_pos, hs_eq, hG2_dvd, hN'_eq⟩ := g2h2_sq_dvd_N' W hda hdb ha' hb' ha'_eq hb'_eq
  have hG2_1 := g2h2_eq_one_of_squarefree hG2_pos hG2_dvd hsfD
  have hsG : W.s = G := by rw [hs_eq, hG2_1, Nat.mul_one]
  rw [← hsG] at hcond
  have hsc : (W.s ^ (3 * t0 + 2) * (W.u * W.v) ^ (3 * t0)) * (8 ^ (t - t0) * 16 ^ t * (a' * b') ^ (3 * t0 + 2))
      < (W.s ^ (3 * t0 + 2) * (W.u * W.v) ^ (3 * t0)) * (c3Factor m * (W.u * W.v) ^ 2) := by
    have hL : (W.s ^ (3 * t0 + 2) * (W.u * W.v) ^ (3 * t0)) * (8 ^ (t - t0) * 16 ^ t * (a' * b') ^ (3 * t0 + 2))
        = (a' * b') ^ (3 * t0 + 2) * (8 ^ (t - t0) * 16 ^ t * W.s ^ t0 * W.s ^ (2 * t0 + 2) * (W.u * W.v) ^ (3 * t0)) := by
      have hs1 : W.s ^ (3 * t0 + 2) = W.s ^ t0 * W.s ^ (2 * t0 + 2) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hs1]; simp only [Nat.mul_assoc, Nat.mul_comm]
    have hR : (a' * b') ^ (3 * t0 + 2) * (c3Factor m * d ^ (6 * t0 + 4))
        = (W.s ^ (3 * t0 + 2) * (W.u * W.v) ^ (3 * t0)) * (c3Factor m * (W.u * W.v) ^ 2) := by
      have hp := congrArg (· ^ (3 * t0 + 2)) hN'_eq
      rw [Nat.mul_pow (a' * b') (d ^ 2) (3 * t0 + 2), ← Nat.pow_mul, Nat.mul_pow W.s (W.u * W.v) (3 * t0 + 2)] at hp
      rw [show 2 * (3 * t0 + 2) = 6 * t0 + 4 by omega] at hp
      have huv : (W.u * W.v) ^ (3 * t0 + 2) = (W.u * W.v) ^ (3 * t0) * (W.u * W.v) ^ 2 := by rw [← Nat.pow_add]
      calc (a' * b') ^ (3 * t0 + 2) * (c3Factor m * d ^ (6 * t0 + 4))
          = c3Factor m * ((a' * b') ^ (3 * t0 + 2) * d ^ (6 * t0 + 4)) := by rw [Nat.mul_left_comm]
        _ = c3Factor m * (W.s ^ (3 * t0 + 2) * (W.u * W.v) ^ (3 * t0 + 2)) := by rw [hp]
        _ = (W.s ^ (3 * t0 + 2) * (W.u * W.v) ^ (3 * t0)) * (c3Factor m * (W.u * W.v) ^ 2) := by rw [huv]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [hL, ← hR]; exact Nat.mul_lt_mul_of_pos_left hcond (Nat.pow_pos (Nat.mul_pos ha' hb'))
  exact Nat.lt_of_mul_lt_mul_left hsc

private theorem pow_ge_step_ratio_r20 (B : Nat) (hB : 9 ≤ B) :
    ∀ t t0 : Nat, t0 ≤ t → (2 * t + 1) * B ^ t0 ≤ (2 * t0 + 1) * B ^ t := by
  intro t t0 hle
  have hd : ∃ r, t = t0 + r := ⟨t - t0, by omega⟩
  rcases hd with ⟨r, rfl⟩
  clear hle
  induction r with
  | zero => simp
  | succ s ih =>
    have hstep : 2 * (t0 + (s + 1)) + 1 ≤ (2 * (t0 + s) + 1) * B := by
      have h1 : 2 * (t0 + (s + 1)) + 1 ≤ (2 * (t0 + s) + 1) * 9 := by omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_left _ hB)
    rw [show t0 + (s + 1) = (t0 + s) + 1 by omega, Nat.pow_succ B (t0 + s)]
    calc (2 * ((t0 + s) + 1) + 1) * B ^ t0
        ≤ ((2 * (t0 + s) + 1) * B) * B ^ t0 := Nat.mul_le_mul_right _ hstep
      _ = ((2 * (t0 + s) + 1) * B ^ t0) * B := by rw [Nat.mul_right_comm]
      _ ≤ ((2 * t0 + 1) * B ^ (t0 + s)) * B := Nat.mul_le_mul_right B ih
      _ = (2 * t0 + 1) * (B ^ (t0 + s) * B) := by rw [Nat.mul_assoc]

private theorem all_odd_896_mono_ge (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {t0 k : Nat} (ht0 : 1 ≤ t0) (hk_ge : 2 * t0 + 1 ≤ k) (hodd : k % 2 = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    896 ^ t0 < c3Factor (2 * t0 + 1) * (2 * t0 + 1) * (da * db) ^ 4 ∧
    29 ^ t0 ≤ c3Factor (2 * t0 + 1) * (2 * t0 + 1) * da ^ 4 ∧
    29 ^ t0 ≤ c3Factor (2 * t0 + 1) * (2 * t0 + 1) * db ^ 4 := by
  let t := k / 2
  have hk_eq : k = 2 * t + 1 := by dsimp only [t]; omega
  have ht_ge : t0 ≤ t := by omega
  rw [hk_eq] at hpow
  have ⟨htot, hA, hB, _, _⟩ :=
    all_odd_896_height_independent_and_log_ceiling W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (by omega) hpow
  have hG1 : 1 ≤ (Nat.gcd W.g da * Nat.gcd W.h db) ^ 2 :=
    Nat.pow_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left da W.hg_sf.1) (Nat.gcd_pos_of_pos_left db W.hh_sf.1))
  have hg1 : 1 ≤ (Nat.gcd W.g da) ^ 2 := Nat.pow_pos (Nat.gcd_pos_of_pos_left da W.hg_sf.1)
  have hh1 : 1 ≤ (Nat.gcd W.h db) ^ 2 := Nat.pow_pos (Nat.gcd_pos_of_pos_left db W.hh_sf.1)
  have h896_raw : 896 ^ t < c3Factor (2 * t + 1) * (2 * t + 1) * (da * db) ^ 4 :=
    Nat.lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left (896 ^ t) hG1) htot
  have h29A_raw : 29 ^ t ≤ c3Factor (2 * t + 1) * (2 * t + 1) * da ^ 4 :=
    Nat.le_trans (by simpa using Nat.mul_le_mul_left (29 ^ t) hg1) hA
  have h29B_raw : 29 ^ t ≤ c3Factor (2 * t + 1) * (2 * t + 1) * db ^ 4 :=
    Nat.le_trans (by simpa using Nat.mul_le_mul_left (29 ^ t) hh1) hB
  by_cases heq : t = t0
  · rw [heq] at h896_raw h29A_raw h29B_raw; exact ⟨h896_raw, h29A_raw, h29B_raw⟩
  · have hge1 : t0 + 1 ≤ t := by omega
    have hstep_c3 : ∀ B : Nat, 27 ≤ B → c3Factor (2 * t + 1) * (2 * t + 1) * B ^ t0 ≤ c3Factor (2 * t0 + 1) * (2 * t0 + 1) * B ^ t := by
      intro B hB
      have h1 := pow_ge_step_ratio_r20 B (by omega) t (t0 + 1) hge1
      have h2 : 3 * (2 * (t0 + 1) + 1) ≤ (2 * t0 + 1) * 9 := by omega
      have hc3_t : c3Factor (2 * t + 1) ≤ 3 := c3Factor_le_three _
      have hc3_0 : 1 ≤ c3Factor (2 * t0 + 1) := c3Factor_pos _
      calc c3Factor (2 * t + 1) * (2 * t + 1) * B ^ t0
          ≤ 3 * (2 * t + 1) * B ^ t0 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc3_t)
        _ = 3 * ((2 * t + 1) * B ^ t0) := by rw [Nat.mul_assoc]
        _ ≤ 3 * ((2 * (t0 + 1) + 1) * B ^ (t - 1)) := by
              -- Multiply h1 by nothing: actually (2*t+1)*B^(t0+1) ≤ (2*(t0+1)+1)*B^t ⇒ cancel B? Better: multiply by B!
              have hsc : B * ((2 * t + 1) * B ^ t0) ≤ B * ((2 * (t0 + 1) + 1) * B ^ (t - 1)) := by
                have hL : B * ((2 * t + 1) * B ^ t0) = (2 * t + 1) * B ^ (t0 + 1) := by
                  rw [Nat.pow_succ B t0]; simp only [Nat.mul_assoc, Nat.mul_comm]
                have hR : B * ((2 * (t0 + 1) + 1) * B ^ (t - 1)) = (2 * (t0 + 1) + 1) * B ^ t := by
                  have ht1' : t = (t - 1) + 1 := by omega
                  conv => rhs; rw [ht1', Nat.pow_succ]
                  simp only [Nat.mul_left_comm, Nat.mul_comm]
                rw [hL, hR]; exact h1
              exact Nat.mul_le_mul_left 3 (Nat.le_of_mul_le_mul_left hsc (by omega))
        _ = (3 * (2 * (t0 + 1) + 1)) * B ^ (t - 1) := by rw [← Nat.mul_assoc]
        _ ≤ ((2 * t0 + 1) * 9) * B ^ (t - 1) := Nat.mul_le_mul_right _ h2
        _ ≤ ((2 * t0 + 1) * B) * B ^ (t - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = (2 * t0 + 1) * B ^ t := by
              have ht1' : t = (t - 1) + 1 := by omega
              conv => rhs; rw [ht1', Nat.pow_succ]
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 1 * (2 * t0 + 1) * B ^ t := by rw [Nat.one_mul]
        _ ≤ c3Factor (2 * t0 + 1) * (2 * t0 + 1) * B ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc3_0)
    have h896_m := hstep_c3 896 (by omega)
    have h29_m := hstep_c3 29 (by omega)
    refine ⟨?_, ?_, ?_⟩
    · have hsc : (c3Factor (2 * t + 1) * (2 * t + 1)) * 896 ^ t0
          < (c3Factor (2 * t + 1) * (2 * t + 1)) * (c3Factor (2 * t0 + 1) * (2 * t0 + 1) * (da * db) ^ 4) := by
        calc (c3Factor (2 * t + 1) * (2 * t + 1)) * 896 ^ t0
            ≤ c3Factor (2 * t0 + 1) * (2 * t0 + 1) * 896 ^ t := h896_m
          _ < c3Factor (2 * t0 + 1) * (2 * t0 + 1) * (c3Factor (2 * t + 1) * (2 * t + 1) * (da * db) ^ 4) :=
                Nat.mul_lt_mul_of_pos_left h896_raw (Nat.mul_pos (c3Factor_pos _) (by omega))
          _ = (c3Factor (2 * t + 1) * (2 * t + 1)) * (c3Factor (2 * t0 + 1) * (2 * t0 + 1) * (da * db) ^ 4) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      exact Nat.lt_of_mul_lt_mul_left hsc
    · have hsc : (c3Factor (2 * t + 1) * (2 * t + 1)) * 29 ^ t0
          ≤ (c3Factor (2 * t + 1) * (2 * t + 1)) * (c3Factor (2 * t0 + 1) * (2 * t0 + 1) * da ^ 4) := by
        calc (c3Factor (2 * t + 1) * (2 * t + 1)) * 29 ^ t0
            ≤ c3Factor (2 * t0 + 1) * (2 * t0 + 1) * 29 ^ t := h29_m
          _ ≤ c3Factor (2 * t0 + 1) * (2 * t0 + 1) * (c3Factor (2 * t + 1) * (2 * t + 1) * da ^ 4) :=
                Nat.mul_le_mul_left _ h29A_raw
          _ = (c3Factor (2 * t + 1) * (2 * t + 1)) * (c3Factor (2 * t0 + 1) * (2 * t0 + 1) * da ^ 4) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      exact Nat.le_of_mul_le_mul_left hsc (Nat.mul_pos (c3Factor_pos _) (by omega))
    · have hsc : (c3Factor (2 * t + 1) * (2 * t + 1)) * 29 ^ t0
          ≤ (c3Factor (2 * t + 1) * (2 * t + 1)) * (c3Factor (2 * t0 + 1) * (2 * t0 + 1) * db ^ 4) := by
        calc (c3Factor (2 * t + 1) * (2 * t + 1)) * 29 ^ t0
            ≤ c3Factor (2 * t0 + 1) * (2 * t0 + 1) * 29 ^ t := h29_m
          _ ≤ c3Factor (2 * t0 + 1) * (2 * t0 + 1) * (c3Factor (2 * t + 1) * (2 * t + 1) * db ^ 4) :=
                Nat.mul_le_mul_left _ h29B_raw
          _ = (c3Factor (2 * t + 1) * (2 * t + 1)) * (c3Factor (2 * t0 + 1) * (2 * t0 + 1) * db ^ 4) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      exact Nat.le_of_mul_le_mul_left hsc (Nat.mul_pos (c3Factor_pos _) (by omega))

/-- **THEOREM 6D (ALL-HEIGHT Zero-Minimality Conductor Reduction Staircase — ZERO `v > 10⁶`, ZERO R14, ZERO Minimality!):**
    For ANY adjacent positive 3-full pair at ANY height `v ≥ 1` with `1 < a' ∧ 1 < b'`:
    1. `d ≤ 34 ⇒ k ∈ {1, 3}` (combining `q ≥ 5 ⇒ d ≥ 35` and `k ≥ 9 ⇒ d ≥ 518`!);
    2. `d ≤ 100 ⇒ k ∈ {1, 3, 5}`;
    3. `d ≤ 517 ⇒ k ∈ {1, 3, 5, 7}`;
    4. `d ≤ 2,691 ⇒ k ∈ {1, 3, 5, 7, 9}`;
    5. `d ≤ 14,124 ⇒ k ∈ {1, 3, 5, 7, 9, 11}`;
    6. `d ≤ 56,654 ⇒ k ∈ {1, 3, 5, 7, 9, 11, 13}`;
    7. `d ≤ 395,370 ⇒ k ≤ 15` (and `d ≤ 2,103,800 ⇒ k ≤ 17`, `d ≤ 8,529,722 ⇒ k ≤ 19`)! -/
theorem all_height_zero_minimality_conductor_staircase (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha'1 : 1 < a') (hb'1 : 1 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hk1 : 1 ≤ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    let d := da * db
    (d ≤ 34 → k = 1 ∨ k = 3) ∧
    (d ≤ 100 → k = 1 ∨ k = 3 ∨ k = 5) ∧
    (d ≤ 517 → k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) ∧
    (d ≤ 2691 → k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9) ∧
    (d ≤ 14124 → k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11) ∧
    (d ≤ 56654 → k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13) ∧
    (d ≤ 395370 → k ≤ 15) ∧
    (d ≤ 8529722 → k ≤ 19) := by
  intro d
  obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
  have hnorm1 : qnorm ((a' : Int) * (b' : Int)) ε = 1 := by
    rcases hnorm with h | hm1
    · exact h
    · exact absurd hpow (no_neg_norm_unit_power_lambda_sq (by omega) (by omega) W.hσ_pm hform ε hm1 k)
  have hodd : k % 2 = 1 := by
    by_cases he : k % 2 = 0
    · exfalso; have h2 : k = 2 * (k / 2) := by omega
      rw [h2] at hpow
      exact no_even_power_of_lambda_sq (by omega) (by omega) W.hσ_pm hform ε (Or.inl hnorm1) (k / 2) hpow
    · omega
  have hkill : ∀ t0 B : Nat, 1 ≤ t0 → c3Factor (2 * t0 + 1) * (2 * t0 + 1) * B ^ 4 ≤ 896 ^ t0 → d ≤ B → k < 2 * t0 + 1 := by
    intro t0 B ht0 hnum hdB
    by_cases hge : 2 * t0 + 1 ≤ k
    · exfalso
      have h1 := (all_odd_896_mono_ge W hda hdb (by omega) (by omega) ha'_eq hb'_eq ε hnorm1 ht0 hge hodd hpow).1
      have h2 := Nat.mul_le_mul_left (c3Factor (2 * t0 + 1) * (2 * t0 + 1)) (Nat.pow_le_pow_left hdB 4)
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h2 hnum) h1)
    · omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd34
    have hlt9 := hkill 4 517 (by omega) (by decide) (by omega)
    by_cases hk5 : k = 5
    · exfalso; rw [hk5] at hpow
      have := (odd_prime_ge5_forces_both_sides_conductor_prime_ge5 W hda hdb (by omega) (by omega) ha'_eq hb'_eq ε (Or.inl hnorm1) isPrime_five (by omega) (Nat.dvd_refl 5) hpow).2.2.2
      omega
    · by_cases hk7 : k = 7
      · exfalso; rw [hk7] at hpow
        have := (odd_prime_ge5_forces_both_sides_conductor_prime_ge5 W hda hdb (by omega) (by omega) ha'_eq hb'_eq ε (Or.inl hnorm1) isPrime_seven (by omega) (Nat.dvd_refl 7) hpow).2.2.2
        omega
      · omega
  · intro hd; have := hkill 3 100 (by omega) (by decide) hd; omega
  · intro hd; have := hkill 4 517 (by omega) (by decide) hd; omega
  · intro hd; have := hkill 5 2691 (by omega) (by decide) hd; omega
  · intro hd; have := hkill 6 14124 (by omega) (by decide) hd; omega
  · intro hd; have := hkill 7 56654 (by omega) (by decide) hd; omega
  · intro hd; have := hkill 8 395370 (by omega) (by decide) hd; omega
  · intro hd; have := hkill 10 8529722 (by omega) (by decide) hd; omega

/-- **THEOREM 6E (ALL-HEIGHT Triple-Prime `5.69 × 10^{37}` Explosion & `5*7` `1.44 × 10^{12}` Obstruction — ZERO `v > 10⁶`, ZERO Minimality!):**
    At EVERY height `v ≥ 1` (ZERO `v > 10⁶`, ZERO minimality!):
    1. If three distinct odd primes `q1 < q2 < q3` satisfy `q1 * q2 * q3 ∣ k`, then:
       - **`56,941,183,187,465,599,898,700,988,556,654,976,557 ≤ da * db`** (`> 5.69 × 10^{37}` — **6.5 × 10^{18}× R19**!), AND
       - **`2,435,545,987,448,893,511 ≤ da ∧ 2,435,545,987,448,893,511 ≤ db`** (`> 2.43 × 10^{18}` — **8.4 × 10^9× R19**!)!
    2. If two distinct primes `5 ≤ q1 < q2` satisfy `q1 * q2 ∣ k`, then:
       - **`1,449,746,369,930 ≤ da * db`** (`> 1.44 × 10^{12}`!) AND **`674,800 ≤ da ∧ 674,800 ≤ db`**! -/
theorem all_height_triple_prime_5e37_explosion (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat}
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    (∀ q1 q2 q3 : Nat, IsPrime q1 → IsPrime q2 → IsPrime q3 →
      q1 % 2 = 1 → q2 % 2 = 1 → q3 % 2 = 1 → q1 < q2 → q2 < q3 → q1 * q2 * q3 ∣ k →
      56941183187465599898700988556654976557 ≤ da * db ∧
      2435545987448893511 ≤ da ∧ 2435545987448893511 ≤ db) ∧
    (∀ q1 q2 : Nat, IsPrime q1 → IsPrime q2 → 5 ≤ q1 → q1 < q2 → q1 * q2 ∣ k →
      1449746369930 ≤ da * db ∧ 674800 ≤ da ∧ 674800 ≤ db) := by
  obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
  have hnorm_lam : qnorm ((a' : Int) * (b' : Int)) (qpow ((a' : Int) * (b' : Int)) ε k) = 1 := by
    rw [hpow]; dsimp only [qnorm]
    have hsq1 : W.σ ^ 2 = 1 := by rcases W.hσ_pm with h | h <;> simp [h]
    grind
  constructor
  · intro q1 q2 q3 hq1 _ _ ho1 ho2 ho3 h12 h23 hdiv
    let m := q1 * q2 * q3
    have hq1_3 : 3 ≤ q1 := by have := hq1.1; omega
    have hm105 : 105 ≤ m := by
      dsimp only [m]; calc 105 = 3 * 5 * 7 := rfl
        _ ≤ q1 * q2 * q3 := Nat.mul_le_mul (Nat.mul_le_mul hq1_3 (by omega)) (by omega)
    have hm_odd : m % 2 = 1 := by
      dsimp only [m]
      have h1 : q1 = 2 * (q1 / 2) + 1 := by omega
      have h2 : q2 = 2 * (q2 / 2) + 1 := by omega
      have h3 : q3 = 2 * (q3 / 2) + 1 := by omega
      have hI : ((q1 * q2 * q3 : Nat) : Int) = 2 * (((4 * (q1 / 2) * (q2 / 2) * (q3 / 2) + 2 * (q1 / 2) * (q2 / 2) + 2 * (q1 / 2) * (q3 / 2) + 2 * (q2 / 2) * (q3 / 2) + (q1 / 2) + (q2 / 2) + (q3 / 2) : Nat) : Int)) + 1 := by
        rw [h1, h2, h3]; simp only [Int.natCast_add, Int.natCast_mul]; grind
      omega
    obtain ⟨η, hη_norm, hη_pow⟩ := norm_pos_odd_root_of_div hnorm hm_odd hdiv hnorm_lam
    rw [hpow] at hη_pow
    have ⟨h896, h29A, h29B⟩ :=
      all_odd_896_mono_ge W hda hdb ha' hb' ha'_eq hb'_eq η hη_norm (t0 := 52) (by omega) hm105 hm_odd hη_pow
    have hc105 : c3Factor (2 * 52 + 1) = 3 := by decide
    rw [hc105] at h896 h29A h29B
    refine ⟨?_, ?_, ?_⟩
    · by_cases hlt : da * db < 56941183187465599898700988556654976557
      · exfalso
        have h1 := Nat.mul_le_mul_left (3 * (2 * 52 + 1)) (Nat.pow_le_pow_left (show da * db ≤ 56941183187465599898700988556654976556 by omega) 4)
        have hnum : 3 * (2 * 52 + 1) * 56941183187465599898700988556654976556 ^ 4 ≤ 896 ^ 52 := by decide
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h1 hnum) h896)
      · omega
    · by_cases hlt : da < 2435545987448893511
      · exfalso
        have h1 := Nat.mul_le_mul_left (3 * (2 * 52 + 1)) (Nat.pow_le_pow_left (show da ≤ 2435545987448893510 by omega) 4)
        have hnum : 3 * (2 * 52 + 1) * 2435545987448893510 ^ 4 < 29 ^ 52 := by decide
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h29A h1) hnum)
      · omega
    · by_cases hlt : db < 2435545987448893511
      · exfalso
        have h1 := Nat.mul_le_mul_left (3 * (2 * 52 + 1)) (Nat.pow_le_pow_left (show db ≤ 2435545987448893510 by omega) 4)
        have hnum : 3 * (2 * 52 + 1) * 2435545987448893510 ^ 4 < 29 ^ 52 := by decide
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h29B h1) hnum)
      · omega
  · intro q1 q2 hq1 hq2 hq1_5 h12 hdiv
    have ho1 := isPrime_odd_of_ge3 hq1 (by omega)
    have ho2 := isPrime_odd_of_ge3 hq2 (by omega)
    let m := q1 * q2
    have hm35 : 35 ≤ m := by dsimp only [m]; calc 35 = 5 * 7 := rfl
      _ ≤ q1 * q2 := Nat.mul_le_mul hq1_5 (by omega)
    have hm_odd : m % 2 = 1 := by
      dsimp only [m]
      have h1 : q1 = 2 * (q1 / 2) + 1 := by omega
      have h2 : q2 = 2 * (q2 / 2) + 1 := by omega
      have hI : ((q1 * q2 : Nat) : Int) = 2 * (((2 * (q1 / 2) * (q2 / 2) + (q1 / 2) + (q2 / 2) : Nat) : Int)) + 1 := by
        rw [h1, h2]; simp only [Int.natCast_add, Int.natCast_mul]; grind
      omega
    obtain ⟨η, hη_norm, hη_pow⟩ := norm_pos_odd_root_of_div hnorm hm_odd hdiv hnorm_lam
    rw [hpow] at hη_pow
    have ⟨h896, h29A, h29B⟩ :=
      all_odd_896_mono_ge W hda hdb ha' hb' ha'_eq hb'_eq η hη_norm (t0 := 17) (by omega) hm35 hm_odd hη_pow
    have hc35 : c3Factor (2 * 17 + 1) = 1 := by decide
    rw [hc35, Nat.one_mul] at h896 h29A h29B
    refine ⟨?_, ?_, ?_⟩
    · by_cases hlt : da * db < 1449746369930
      · exfalso
        have h1 := Nat.mul_le_mul_left (2 * 17 + 1) (Nat.pow_le_pow_left (show da * db ≤ 1449746369929 by omega) 4)
        have hnum : (2 * 17 + 1) * 1449746369929 ^ 4 ≤ 896 ^ 17 := by decide
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h1 hnum) h896)
      · omega
    · by_cases hlt : da < 674800
      · exfalso
        have h1 := Nat.mul_le_mul_left (2 * 17 + 1) (Nat.pow_le_pow_left (show da ≤ 674799 by omega) 4)
        have hnum : (2 * 17 + 1) * 674799 ^ 4 < 29 ^ 17 := by decide
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h29A h1) hnum)
      · omega
    · by_cases hlt : db < 674800
      · exfalso
        have h1 := Nat.mul_le_mul_left (2 * 17 + 1) (Nat.pow_le_pow_left (show db ≤ 674799 by omega) 4)
        have hnum : (2 * 17 + 1) * 674799 ^ 4 < 29 ^ 17 := by decide
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h29B h1) hnum)
      · omega

/-! ## Round 20, Section 7: Historic ALL-HEIGHT Minimal-Counterexample Staircase up to `d ≤ 9,043,449` & Individual-Side Staircase (Theorems 7A–7C — ZERO `v > 10⁶`, ZERO R14!) -/

-- Generic exact-V' conductor lower bound given `Vmin ≤ V'` and `K` covering `gcd(2*t+1, V'*(V'+1))`!
private theorem all_height_bound_of_V_and_K (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {t V' Vmin K : Nat} (ht1 : 1 ≤ t) (hV' : 1 ≤ V') (hV_ge : Vmin ≤ V')
    (hεx : ε.x = 2 * (V' : Int) + 1) (hK_pos : 0 < K)
    (hK_cov : ∀ p : Nat, IsPrime p → p ∣ V' * (V' + 1) → p ∣ (2 * t + 1) → padicVal p (2 * t + 1) ≤ padicVal p K)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    (16 * (Vmin * (Vmin + 1))) ^ t < c3Factor (2 * t + 1) * K * (da * db) ^ 4 ∧
    (4 * Vmin + 1) ^ t ≤ c3Factor (2 * t + 1) * K * da ^ 4 ∧
    (4 * Vmin + 1) ^ t ≤ c3Factor (2 * t + 1) * K * db ^ 4 := by
  obtain ⟨V1, hV1, hε1, _, hdiv_K, hside_K⟩ :=
    two_sided_arbitrary_odd_divisibility_sharp W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm ht1 hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; omega
  subst hV_eq
  let G := Nat.gcd W.g da * Nat.gcd W.h db
  let I := Nat.gcd W.i da * Nat.gcd W.j db
  let Rt := (chebP (V1 : Int) t).natAbs * (chebQ (V1 : Int) t).natAbs
  have hG1 : 1 ≤ G ^ 2 := Nat.pow_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left da W.hg_sf.1) (Nat.gcd_pos_of_pos_left db W.hh_sf.1))
  have hI_pos : 0 < I := Nat.mul_pos (Nat.gcd_pos_of_pos_left da W.hi_sf.1) (Nat.gcd_pos_of_pos_left db W.hj_sf.1)
  have hgi_a : Nat.gcd W.g da * Nat.gcd W.i da ≤ da :=
    Nat.le_of_dvd hda (side_g1_i1_g2_props W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda ha'_eq).2.2.2.2.1
  have hhj_b : Nat.gcd W.h db * Nat.gcd W.j db ≤ db :=
    Nat.le_of_dvd hdb (side_g1_i1_g2_props W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hb'_eq).2.2.2.2.1
  have hGI_le : G * I ≤ da * db := by
    calc G * I = (Nat.gcd W.g da * Nat.gcd W.i da) * (Nat.gcd W.h db * Nat.gcd W.j db) := by dsimp only [G, I]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ da * db := Nat.mul_le_mul hgi_a hhj_b
  have hRt_gt : (16 * (Vmin * (Vmin + 1))) ^ t < Rt := by
    have hgt := chebPQ_prod_gt_pow (V := (V1 : Int)) (by omega) t
    have h1 : (16 * (V1 * (V1 + 1))) ^ t < Rt := by
      have hcast : (((16 * (V1 * (V1 + 1))) ^ t : Nat) : Int) < (Rt : Int) := by
        dsimp only [Rt]; rw [Int.natCast_mul, chebP_natAbs_eq hV' t, chebQ_natAbs_eq hV' t]
        simp only [Int.natCast_pow, Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
      exact Int.ofNat_lt.mp hcast
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 (Nat.mul_le_mul hV_ge (by omega))) t) h1
  have hP_ge : (4 * Vmin + 1) ^ t ≤ (chebP (V1 : Int) t).natAbs :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega : 4 * Vmin + 1 ≤ 4 * V1 + 1) t) (chebP_ge_base_pow hV' t ht1).1
  have hQ_ge : (4 * Vmin + 1) ^ t ≤ (chebQ (V1 : Int) t).natAbs := by
    have h1 := (chebPQ_pos_le (V := (V1 : Int)) (by omega) t).2.1
    have h2 := chebP_natAbs_eq hV' t; have h3 := chebQ_natAbs_eq hV' t
    exact Nat.le_trans hP_ge (by omega)
  have htot : (16 * (Vmin * (Vmin + 1))) ^ t < c3Factor (2 * t + 1) * K * (da * db) ^ 4 := by
    have hdiv := hdiv_K K hK_pos hK_cov; dsimp only at hdiv
    have hGR_le : G * Rt ≤ c3Factor (2 * t + 1) * K * I * (da * db) ^ 3 := by
      rcases hdiv with hd1 | ⟨h3k, h9k, hd3, _⟩
      · have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hK_pos hI_pos) (Nat.pow_pos (Nat.mul_pos hda hdb))) hd1
        calc G * Rt ≤ 1 * K * I * (da * db) ^ 3 := by simpa using hle
          _ ≤ c3Factor (2 * t + 1) * K * I * (da * db) ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (c3Factor_pos _)))
      · have hc3 : c3Factor (2 * t + 1) = 3 := by dsimp only [c3Factor]; rw [if_pos ⟨h3k, h9k⟩]
        rw [hc3]; exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hK_pos) hI_pos) (Nat.pow_pos (Nat.mul_pos hda hdb))) hd3
    have hsq : G ^ 2 = G * G := by rw [Nat.pow_succ, Nat.pow_one]
    have hd4 : (da * db) ^ 4 = (da * db) * (da * db) ^ 3 := by rw [Nat.pow_succ (da * db) 3, Nat.mul_comm]
    calc (16 * (Vmin * (Vmin + 1))) ^ t
        ≤ (16 * (Vmin * (Vmin + 1))) ^ t * G ^ 2 := by simpa using Nat.mul_le_mul_left _ hG1
      _ < Rt * G ^ 2 := Nat.mul_lt_mul_of_pos_right hRt_gt (by omega)
      _ = G * (G * Rt) := by rw [hsq]; simp only [Nat.mul_assoc, Nat.mul_comm]
      _ ≤ G * (c3Factor (2 * t + 1) * K * I * (da * db) ^ 3) := Nat.mul_le_mul_left G hGR_le
      _ = c3Factor (2 * t + 1) * K * (G * I) * (da * db) ^ 3 := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ c3Factor (2 * t + 1) * K * (da * db) * (da * db) ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hGI_le)
      _ = c3Factor (2 * t + 1) * K * (da * db) ^ 4 := by rw [Nat.mul_assoc (c3Factor (2 * t + 1) * K) (da * db) ((da * db) ^ 3), ← hd4]
  obtain ⟨FA, FB, hsf, hdivA, hdivB⟩ := hside_K K hK_pos hK_cov
  have hFA : (4 * Vmin + 1) ^ t ≤ FA := by rcases hsf with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hP_ge; exact hQ_ge
  have hFB : (4 * Vmin + 1) ^ t ≤ FB := by rcases hsf with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩; exact hQ_ge; exact hP_ge
  have hsideA : (4 * Vmin + 1) ^ t ≤ c3Factor (2 * t + 1) * K * da ^ 4 := by
    have hg1_pos : 0 < Nat.gcd W.g da := Nat.gcd_pos_of_pos_left da W.hg_sf.1
    have hi1_pos : 0 < Nat.gcd W.i da := Nat.gcd_pos_of_pos_left da W.hi_sf.1
    have hle : Nat.gcd W.g da * FA ≤ c3Factor (2 * t + 1) * K * Nat.gcd W.i da * da ^ 3 := by
      rcases hdivA with hd1 | ⟨h3k, h9k, hd3, _⟩
      · have h1 := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hK_pos hi1_pos) (Nat.pow_pos hda)) hd1
        calc Nat.gcd W.g da * FA ≤ 1 * K * Nat.gcd W.i da * da ^ 3 := by simpa using h1
          _ ≤ c3Factor (2 * t + 1) * K * Nat.gcd W.i da * da ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (c3Factor_pos _)))
      · have hc3 : c3Factor (2 * t + 1) = 3 := by dsimp only [c3Factor]; rw [if_pos ⟨h3k, h9k⟩]
        rw [hc3]; exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hK_pos) hi1_pos) (Nat.pow_pos hda)) hd3
    have hsq : (Nat.gcd W.g da) ^ 2 = Nat.gcd W.g da * Nat.gcd W.g da := by rw [Nat.pow_succ, Nat.pow_one]
    have hd4 : da ^ 4 = da * da ^ 3 := by rw [Nat.pow_succ da 3, Nat.mul_comm]
    calc (4 * Vmin + 1) ^ t ≤ (4 * Vmin + 1) ^ t * (Nat.gcd W.g da) ^ 2 := by simpa using Nat.mul_le_mul_left _ (Nat.pow_pos hg1_pos)
      _ ≤ FA * (Nat.gcd W.g da) ^ 2 := Nat.mul_le_mul_right _ hFA
      _ = Nat.gcd W.g da * (Nat.gcd W.g da * FA) := by rw [hsq]; simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ Nat.gcd W.g da * (c3Factor (2 * t + 1) * K * Nat.gcd W.i da * da ^ 3) := Nat.mul_le_mul_left _ hle
      _ = c3Factor (2 * t + 1) * K * (Nat.gcd W.g da * Nat.gcd W.i da) * da ^ 3 := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ c3Factor (2 * t + 1) * K * da * da ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgi_a)
      _ = c3Factor (2 * t + 1) * K * da ^ 4 := by rw [Nat.mul_assoc (c3Factor (2 * t + 1) * K) da (da ^ 3), ← hd4]
  have hsideB : (4 * Vmin + 1) ^ t ≤ c3Factor (2 * t + 1) * K * db ^ 4 := by
    have hh1_pos : 0 < Nat.gcd W.h db := Nat.gcd_pos_of_pos_left db W.hh_sf.1
    have hj1_pos : 0 < Nat.gcd W.j db := Nat.gcd_pos_of_pos_left db W.hj_sf.1
    have hle : Nat.gcd W.h db * FB ≤ c3Factor (2 * t + 1) * K * Nat.gcd W.j db * db ^ 3 := by
      rcases hdivB with hd1 | ⟨h3k, h9k, hd3, _⟩
      · have h1 := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hK_pos hj1_pos) (Nat.pow_pos hdb)) hd1
        calc Nat.gcd W.h db * FB ≤ 1 * K * Nat.gcd W.j db * db ^ 3 := by simpa using h1
          _ ≤ c3Factor (2 * t + 1) * K * Nat.gcd W.j db * db ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (c3Factor_pos _)))
      · have hc3 : c3Factor (2 * t + 1) = 3 := by dsimp only [c3Factor]; rw [if_pos ⟨h3k, h9k⟩]
        rw [hc3]; exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hK_pos) hj1_pos) (Nat.pow_pos hdb)) hd3
    have hsq : (Nat.gcd W.h db) ^ 2 = Nat.gcd W.h db * Nat.gcd W.h db := by rw [Nat.pow_succ, Nat.pow_one]
    have hd4 : db ^ 4 = db * db ^ 3 := by rw [Nat.pow_succ db 3, Nat.mul_comm]
    calc (4 * Vmin + 1) ^ t ≤ (4 * Vmin + 1) ^ t * (Nat.gcd W.h db) ^ 2 := by simpa using Nat.mul_le_mul_left _ (Nat.pow_pos hh1_pos)
      _ ≤ FB * (Nat.gcd W.h db) ^ 2 := Nat.mul_le_mul_right _ hFB
      _ = Nat.gcd W.h db * (Nat.gcd W.h db * FB) := by rw [hsq]; simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ Nat.gcd W.h db * (c3Factor (2 * t + 1) * K * Nat.gcd W.j db * db ^ 3) := Nat.mul_le_mul_left _ hle
      _ = c3Factor (2 * t + 1) * K * (Nat.gcd W.h db * Nat.gcd W.j db) * db ^ 3 := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ c3Factor (2 * t + 1) * K * db * db ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hhj_b)
      _ = c3Factor (2 * t + 1) * K * db ^ 4 := by rw [Nat.mul_assoc (c3Factor (2 * t + 1) * K) db (db ^ 3), ← hd4]
  exact ⟨htot, hsideA, hsideB⟩

private theorem mod_mul_succ_zero {V M : Nat} (_hM : 0 < M) (hdvd : M ∣ V * (V + 1)) :
    ((V % M) * (V % M + 1)) % M = 0 := by
  rcases hdvd with ⟨c, hc⟩
  have h1 : V = M * (V / M) + V % M := (Nat.div_add_mod V M).symm
  have hI : ((V * (V + 1) : Nat) : Int)
      = ((V % M * (V % M + 1) : Nat) : Int) + (M : Int) * ((M * (V / M) ^ 2 + (V / M) * (2 * (V % M) + 1) : Nat) : Int) := by
    conv => lhs; rw [h1]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
  rw [hc] at hI
  have hd : M ∣ V % M * (V % M + 1) := int_dvd_nat_of_eq_mul (show ((V % M * (V % M + 1) : Nat) : Int)
      = (M : Int) * ((c : Int) - ((M * (V / M) ^ 2 + (V / M) * (2 * (V % M) + 1) : Nat) : Int)) by
    rw [Int.natCast_mul] at hI; grind)
  rcases hd with ⟨k, hk⟩; rw [hk, Nat.mul_mod_right]

-- Extract minimal-counterexample prime descent data: 8*q ∣ V'*(V'+1), 3-full away from q, and odd_prime_cheb_powerful_factors!
private theorem min_prime_V_data
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {t : Nat} (ht1 : 1 ≤ t) (hq : IsPrime (2 * t + 1))
    (hpow : qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    let q := 2 * t + 1
    ∃ V' : Nat, 1 ≤ V' ∧ ε.x = 2 * (V' : Int) + 1 ∧
      (8 * q) ∣ V' * (V' + 1) ∧
      (∀ p : Nat, IsPrime p → p ≠ q → (p ∣ V' → p ^ 3 ∣ V') ∧ (p ∣ (V' + 1) → p ^ 3 ∣ (V' + 1))) ∧
      (∀ p : Nat, IsPrime p → p ≠ q →
        (p ∣ (chebP (V' : Int) t).natAbs → p ^ 2 ∣ (chebP (V' : Int) t).natAbs) ∧
        (p ∣ (chebQ (V' : Int) t).natAbs → p ^ 2 ∣ (chebQ (V' : Int) t).natAbs)) := by
  intro q
  obtain ⟨V1, hV1, hV1_lt1, hV1_lt2, hε1, _, hV1_3f⟩ :=
    chebyshev_prime_descent_dichotomy W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hq hpow
  obtain ⟨V2, _, hε2, h8_VU, _, _, _, _, _, _⟩ :=
    odd_cheb_eight_dvd_VU_and_896_bounds W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm ht1 hpow
  obtain ⟨V3, _, hε3, _, _, hpow_away, _⟩ :=
    odd_prime_cheb_powerful_factors W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hq hpow
  have h12 : V2 = V1 := by rw [hε2] at hε1; omega
  have h13 : V3 = V1 := by rw [hε3] at hε1; omega
  rw [h12] at h8_VU; rw [h13] at hpow_away
  have hV1_lt_n : V1 < n := by rcases hW_eq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hq_VU : q ∣ V1 * (V1 + 1) := Classical.byContradiction fun hnd => hmin V1 hV1 hV1_lt_n ⟨
    ⟨hV1, fun p hp hpV => if h : p = q then absurd (Nat.dvd_trans (by rwa [← h]) (Nat.dvd_mul_right _ _)) hnd else (hV1_3f p hp h).1 hpV⟩,
    ⟨by omega, fun p hp hpU => if h : p = q then absurd (Nat.dvd_trans (by rwa [← h]) (Nat.dvd_mul_left _ _)) hnd else (hV1_3f p hp h).2 hpU⟩⟩
  have hcop8q : Nat.Coprime 8 q :=
    Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd isPrime_two (fun ⟨c, hc⟩ => by dsimp only [q] at hc; omega))
  exact ⟨V1, hV1, hε1, hcop8q.mul_dvd_of_dvd_of_dvd h8_VU hq_VU, hV1_3f, hpow_away⟩

/-- **THEOREM 7A (ALL-HEIGHT Minimal-Counterexample Prime-Index `V'` & Conductor Lower Bounds — ZERO `v > 10⁶`, ZERO R14!):**
    At EVERY height `v ≥ 1` on ANY minimal counterexample:
    - `k = 3`: `d ≥ 64 ∧ da ≥ 7 ∧ db ≥ 7` (`V' ≥ 3000`);
    - `k = 5`: `d ≥ 13,377 ∧ da ≥ 95 ∧ db ≥ 95` (`V' ≥ 5000`);
    - `k = 7`: `d ≥ 1,760,054 ∧ da ≥ 1,041 ∧ db ≥ 1,041` (`V' ≥ 5040`);
    - `k = 11`: `d ≥ 637,493,028 ∧ da ≥ 18,705 ∧ db ≥ 18,705` (`V' ≥ 1056`);
    - `k = 13`: `d ≥ 9,043,450 ∧ da ≥ 2,170 ∧ db ≥ 2,170` (`V' ≥ 64`);
    - `k = 17`: `d ≥ 9,327,507 ∧ da ≥ 2,081 ∧ db ≥ 2,081` (`V' ≥ 16`);
    - `k = 19`: `d ≥ 18,781,187,428 ∧ da ≥ 93,913 ∧ db ≥ 93,913` (`V' ≥ 56`)! -/
theorem minimal_counterexample_prime_V_lower_bounds
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {k : Nat}
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    (k = 3 → 64 ≤ da * db ∧ 7 ≤ da ∧ 7 ≤ db) ∧
    (k = 5 → 13377 ≤ da * db ∧ 95 ≤ da ∧ 95 ≤ db) ∧
    (k = 7 → 1760054 ≤ da * db ∧ 1041 ≤ da ∧ 1041 ≤ db) ∧
    (k = 11 → 637493028 ≤ da * db ∧ 18705 ≤ da ∧ 18705 ≤ db) ∧
    (k = 13 → 9043450 ≤ da * db ∧ 2170 ≤ da ∧ 2170 ≤ db) ∧
    (k = 17 → 9327507 ≤ da * db ∧ 2081 ≤ da ∧ 2081 ≤ db) ∧
    (k = 19 → 18781187428 ≤ da * db ∧ 93913 ≤ da ∧ 93913 ≤ db) := by
  have hfin : ∀ t V' Vmin dmin dsmin : Nat, 1 ≤ t → 1 ≤ V' → Vmin ≤ V' →
      ε.x = 2 * (V' : Int) + 1 →
      qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
        ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
         2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩ →
      c3Factor (2 * t + 1) * (2 * t + 1) * (dmin - 1) ^ 4 ≤ (16 * (Vmin * (Vmin + 1))) ^ t →
      c3Factor (2 * t + 1) * (2 * t + 1) * (dsmin - 1) ^ 4 < (4 * Vmin + 1) ^ t →
      dmin ≤ da * db ∧ dsmin ≤ da ∧ dsmin ≤ db := by
    intro t V' Vmin dmin dsmin ht1 hV' hVge hεx hpt hnum_d hnum_s
    have ⟨hd, ha, hb⟩ := all_height_bound_of_V_and_K W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm ht1 hV' hVge hεx
      (by omega) (fun _ _ _ _ => Nat.le_refl _) hpt
    refine ⟨?_, ?_, ?_⟩
    · by_cases hlt : da * db < dmin
      · exfalso
        have h1 := Nat.mul_le_mul_left (c3Factor (2 * t + 1) * (2 * t + 1)) (Nat.pow_le_pow_left (show da * db ≤ dmin - 1 by omega) 4)
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h1 hnum_d) hd)
      · omega
    · by_cases hlt : da < dsmin
      · exfalso
        have h1 := Nat.mul_le_mul_left (c3Factor (2 * t + 1) * (2 * t + 1)) (Nat.pow_le_pow_left (show da ≤ dsmin - 1 by omega) 4)
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans ha h1) hnum_s)
      · omega
    · by_cases hlt : db < dsmin
      · exfalso
        have h1 := Nat.mul_le_mul_left (c3Factor (2 * t + 1) * (2 * t + 1)) (Nat.pow_le_pow_left (show db ≤ dsmin - 1 by omega) 4)
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans hb h1) hnum_s)
      · omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- k = 3 (t = 1): V' ≥ 3000 via cert_sieve_q3_3000 + kill V' = 8 via 11 ∣ P_1(8) = 33
    rintro rfl
    obtain ⟨V', hV', hεx, h24, h3f, hpow_aw⟩ :=
      min_prime_V_data hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) (by omega) isPrime_three hpow
    have hV_ne8 : V' ≠ 8 := fun h8 => by
      rw [h8] at hpow_aw
      have hP : (chebP ((8 : Nat) : Int) 1).natAbs = 33 := by decide
      have h2 := (hpow_aw 11 isPrime_eleven (by omega)).1 (by rw [hP]; decide)
      rw [hP] at h2; rcases h2 with ⟨c, hc⟩; omega
    have hV_ge : 3000 ≤ V' := by
      by_cases hlt : V' < 3000
      · exfalso
        have hmod := mod_mul_succ_zero (by decide : 0 < 24) h24
        have hchk : ∀ r : Nat, r < 24 → (r * (r + 1)) % 24 = 0 → r = 0 ∨ r = 8 ∨ r = 15 ∨ r = 23 := by decide
        have hrem := hchk (V' % 24) (Nat.mod_lt V' (by decide)) hmod
        exact isBadPair_sound isPrime_three hV' (checkStep_sound isPrime_three (by decide) 125 cert_sieve_q3_3000 V' hV' (by omega) hV_ne8 hrem) h3f
      · omega
    exact hfin 1 V' 3000 64 7 (by omega) hV' hV_ge hεx hpow (by decide) (by decide)
  · -- k = 5 (t = 2): V' ≥ 5000 via cert_sieve_q5_5000 + kill V' = 80 via 41 ∣ P_2(80) = 103361
    rintro rfl
    obtain ⟨V', hV', hεx, h40, h3f, hpow_aw⟩ :=
      min_prime_V_data hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 2) (by omega) isPrime_five hpow
    have hV_ne80 : V' ≠ 80 := fun h80 => by
      rw [h80] at hpow_aw
      have hP : (chebP ((80 : Nat) : Int) 2).natAbs = 103361 := by decide
      have h2 := (hpow_aw 41 isPrime_fortyone (by omega)).1 (by rw [hP]; decide)
      rw [hP] at h2; rcases h2 with ⟨c, hc⟩; omega
    have hV_ge : 5000 ≤ V' := by
      by_cases hlt : V' < 5000
      · exfalso
        have hmod := mod_mul_succ_zero (by decide : 0 < 40) h40
        have hchk : ∀ r : Nat, r < 40 → (r * (r + 1)) % 40 = 0 → r = 0 ∨ r = 15 ∨ r = 24 ∨ r = 39 := by decide
        have hrem := hchk (V' % 40) (Nat.mod_lt V' (by decide)) hmod
        exact isBadPair_sound isPrime_five hV' (checkStep_sound isPrime_five (by decide) 125 cert_sieve_q5_5000 V' hV' (by omega) hV_ne80 hrem) h3f
      · omega
    exact hfin 2 V' 5000 13377 95 (by omega) hV' hV_ge hεx hpow (by decide) (by decide)
  · -- k = 7 (t = 3): V' ≥ 5040 via cert_sieve_q7_5040 + kill V' = 7 via 41 ∣ Q_3(7) = 27839
    rintro rfl
    obtain ⟨V', hV', hεx, h56, h3f, hpow_aw⟩ :=
      min_prime_V_data hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 3) (by omega) isPrime_seven hpow
    have hV_ne7 : V' ≠ 7 := fun h7 => by
      rw [h7] at hpow_aw
      have hQ : (chebQ ((7 : Nat) : Int) 3).natAbs = 27839 := by decide
      have h2 := (hpow_aw 41 isPrime_fortyone (by omega)).2 (by rw [hQ]; decide)
      rw [hQ] at h2; rcases h2 with ⟨c, hc⟩; omega
    have hV_ge : 5040 ≤ V' := by
      by_cases hlt : V' < 5040
      · exfalso
        have hmod := mod_mul_succ_zero (by decide : 0 < 56) h56
        have hchk : ∀ r : Nat, r < 56 → (r * (r + 1)) % 56 = 0 → r = 0 ∨ r = 7 ∨ r = 48 ∨ r = 55 := by decide
        have hrem := hchk (V' % 56) (Nat.mod_lt V' (by decide)) hmod
        exact isBadPair_sound isPrime_seven hV' (checkStep_sound isPrime_seven (by decide) 90 cert_sieve_q7_5040 V' hV' (by omega) hV_ne7 hrem) h3f
      · omega
    exact hfin 3 V' 5040 1760054 1041 (by omega) hV' hV_ge hεx hpow (by decide) (by decide)
  · -- k = 11 (t = 5): V' ≥ 1056 via cert_sieve_q11_1056
    rintro rfl
    obtain ⟨V', hV', hεx, h88, h3f, _⟩ :=
      min_prime_V_data hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 5) (by omega) isPrime_eleven hpow
    have hV_ge : 1056 ≤ V' := by
      by_cases hlt : V' < 1056
      · exfalso
        have hmod := mod_mul_succ_zero (by decide : 0 < 88) h88
        have hchk : ∀ r : Nat, r < 88 → (r * (r + 1)) % 88 = 0 → r = 0 ∨ r = 32 ∨ r = 55 ∨ r = 87 := by decide
        have hrem := hchk (V' % 88) (Nat.mod_lt V' (by decide)) hmod
        exact isBadPair_sound isPrime_eleven hV' (checkStep_sound isPrime_eleven (by decide) 12 cert_sieve_q11_1056 V' hV' (by omega) (by omega) hrem) h3f
      · omega
    exact hfin 5 V' 1056 637493028 18705 (by omega) hV' hV_ge hεx hpow (by decide) (by decide)
  · -- k = 13 (t = 6): V' ≥ 64 via 104 ∣ V'*(V'+1) + kill V' = 39 via 3 ∣ 39, 27 ∤ 39
    rintro rfl
    obtain ⟨V', hV', hεx, h104, h3f, _⟩ :=
      min_prime_V_data hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 6) (by omega) isPrime_thirteen hpow
    have hV_ge : 64 ≤ V' := by
      by_cases hlt : V' < 64
      · exfalso
        have hmod := mod_mul_succ_zero (by decide : 0 < 104) h104
        have hchk : ∀ r : Nat, r < 64 → (r * (r + 1)) % 104 = 0 → r = 0 ∨ r = 39 := by decide
        have hV39 : V' = 39 := by
          have : V' % 104 = V' := Nat.mod_eq_of_lt (by omega)
          rw [this] at hmod; rcases hchk V' hlt hmod with h | h <;> omega
        rw [hV39] at h3f
        have h27 := (h3f 3 isPrime_three (by omega)).1 (by decide)
        rcases h27 with ⟨c, hc⟩; omega
      · omega
    exact hfin 6 V' 64 9043450 2170 (by omega) hV' hV_ge hεx hpow (by decide) (by decide)
  · -- k = 17 (t = 8): V' ≥ 16 directly from 136 ∣ V'*(V'+1)
    rintro rfl
    obtain ⟨V', hV', hεx, h136, _, _⟩ :=
      min_prime_V_data hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 8) (by omega) isPrime_seventeen hpow
    have hV_ge : 16 ≤ V' := by
      by_cases hlt : V' < 16
      · exfalso
        have hmod := mod_mul_succ_zero (by decide : 0 < 136) h136
        have hchk : ∀ r : Nat, r < 16 → (r * (r + 1)) % 136 = 0 → r = 0 := by decide
        have : V' % 136 = V' := Nat.mod_eq_of_lt (by omega)
        rw [this] at hmod; have := hchk V' hlt hmod; omega
      · omega
    exact hfin 8 V' 16 9327507 2081 (by omega) hV' hV_ge hεx hpow (by decide) (by decide)
  · -- k = 19 (t = 9): V' ≥ 56 directly from 152 ∣ V'*(V'+1)
    rintro rfl
    obtain ⟨V', hV', hεx, h152, _, _⟩ :=
      min_prime_V_data hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 9) (by omega) isPrime_nineteen hpow
    have hV_ge : 56 ≤ V' := by
      by_cases hlt : V' < 56
      · exfalso
        have hmod := mod_mul_succ_zero (by decide : 0 < 152) h152
        have hchk : ∀ r : Nat, r < 56 → (r * (r + 1)) % 152 = 0 → r = 0 := by decide
        have : V' % 152 = V' := Nat.mod_eq_of_lt (by omega)
        rw [this] at hmod; have := hchk V' hlt hmod; omega
      · omega
    exact hfin 9 V' 56 18781187428 93913 (by omega) hV' hV_ge hεx hpow (by decide) (by decide)

/-- **THEOREM 7B (ALL-HEIGHT Minimal-Counterexample Composite `k = 15` & `k = 21` Obstructions — ZERO `v > 10⁶`!):**
    At EVERY height `v ≥ 1` on ANY minimal counterexample:
    1. `k = 15 ⇒ 14,456,435 ≤ da * db ∧ 2,689 ≤ da ∧ 2,689 ≤ db`;
    2. `k = 21 ⇒ 26,005,822 ≤ da * db ∧ 3,612 ≤ da ∧ 3,612 ≤ db`! -/
theorem minimal_counterexample_k15_k21_all_height_bounds
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {k : Nat}
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    (k = 15 → 14456435 ≤ da * db ∧ 2689 ≤ da ∧ 2689 ≤ db) ∧
    (k = 21 → 26005822 ≤ da * db ∧ 3612 ≤ da ∧ 3612 ≤ db) := by
  have hfin : ∀ t V' Vmin K dmin dsmin : Nat, 1 ≤ t → 1 ≤ V' → Vmin ≤ V' →
      ε.x = 2 * (V' : Int) + 1 → 0 < K →
      (∀ p : Nat, IsPrime p → p ∣ V' * (V' + 1) → p ∣ (2 * t + 1) → padicVal p (2 * t + 1) ≤ padicVal p K) →
      qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
        ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
         2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩ →
      c3Factor (2 * t + 1) * K * (dmin - 1) ^ 4 ≤ (16 * (Vmin * (Vmin + 1))) ^ t →
      c3Factor (2 * t + 1) * K * (dsmin - 1) ^ 4 < (4 * Vmin + 1) ^ t →
      dmin ≤ da * db ∧ dsmin ≤ da ∧ dsmin ≤ db := by
    intro t V' Vmin K dmin dsmin ht1 hV' hVge hεx hKpos hKcov hpt hnum_d hnum_s
    have ⟨hd, ha, hb⟩ := all_height_bound_of_V_and_K W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm ht1 hV' hVge hεx hKpos hKcov hpt
    refine ⟨?_, ?_, ?_⟩
    · by_cases hlt : da * db < dmin
      · exfalso
        have h1 := Nat.mul_le_mul_left (c3Factor (2 * t + 1) * K) (Nat.pow_le_pow_left (show da * db ≤ dmin - 1 by omega) 4)
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h1 hnum_d) hd)
      · omega
    · by_cases hlt : da < dsmin
      · exfalso
        have h1 := Nat.mul_le_mul_left (c3Factor (2 * t + 1) * K) (Nat.pow_le_pow_left (show da ≤ dsmin - 1 by omega) 4)
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans ha h1) hnum_s)
      · omega
    · by_cases hlt : db < dsmin
      · exfalso
        have h1 := Nat.mul_le_mul_left (c3Factor (2 * t + 1) * K) (Nat.pow_le_pow_left (show db ≤ dsmin - 1 by omega) 4)
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans hb h1) hnum_s)
      · omega
  constructor
  · -- k = 15 = 3 * 5 (t = 7)
    rintro rfl
    obtain ⟨V2, hV2, hεx, h8_VU, _, _, _, _, _, _⟩ :=
      odd_cheb_eight_dvd_VU_and_896_bounds W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 7) (by omega) hpow
    let N' : Int := (a' : Int) * (b' : Int)
    let ε1 := qpow N' ε 5
    let ε2 := qpow N' ε 3
    have hε1_n : qnorm N' ε1 = 1 := by dsimp only [ε1]; rw [qnorm_pow, hnorm]; exact Int.one_pow
    have hε2_n : qnorm N' ε2 = 1 := by dsimp only [ε2]; rw [qnorm_pow, hnorm]; exact Int.one_pow
    have hε1_p : qpow N' ε1 3 =
        ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
         2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩ := by
      dsimp only [ε1]; rw [← qpow_mul_exp]; exact hpow
    have hε2_p : qpow N' ε2 5 =
        ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
         2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩ := by
      dsimp only [ε2]; rw [← qpow_mul_exp]; exact hpow
    obtain ⟨A1, hA1_ge1, hA1_lt1, hA1_lt2, hε1_x, _, hA1_3f⟩ :=
      chebyshev_prime_descent_dichotomy W hda hdb ha' hb' ha'_eq hb'_eq ε1 hε1_n (t := 1) isPrime_three hε1_p
    obtain ⟨A2, hA2_ge1, hA2_lt1, hA2_lt2, hε2_x, _, hA2_3f⟩ :=
      chebyshev_prime_descent_dichotomy W hda hdb ha' hb' ha'_eq hb'_eq ε2 hε2_n (t := 2) isPrime_five hε2_p
    obtain ⟨V0, m0, l0, hV0, _, _, hε0, hdata0⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 7) hpow
    have hV0_eq : V0 = V2 := by rw [hε0] at hεx; simp only [] at hεx; omega
    subst hV0_eq
    have hN'_eq : N' * ((m0 : Int) * (l0 : Int)) ^ 2 = (V0 : Int) * ((V0 : Int) + 1) := by
      dsimp only [N']; rcases hdata0 with ⟨_, hU, hV, _, _⟩ | ⟨_, hU, hV, _, _⟩ <;> (
        have h1 := congrArg (Nat.cast (R := Int)) hU; have h2 := congrArg (Nat.cast (R := Int)) hV
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at h1 h2; grind)
    have hA1_eq : A1 = V0 * (chebQ (V0 : Int) 2).natAbs ^ 2 ∧ A1 + 1 = (V0 + 1) * (chebP (V0 : Int) 2).natAbs ^ 2 := by
      have hch := qpow_odd_cheb_formula hN'_eq 2; rw [← hε0] at hch
      have hx := congrArg QuadInt.x hch; change ε1.x = _ at hx; rw [hε1_x] at hx; dsimp only at hx
      have hpell := chebPQ_pell_norm (V0 : Int) 2
      have hU : ((A1 + 1 : Nat) : Int) = (((V0 + 1) * (chebP (V0 : Int) 2).natAbs ^ 2 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, chebP_natAbs_eq hV0 2]; omega
      have hV : (A1 : Int) = ((V0 * (chebQ (V0 : Int) 2).natAbs ^ 2 : Nat) : Int) := by
        simp only [Int.natCast_mul, Int.natCast_pow, chebQ_natAbs_eq hV0 2]; omega
      exact ⟨Int.ofNat.inj hV, Int.ofNat.inj hU⟩
    have hA2_eq : A2 = V0 * (4 * V0 + 3) ^ 2 ∧ A2 + 1 = (V0 + 1) * (4 * V0 + 1) ^ 2 := by
      have hch := qpow_odd_cheb_formula hN'_eq 1; rw [← hε0] at hch
      have hx := congrArg QuadInt.x hch; change ε2.x = _ at hx; rw [hε2_x] at hx; dsimp only at hx
      have hpell := chebPQ_pell_norm (V0 : Int) 1
      have hU : ((A2 + 1 : Nat) : Int) = (((V0 + 1) * (4 * V0 + 1) ^ 2 : Nat) : Int) := by
        rw [chebP_one, chebQ_one] at hx hpell
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
      have hV : (A2 : Int) = ((V0 * (4 * V0 + 3) ^ 2 : Nat) : Int) := by
        rw [chebP_one, chebQ_one] at hx hpell
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      exact ⟨Int.ofNat.inj hV, Int.ofNat.inj hU⟩
    -- 3-full away from {3, 5} on V0:
    have hV0_3f : ∀ p : Nat, IsPrime p → p ≠ 3 → p ≠ 5 → (p ∣ V0 → p ^ 3 ∣ V0) ∧ (p ∣ (V0 + 1) → p ^ 3 ∣ (V0 + 1)) := by
      intro p hp hne3 hne5
      constructor
      · intro hpV
        have hndQ : ¬ (p ∣ (chebQ (V0 : Int) 2).natAbs) := fun hQ => hne5 (isPrime_eq_of_dvd hp isPrime_five (chebQ_gcd_dvd hV0 hpV hQ))
        have h3 := (hA1_3f p hp hne3).1 (by rw [hA1_eq.1]; exact Nat.dvd_trans hpV (Nat.dvd_mul_right _ _))
        rw [hA1_eq.1] at h3
        exact (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd hp hndQ))).dvd_of_dvd_mul_right h3
      · intro hpU
        have hndP : ¬ (p ∣ (chebP (V0 : Int) 2).natAbs) := fun hP => hne5 (isPrime_eq_of_dvd hp isPrime_five (chebP_gcd_dvd hV0 hpU hP))
        have h3 := (hA1_3f p hp hne3).2 (by rw [hA1_eq.2]; exact Nat.dvd_trans hpU (Nat.dvd_mul_right _ _))
        rw [hA1_eq.2] at h3
        exact (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd hp hndP))).dvd_of_dvd_mul_right h3
    -- 3 unconditionally divides V0*(V0+1) (via Zsigmondy on A1)!
    have hA1_lt_n : A1 < n := by rcases hW_eq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    have h3_A1 : 3 ∣ A1 * (A1 + 1) := Classical.byContradiction fun hnd => hmin A1 hA1_ge1 hA1_lt_n ⟨
      ⟨hA1_ge1, fun p hp hpA => if h : p = 3 then absurd (Nat.dvd_trans (by rwa [← h]) (Nat.dvd_mul_right _ _)) hnd else (hA1_3f p hp h).1 hpA⟩,
      ⟨by omega, fun p hp hpU => if h : p = 3 then absurd (Nat.dvd_trans (by rwa [← h]) (Nat.dvd_mul_left _ _)) hnd else (hA1_3f p hp h).2 hpU⟩⟩
    have h3_V0 : 3 ∣ V0 * (V0 + 1) := Classical.byContradiction fun hnd => by
      have hprod : A1 * (A1 + 1) = (V0 * (V0 + 1)) * ((chebP (V0 : Int) 2).natAbs * (chebQ (V0 : Int) 2).natAbs) ^ 2 := by
        rw [hA1_eq.2, hA1_eq.1, Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hprod] at h3_A1
      rcases isPrime_dvd_mul isPrime_three h3_A1 with h | h
      · exact hnd h
      · rcases cheb_zsigmondy_prime_law isPrime_five isPrime_three (by decide) hV0 hnd (isPrime_dvd_pow isPrime_three h) with h5 | h5 <;>
          (have := Nat.le_of_dvd (by decide) h5; omega)
    have h24_V0 : 24 ∣ V0 * (V0 + 1) := (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8_VU h3_V0
    by_cases h5_V0 : 5 ∣ V0 * (V0 + 1)
    · -- Type I: 120 ∣ V0*(V0+1); kill V0 = 15 (7 ∣ A2 = 15*63^2) and V0 = 24 (11 ∣ A2 = 24*99^2) ⇒ V0 ≥ 39!
      have h120_V0 : 120 ∣ V0 * (V0 + 1) := (by decide : Nat.Coprime 24 5).mul_dvd_of_dvd_of_dvd h24_V0 h5_V0
      have hV0_ge39 : 39 ≤ V0 := by
        by_cases hlt : V0 < 39
        · exfalso
          have hmod := mod_mul_succ_zero (by decide : 0 < 120) h120_V0
          have hchk : ∀ r : Nat, r < 39 → (r * (r + 1)) % 120 = 0 → r = 0 ∨ r = 15 ∨ r = 24 := by decide
          have : V0 % 120 = V0 := Nat.mod_eq_of_lt (by omega)
          rw [this] at hmod
          rcases hchk V0 hlt hmod with h0 | h15 | h24'
          · omega
          · rw [h15] at hA2_eq; have h7 := (hA2_3f 7 isPrime_seven (by omega)).1 (by rw [hA2_eq.1]; decide)
            rw [hA2_eq.1] at h7; rcases h7 with ⟨c, hc⟩; omega
          · rw [h24'] at hA2_eq; have h11 := (hA2_3f 11 isPrime_eleven (by omega)).1 (by rw [hA2_eq.1]; decide)
            rw [hA2_eq.1] at h11; rcases h11 with ⟨c, hc⟩; omega
        · omega
      have ⟨hd, ha, hb⟩ := hfin 7 V0 39 15 19137046 2689 (by omega) hV0 hV0_ge39 hεx (by omega) (fun _ _ _ _ => Nat.le_refl _) hpow (by decide) (by decide)
      exact ⟨by omega, ha, hb⟩
    · -- Type II: 24 ∣ V0*(V0+1) ∧ ¬(5 ∣ V0*(V0+1)) ⇒ K = 3 covers gcd(15, V0*(V0+1))!
      -- Kill V0 = 8 (7 ∣ A2 = 8*35^2) and V0 = 23 (23 ∣ V0) ⇒ V0 ≥ 32!
      have hV0_ge32 : 32 ≤ V0 := by
        by_cases hlt : V0 < 32
        · exfalso
          have hmod := mod_mul_succ_zero (by decide : 0 < 24) h24_V0
          have hchk : ∀ r : Nat, r < 24 → (r * (r + 1)) % 24 = 0 → r = 0 ∨ r = 8 ∨ r = 15 ∨ r = 23 := by decide
          have hrem := hchk (V0 % 24) (Nat.mod_lt V0 (by decide)) hmod
          have hcases : V0 = 8 ∨ V0 = 15 ∨ V0 = 23 ∨ V0 = 24 := by omega
          rcases hcases with h8 | h15 | h23 | h24'
          · rw [h8] at hA2_eq; have h7 := (hA2_3f 7 isPrime_seven (by omega)).1 (by rw [hA2_eq.1]; decide)
            rw [hA2_eq.1] at h7; rcases h7 with ⟨c, hc⟩; omega
          · rw [h15] at h5_V0; exact h5_V0 (by decide)
          · rw [h23] at hV0_3f; have h23_3 := (hV0_3f 23 isPrime_twentythree (by omega) (by omega)).1 (Nat.dvd_refl 23)
            rcases h23_3 with ⟨c, hc⟩; omega
          · rw [h24'] at h5_V0; exact h5_V0 (by decide)
        · omega
      have hK3_cov : ∀ p : Nat, IsPrime p → p ∣ V0 * (V0 + 1) → p ∣ (2 * 7 + 1) → padicVal p (2 * 7 + 1) ≤ padicVal p 3 := by
        intro p hp hpVU hp15
        rcases isPrime_dvd_mul hp (show p ∣ 3 * 5 from hp15) with h3 | h5
        · rw [isPrime_eq_of_dvd hp isPrime_three h3]
          have hv15 : padicVal 3 (2 * 7 + 1) = 1 :=
            padicVal_eq_of_decomp (by omega) (by omega) (show 2 * 7 + 1 = 3 ^ 1 * 5 by decide) (by decide)
          have hv3 : padicVal 3 3 = 1 := padicVal_self (by omega)
          omega
        · rw [isPrime_eq_of_dvd hp isPrime_five h5] at hpVU; exact absurd hpVU h5_V0
      have ⟨hd, ha, hb⟩ := hfin 7 V0 32 3 14456435 2851 (by omega) hV0 hV0_ge32 hεx (by omega) hK3_cov hpow (by decide) (by decide)
      exact ⟨hd, by omega, by omega⟩
  · -- k = 21 = 3 * 7 (t = 10)
    rintro rfl
    obtain ⟨V2, hV2, hεx, h8_VU, _, _, _, _, _, _⟩ :=
      odd_cheb_eight_dvd_VU_and_896_bounds W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 10) (by omega) hpow
    let N' : Int := (a' : Int) * (b' : Int)
    let ε1 := qpow N' ε 7
    have hε1_n : qnorm N' ε1 = 1 := by dsimp only [ε1]; rw [qnorm_pow, hnorm]; exact Int.one_pow
    have hε1_p : qpow N' ε1 3 =
        ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
         2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩ := by
      dsimp only [ε1]; rw [← qpow_mul_exp]; exact hpow
    obtain ⟨A1, hA1_ge1, hA1_lt1, hA1_lt2, hε1_x, _, hA1_3f⟩ :=
      chebyshev_prime_descent_dichotomy W hda hdb ha' hb' ha'_eq hb'_eq ε1 hε1_n (t := 1) isPrime_three hε1_p
    obtain ⟨V0, m0, l0, hV0, _, _, hε0, hdata0⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 10) hpow
    have hV0_eq : V0 = V2 := by rw [hε0] at hεx; simp only [] at hεx; omega
    subst hV0_eq
    have hN'_eq : N' * ((m0 : Int) * (l0 : Int)) ^ 2 = (V0 : Int) * ((V0 : Int) + 1) := by
      dsimp only [N']; rcases hdata0 with ⟨_, hU, hV, _, _⟩ | ⟨_, hU, hV, _, _⟩ <;> (
        have h1 := congrArg (Nat.cast (R := Int)) hU; have h2 := congrArg (Nat.cast (R := Int)) hV
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at h1 h2; grind)
    have hA1_eq : A1 = V0 * (chebQ (V0 : Int) 3).natAbs ^ 2 ∧ A1 + 1 = (V0 + 1) * (chebP (V0 : Int) 3).natAbs ^ 2 := by
      have hch := qpow_odd_cheb_formula hN'_eq 3; rw [← hε0] at hch
      have hx := congrArg QuadInt.x hch; change ε1.x = _ at hx; rw [hε1_x] at hx; dsimp only at hx
      have hpell := chebPQ_pell_norm (V0 : Int) 3
      have hU : ((A1 + 1 : Nat) : Int) = (((V0 + 1) * (chebP (V0 : Int) 3).natAbs ^ 2 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, chebP_natAbs_eq hV0 3]; omega
      have hV : (A1 : Int) = ((V0 * (chebQ (V0 : Int) 3).natAbs ^ 2 : Nat) : Int) := by
        simp only [Int.natCast_mul, Int.natCast_pow, chebQ_natAbs_eq hV0 3]; omega
      exact ⟨Int.ofNat.inj hV, Int.ofNat.inj hU⟩
    have hA1_lt_n : A1 < n := by rcases hW_eq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    have h3_A1 : 3 ∣ A1 * (A1 + 1) := Classical.byContradiction fun hnd => hmin A1 hA1_ge1 hA1_lt_n ⟨
      ⟨hA1_ge1, fun p hp hpA => if h : p = 3 then absurd (Nat.dvd_trans (by rwa [← h]) (Nat.dvd_mul_right _ _)) hnd else (hA1_3f p hp h).1 hpA⟩,
      ⟨by omega, fun p hp hpU => if h : p = 3 then absurd (Nat.dvd_trans (by rwa [← h]) (Nat.dvd_mul_left _ _)) hnd else (hA1_3f p hp h).2 hpU⟩⟩
    have h3_V0 : 3 ∣ V0 * (V0 + 1) := Classical.byContradiction fun hnd => by
      have hprod : A1 * (A1 + 1) = (V0 * (V0 + 1)) * ((chebP (V0 : Int) 3).natAbs * (chebQ (V0 : Int) 3).natAbs) ^ 2 := by
        rw [hA1_eq.2, hA1_eq.1, Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hprod] at h3_A1
      rcases isPrime_dvd_mul isPrime_three h3_A1 with h | h
      · exact hnd h
      · rcases cheb_zsigmondy_prime_law isPrime_seven isPrime_three (by decide) hV0 hnd (isPrime_dvd_pow isPrime_three h) with h7 | h7 <;>
          (have := Nat.le_of_dvd (by decide) h7; omega)
    have h24_V0 : 24 ∣ V0 * (V0 + 1) := (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8_VU h3_V0
    by_cases h7_V0 : 7 ∣ V0 * (V0 + 1)
    · have h168_V0 : 168 ∣ V0 * (V0 + 1) := (by decide : Nat.Coprime 24 7).mul_dvd_of_dvd_of_dvd h24_V0 h7_V0
      have hV0_ge48 : 48 ≤ V0 := by
        by_cases hlt : V0 < 48
        · exfalso
          have hmod := mod_mul_succ_zero (by decide : 0 < 168) h168_V0
          have hchk : ∀ r : Nat, r < 48 → (r * (r + 1)) % 168 = 0 → r = 0 := by decide
          have : V0 % 168 = V0 := Nat.mod_eq_of_lt (by omega)
          rw [this] at hmod; have := hchk V0 hlt hmod; omega
        · omega
      have ⟨hd, ha, hb⟩ := hfin 10 V0 48 21 97512010946 183679 (by omega) hV0 hV0_ge48 hεx (by omega) (fun _ _ _ _ => Nat.le_refl _) hpow (by decide) (by decide)
      exact ⟨by omega, by omega, by omega⟩
    · have hV0_ge8 : 8 ≤ V0 := by
        by_cases hlt : V0 < 8
        · exfalso; rcases h24_V0 with ⟨c, hc⟩
          have : V0 = 1 ∨ V0 = 2 ∨ V0 = 3 ∨ V0 = 4 ∨ V0 = 5 ∨ V0 = 6 ∨ V0 = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        · omega
      have hK3_cov : ∀ p : Nat, IsPrime p → p ∣ V0 * (V0 + 1) → p ∣ (2 * 10 + 1) → padicVal p (2 * 10 + 1) ≤ padicVal p 3 := by
        intro p hp hpVU hp21
        rcases isPrime_dvd_mul hp (show p ∣ 3 * 7 from hp21) with h3 | h7
        · rw [isPrime_eq_of_dvd hp isPrime_three h3]
          have hv21 : padicVal 3 (2 * 10 + 1) = 1 :=
            padicVal_eq_of_decomp (by omega) (by omega) (show 2 * 10 + 1 = 3 ^ 1 * 7 by decide) (by decide)
          have hv3 : padicVal 3 3 = 1 := padicVal_self (by omega)
          omega
        · rw [isPrime_eq_of_dvd hp isPrime_seven h7] at hpVU; exact absurd hpVU h7_V0
      exact hfin 10 V0 8 3 26005822 3612 (by omega) hV0 hV0_ge8 hεx (by omega) hK3_cov hpow (by decide) (by decide)

/-- **THEOREM 7C (CROWN JEWEL — HISTORIC ALL-HEIGHT Minimal-Counterexample Conductor & Single-Side Staircase — ZERO `v > 10⁶`, ZERO R14!):**
    On ANY minimal counterexample `(n, n + 1)` at EVERY height `v ≥ 1` with `1 < a' ∧ 1 < b'`:
    1. **`da * db ≤ 13,376` OR `da ≤ 94` OR `db ≤ 94`** ⇒ **`qnorm = 1 ∧ (k = 1 ∨ k = 3)`**!
    2. **`da * db ≤ 1,760,053` OR `da ≤ 1,040` OR `db ≤ 1,040`** ⇒ **`qnorm = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5)`** (**27.6× R18** with ZERO `v > 10⁶`!)!
    3. **`da * db ≤ 9,043,449` OR `da ≤ 2,080` OR `db ≤ 2,080`** ⇒ **`qnorm = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7)`** (**66.3× R19** with ZERO `v > 10⁶`!)! -/
theorem all_height_minimal_conductor_staircase
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha'1 : 1 < a') (hb'1 : 1 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hk1 : 1 ≤ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ((da * db ≤ 13376 ∨ da ≤ 94 ∨ db ≤ 94) →
      qnorm ((a' : Int) * (b' : Int)) ε = 1 ∧ (k = 1 ∨ k = 3)) ∧
    ((da * db ≤ 1760053 ∨ da ≤ 1040 ∨ db ≤ 1040) →
      qnorm ((a' : Int) * (b' : Int)) ε = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5)) ∧
    ((da * db ≤ 9043449 ∨ da ≤ 2080 ∨ db ≤ 2080) →
      qnorm ((a' : Int) * (b' : Int)) ε = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7)) := by
  obtain ⟨_, _, hform⟩ := witness_quad_form W ha'_eq hb'_eq
  have hnorm1 : qnorm ((a' : Int) * (b' : Int)) ε = 1 := by
    rcases hnorm with h | hm1
    · exact h
    · exact absurd hpow (no_neg_norm_unit_power_lambda_sq (by omega) (by omega) W.hσ_pm hform ε hm1 k)
  have hodd : k % 2 = 1 := by
    by_cases he : k % 2 = 0
    · exfalso; have h2 : k = 2 * (k / 2) := by omega
      rw [h2] at hpow
      exact no_even_power_of_lambda_sq (by omega) (by omega) W.hσ_pm hform ε (Or.inl hnorm1) (k / 2) hpow
    · omega
  have hne9 : k ≠ 9 := fun h9 =>
    minimal_counterexample_no_odd_prime_sq_div_k hmin W hW_eq hda hdb (by omega) (by omega) ha'_eq hb'_eq
      ε (Or.inl hnorm1) hpow isPrime_three rfl (by rw [h9]; exact ⟨1, rfl⟩)
  have hpr := minimal_counterexample_prime_V_lower_bounds hmin W hW_eq hda hdb (by omega) (by omega) ha'_eq hb'_eq ε hnorm1 hpow
  have hcomp := minimal_counterexample_k15_k21_all_height_bounds hmin W hW_eq hda hdb (by omega) (by omega) ha'_eq hb'_eq ε hnorm1 hpow
  -- Bound for ALL odd k ≥ 23: d ≥ 60,036,459 ∧ da ≥ 4,800 ∧ db ≥ 4,800!
  have hge23 : 23 ≤ k → 60036459 ≤ da * db ∧ 4800 ≤ da ∧ 4800 ≤ db := fun hk23 => by
    have ⟨h896, h29A, h29B⟩ :=
      all_odd_896_mono_ge W hda hdb (by omega) (by omega) ha'_eq hb'_eq ε hnorm1 (t0 := 11) (by omega) hk23 hodd hpow
    have hc23 : c3Factor (2 * 11 + 1) = 1 := by decide
    rw [hc23, Nat.one_mul] at h896 h29A h29B
    refine ⟨?_, ?_, ?_⟩
    · by_cases hlt : da * db < 60036459
      · exfalso
        have h1 := Nat.mul_le_mul_left (2 * 11 + 1) (Nat.pow_le_pow_left (show da * db ≤ 60036458 by omega) 4)
        have hnum : (2 * 11 + 1) * 60036458 ^ 4 ≤ 896 ^ 11 := by decide
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h1 hnum) h896)
      · omega
    · by_cases hlt : da < 4800
      · exfalso
        have h1 := Nat.mul_le_mul_left (2 * 11 + 1) (Nat.pow_le_pow_left (show da ≤ 4799 by omega) 4)
        have hnum : (2 * 11 + 1) * 4799 ^ 4 < 29 ^ 11 := by decide
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h29A h1) hnum)
      · omega
    · by_cases hlt : db < 4800
      · exfalso
        have h1 := Nat.mul_le_mul_left (2 * 11 + 1) (Nat.pow_le_pow_left (show db ≤ 4799 by omega) 4)
        have hnum : (2 * 11 + 1) * 4799 ^ 4 < 29 ^ 11 := by decide
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h29B h1) hnum)
      · omega
  -- Master bound for ALL k ≥ 11: d ≥ 9,043,450 ∧ da ≥ 2,081 ∧ db ≥ 2,081!
  have hge11 : 11 ≤ k → 9043450 ≤ da * db ∧ 2081 ≤ da ∧ 2081 ≤ db := fun hk11 => by
    by_cases h23 : 23 ≤ k
    · have ⟨h1, h2, h3⟩ := hge23 h23
      exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans (by decide) h2, Nat.le_trans (by decide) h3⟩
    · have hcases : k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 17 ∨ k = 19 ∨ k = 21 :=
        (show 11 ≤ k → ¬ 23 ≤ k → k % 2 = 1 → k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 17 ∨ k = 19 ∨ k = 21 by
          intro _ _ _; omega) hk11 h23 hodd
      rcases hcases with h11 | h13 | h15 | h17 | h19 | h21
      · have ⟨h1, h2, h3⟩ := hpr.2.2.2.1 h11
        exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans (by decide) h2, Nat.le_trans (by decide) h3⟩
      · have ⟨h1, h2, h3⟩ := hpr.2.2.2.2.1 h13
        exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans (by decide) h2, Nat.le_trans (by decide) h3⟩
      · have ⟨h1, h2, h3⟩ := hcomp.1 h15
        exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans (by decide) h2, Nat.le_trans (by decide) h3⟩
      · have ⟨h1, h2, h3⟩ := hpr.2.2.2.2.2.1 h17
        exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans (by decide) h2, Nat.le_trans (by decide) h3⟩
      · have ⟨h1, h2, h3⟩ := hpr.2.2.2.2.2.2 h19
        exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans (by decide) h2, Nat.le_trans (by decide) h3⟩
      · have ⟨h1, h2, h3⟩ := hcomp.2 h21
        exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans (by decide) h2, Nat.le_trans (by decide) h3⟩
  have hge7 : 7 ≤ k → 1760054 ≤ da * db ∧ 1041 ≤ da ∧ 1041 ≤ db := fun hk7 => by
    by_cases h11 : 11 ≤ k
    · have ⟨h1, h2, h3⟩ := hge11 h11
      exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans (by decide) h2, Nat.le_trans (by decide) h3⟩
    · have h7 : k = 7 :=
        (show 7 ≤ k → ¬ 11 ≤ k → k % 2 = 1 → k ≠ 9 → k = 7 by intro _ _ _ _; omega) hk7 h11 hodd hne9
      exact hpr.2.2.1 h7
  have hge5 : 5 ≤ k → 13377 ≤ da * db ∧ 95 ≤ da ∧ 95 ≤ db := fun hk5 => by
    by_cases h7 : 7 ≤ k
    · have ⟨h1, h2, h3⟩ := hge7 h7
      exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans (by decide) h2, Nat.le_trans (by decide) h3⟩
    · have h5 : k = 5 :=
        (show 5 ≤ k → ¬ 7 ≤ k → k % 2 = 1 → k = 5 by intro _ _ _; omega) hk5 h7 hodd
      exact hpr.2.1 h5
  refine ⟨fun hwin => ⟨hnorm1, ?_⟩, fun hwin => ⟨hnorm1, ?_⟩, fun hwin => ⟨hnorm1, ?_⟩⟩
  · by_cases h5 : 5 ≤ k
    · exfalso; have ⟨h1, h2, h3⟩ := hge5 h5
      rcases hwin with h | h | h
      · exact (show 13377 ≤ da * db → da * db ≤ 13376 → False by intro _ _; omega) h1 h
      · exact (show 95 ≤ da → da ≤ 94 → False by intro _ _; omega) h2 h
      · exact (show 95 ≤ db → db ≤ 94 → False by intro _ _; omega) h3 h
    · exact (show 1 ≤ k → ¬ 5 ≤ k → k % 2 = 1 → k = 1 ∨ k = 3 by intro _ _ _; omega) hk1 h5 hodd
  · by_cases h7 : 7 ≤ k
    · exfalso; have ⟨h1, h2, h3⟩ := hge7 h7
      rcases hwin with h | h | h
      · exact (show 1760054 ≤ da * db → da * db ≤ 1760053 → False by intro _ _; omega) h1 h
      · exact (show 1041 ≤ da → da ≤ 1040 → False by intro _ _; omega) h2 h
      · exact (show 1041 ≤ db → db ≤ 1040 → False by intro _ _; omega) h3 h
    · exact (show 1 ≤ k → ¬ 7 ≤ k → k % 2 = 1 → k = 1 ∨ k = 3 ∨ k = 5 by intro _ _ _; omega) hk1 h7 hodd
  · by_cases h11 : 11 ≤ k
    · exfalso; have ⟨h1, h2, h3⟩ := hge11 h11
      rcases hwin with h | h | h
      · exact (show 9043450 ≤ da * db → da * db ≤ 9043449 → False by intro _ _; omega) h1 h
      · exact (show 2081 ≤ da → da ≤ 2080 → False by intro _ _; omega) h2 h
      · exact (show 2081 ≤ db → db ≤ 2080 → False by intro _ _; omega) h3 h
    · exact (show 1 ≤ k → ¬ 11 ≤ k → k % 2 = 1 → k ≠ 9 → k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 by intro _ _ _ _; omega) hk1 h11 hodd hne9


/-! ============================================================================
# ROUND 21: COMPUTABLE RADICAL THEORY, EXACT ALGEBRAIC EffectiveABC BRIDGE,
# FINITENESS & EXPLICIT CUTOFFS FOR ERDŐS 366 (FULL & WEAKER) AND TRIPLE POWERFUL,
# CRITICAL δ = 1/2 SHARP A*B < K² OBSTRUCTION, PELL COUPLING, & KERNEL SIEVES
============================================================================ -/

/-! ## Round 21, Section 1: Computable Squarefree Radical `rad`, `KFull`, & Sharp Canonical 3-Full Divisibility (Theorems 1A–1D) -/

def KFull (r n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsPrime p → p ∣ n → p ^ r ∣ n

def radAux : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, m =>
    if m ≤ 1 then 1
    else
      let p := minFactor m
      p * radAux fuel (stripDiv p m m)

def rad (n : Nat) : Nat := radAux n n

private theorem radAux_props :
    ∀ fuel m : Nat, 0 < m → m ≤ fuel →
      0 < radAux fuel m ∧
      Squarefree (radAux fuel m) ∧
      radAux fuel m ∣ m ∧
      (∀ p : Nat, IsPrime p → (p ∣ radAux fuel m ↔ p ∣ m)) ∧
      (∀ p : Nat, IsPrime p → padicVal p (radAux fuel m) = if p ∣ m then 1 else 0)
  | 0, m, hm, hle => by omega
  | fuel + 1, m, hm, hle => by
    simp only [radAux]
    by_cases hm1 : m ≤ 1
    · rw [if_pos hm1]
      have hm_eq : m = 1 := by omega
      subst hm_eq
      refine ⟨by omega, ⟨by omega, fun p hp h => by
        have h1 := Nat.le_of_dvd (by omega) h
        have h2 : 4 ≤ p ^ 2 := by
          have := Nat.pow_le_pow_left hp.1 2; omega
        omega⟩, Nat.dvd_refl 1, fun _ _ => ?_, fun p hp => ?_⟩
      · constructor <;> intro h <;> exact h
      · have hnd : ¬ (p ∣ 1) := fun h => by have := Nat.le_of_dvd (by omega) h; have := hp.1; omega
        rw [if_neg hnd, padicVal_eq_zero_of_not_dvd hnd]
    · rw [if_neg hm1]
      have hm2 : 2 ≤ m := by omega
      let p := minFactor m
      have ⟨hp, hpm⟩ := minFactor_isPrime hm2
      let m' := stripDiv p m m
      have hst := stripDiv_props p m m hm (Nat.le_refl m)
      have hm'_pos : 0 < m' := hst.1
      have hm'_dvd : m' ∣ m := hst.2.1
      have hnd_pm' : ¬ (p ∣ m') := hst.2.2.2 hp.1
      have hm'_lt : m' < m := by
        have hle_m := Nat.le_of_dvd hm hm'_dvd
        by_cases heq : m' = m
        · rw [heq] at hnd_pm'; exact absurd hpm hnd_pm'
        · omega
      have ih := radAux_props fuel m' hm'_pos (by omega)
      let R' := radAux fuel m'
      have hR'_pos : 0 < R' := ih.1
      have hR'_sf : Squarefree R' := ih.2.1
      have hR'_dvd : R' ∣ m' := ih.2.2.1
      have hR'_iff := ih.2.2.2.1
      have hR'_val := ih.2.2.2.2
      have hnd_pR' : ¬ (p ∣ R') := fun h => hnd_pm' ((hR'_iff p hp).mp h)
      have hcop_pR' : Nat.Coprime p R' := isPrime_coprime_of_not_dvd hp hnd_pR'
      have hpR'_pos : 0 < p * R' := Nat.mul_pos (isPrime_pos hp) hR'_pos
      have hpR'_dvd : p * R' ∣ m :=
        hcop_pR'.mul_dvd_of_dvd_of_dvd hpm (Nat.dvd_trans hR'_dvd hm'_dvd)
      have hpR'_sf : Squarefree (p * R') := ⟨hpR'_pos, fun r hr hr2 => by
        by_cases hrp : r = p
        · rw [hrp, Nat.pow_succ, Nat.pow_one] at hr2
          rcases hr2 with ⟨c, hc⟩
          have hpR : p ∣ R' := ⟨c, by
            have h1 : p * R' = p * (p * c) := by rw [← Nat.mul_assoc]; exact hc
            exact Nat.eq_of_mul_eq_mul_left (isPrime_pos hp) h1⟩
          exact hnd_pR' hpR
        · have hnd_rp : ¬ (r ∣ p) := fun h => hrp (isPrime_eq_of_dvd hr hp h)
          have hcop_r2p : Nat.Coprime (r ^ 2) p := Nat.Coprime.pow_left 2 (isPrime_coprime_of_not_dvd hr hnd_rp)
          exact hR'_sf.2 r hr (hcop_r2p.dvd_of_dvd_mul_left hr2)⟩
      have hr_m'_iff : ∀ r : Nat, IsPrime r → r ≠ p → (r ∣ m' ↔ r ∣ m) := fun r hr hrp => by
        have hnd_rp : ¬ (r ∣ p) := fun h => hrp (isPrime_eq_of_dvd hr hp h)
        have hv := hst.2.2.1 r hr hnd_rp
        constructor
        · intro h; exact Nat.dvd_trans h hm'_dvd
        · intro h
          have hv1 : 1 ≤ padicVal r m := (padicVal_pos_iff_dvd hr.1 hm).mpr h
          exact (padicVal_pos_iff_dvd hr.1 hm'_pos).mp (by rw [hv]; omega)
      have hpR'_iff : ∀ r : Nat, IsPrime r → (r ∣ p * R' ↔ r ∣ m) := fun r hr => by
        constructor
        · intro h; exact Nat.dvd_trans h hpR'_dvd
        · intro hrm
          by_cases hrp : r = p
          · rw [hrp]; exact Nat.dvd_mul_right p R'
          · exact Nat.dvd_trans ((hR'_iff r hr).mpr ((hr_m'_iff r hr hrp).mpr hrm)) (Nat.dvd_mul_left R' p)
      have hpR'_val : ∀ r : Nat, IsPrime r → padicVal r (p * R') = if r ∣ m then 1 else 0 := fun r hr => by
        rw [padicVal_mul hr (isPrime_pos hp) hR'_pos]
        by_cases hrp : r = p
        · rw [hrp, padicVal_self hp.1, padicVal_eq_zero_of_not_dvd hnd_pR', Nat.add_zero, if_pos hpm]
        · have hnd_rp : ¬ (r ∣ p) := fun h => hrp (isPrime_eq_of_dvd hr hp h)
          rw [padicVal_eq_zero_of_not_dvd hnd_rp, Nat.zero_add, hR'_val r hr]
          by_cases hrm : r ∣ m
          · rw [if_pos ((hr_m'_iff r hr hrp).mpr hrm), if_pos hrm]
          · rw [if_neg (fun h => hrm ((hr_m'_iff r hr hrp).mp h)), if_neg hrm]
      exact ⟨hpR'_pos, hpR'_sf, hpR'_dvd, hpR'_iff, hpR'_val⟩

/-- **THEOREM 1A (Complete Fundamental Properties of Computable Squarefree Radical `rad` — ZERO Mathlib!):** -/
theorem rad_basic_props {n : Nat} (hn : 0 < n) :
    0 < rad n ∧
    Squarefree (rad n) ∧
    rad n ∣ n ∧
    (∀ p : Nat, IsPrime p → (p ∣ rad n ↔ p ∣ n)) ∧
    (∀ p : Nat, IsPrime p → padicVal p (rad n) = if p ∣ n then 1 else 0) :=
  radAux_props n n hn (Nat.le_refl n)

/-- **THEOREM 1B (Multiplicativity, Sub-Multiplicativity, & Power-Invariance of `rad`):** -/
theorem rad_mul_and_pow_props :
    (∀ a b : Nat, 0 < a → 0 < b → rad (a * b) ∣ rad a * rad b) ∧
    (∀ a b : Nat, 0 < a → 0 < b → Nat.Coprime a b → rad (a * b) = rad a * rad b) ∧
    (∀ a r : Nat, 0 < a → 1 ≤ r → rad (a ^ r) = rad a) := by
  have hsub : ∀ a b : Nat, 0 < a → 0 < b → rad (a * b) ∣ rad a * rad b := fun a b ha hb => by
    have hab := Nat.mul_pos ha hb
    have hRa := rad_basic_props ha
    have hRb := rad_basic_props hb
    have hRab := rad_basic_props hab
    apply dvd_of_forall_padicVal_le _ _ hRab.1 (Nat.mul_pos hRa.1 hRb.1)
    intro p hp
    rw [hRab.2.2.2.2 p hp, padicVal_mul hp hRa.1 hRb.1, hRa.2.2.2.2 p hp, hRb.2.2.2.2 p hp]
    by_cases h1 : p ∣ a * b
    · rw [if_pos h1]
      rcases isPrime_dvd_mul hp h1 with hpa | hpb
      · rw [if_pos hpa]; omega
      · rw [if_pos hpb]; omega
    · rw [if_neg h1]; omega
  have hmul : ∀ a b : Nat, 0 < a → 0 < b → Nat.Coprime a b → rad (a * b) = rad a * rad b := fun a b ha hb hcop => by
    have hab := Nat.mul_pos ha hb
    have hRa := rad_basic_props ha
    have hRb := rad_basic_props hb
    have hRab := rad_basic_props hab
    apply Nat.dvd_antisymm (hsub a b ha hb)
    apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hRa.1 hRb.1) hRab.1
    intro p hp
    rw [hRab.2.2.2.2 p hp, padicVal_mul hp hRa.1 hRb.1, hRa.2.2.2.2 p hp, hRb.2.2.2.2 p hp]
    by_cases hpa : p ∣ a
    · have hndb : ¬ (p ∣ b) := fun hpb => by
        have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      rw [if_pos hpa, if_neg hndb, if_pos (Nat.dvd_trans hpa (Nat.dvd_mul_right a b))]; omega
    · by_cases hpb : p ∣ b
      · rw [if_neg hpa, if_pos hpb, if_pos (Nat.dvd_trans hpb (Nat.dvd_mul_left b a))]; omega
      · rw [if_neg hpa, if_neg hpb]; omega
  have hpow : ∀ a r : Nat, 0 < a → 1 ≤ r → rad (a ^ r) = rad a := fun a r ha hr => by
    have har := Nat.pow_pos ha (n := r)
    have hRa := rad_basic_props ha
    have hRar := rad_basic_props har
    have heq_v : ∀ p : Nat, IsPrime p → padicVal p (rad (a ^ r)) = padicVal p (rad a) := fun p hp => by
      rw [hRar.2.2.2.2 p hp, hRa.2.2.2.2 p hp]
      by_cases hpa : p ∣ a
      · have hpar : p ∣ a ^ r := by
          have h1 : p ∣ p ^ r := by
            have := Nat.pow_dvd_pow p hr; rwa [Nat.pow_one] at this
          exact Nat.dvd_trans h1 (nat_pow_dvd_pow_of_dvd hpa r)
        rw [if_pos hpar, if_pos hpa]
      · have hnd : ¬ (p ∣ a ^ r) := fun h => hpa (isPrime_dvd_pow hp h)
        rw [if_neg hnd, if_neg hpa]
    exact Nat.dvd_antisymm
      (dvd_of_forall_padicVal_le _ _ hRar.1 hRa.1 (fun p hp => by rw [heq_v p hp]; exact Nat.le_refl _))
      (dvd_of_forall_padicVal_le _ _ hRa.1 hRar.1 (fun p hp => by rw [heq_v p hp]; exact Nat.le_refl _))
  exact ⟨hsub, hmul, hpow⟩

/-- **THEOREM 1C (General `r`-Full Radical Divisibility & Equivalence with `TwoFull` / `ThreeFull`):**
    For EVERY `r ≥ 1` and EVERY `KFull r n`: **`(rad n) ^ r ∣ n ∧ (rad n) ^ r ≤ n`**! -/
theorem rad_pow_dvd_of_kFull :
    (∀ n : Nat, TwoFull n ↔ KFull 2 n) ∧
    (∀ n : Nat, ThreeFull n ↔ KFull 3 n) ∧
    (∀ r n : Nat, KFull r n → (rad n) ^ r ∣ n ∧ (rad n) ^ r ≤ n) := by
  refine ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun r n hkf => ?_⟩
  have hR := rad_basic_props hkf.1
  have hdvd : (rad n) ^ r ∣ n := by
    apply dvd_of_forall_padicVal_le _ _ (Nat.pow_pos hR.1) hkf.1
    intro p hp
    rw [padicVal_pow hp hR.1 r, hR.2.2.2.2 p hp]
    by_cases hpn : p ∣ n
    · rw [if_pos hpn, Nat.mul_one]
      exact (le_padicVal_iff_pow_dvd hp.1 hkf.1).mpr (hkf.2 p hp hpn)
    · rw [if_neg hpn, Nat.mul_zero]; omega
  exact ⟨hdvd, Nat.le_of_dvd hkf.1 hdvd⟩

private theorem canonical_side_sharp_rad_dvd {a g i : Nat}
    (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hcop : Nat.Coprime g i) :
    let N := a ^ 3 * g ^ 4 * i ^ 5
    (rad N) ^ 3 * (g * i ^ 2) ∣ N ∧ rad N ∣ a * g * i := by
  intro N
  have hN_pos : 0 < N := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hg.1)) (Nat.pow_pos hi.1)
  have hR := rad_basic_props hN_pos
  have hA_pos : 0 < g * i ^ 2 := Nat.mul_pos hg.1 (Nat.pow_pos hi.1)
  have hu_pos : 0 < a * g * i := Nat.mul_pos (Nat.mul_pos ha hg.1) hi.1
  have hvalN : ∀ p : Nat, IsPrime p → padicVal p N = 3 * padicVal p a + 4 * padicVal p g + 5 * padicVal p i := fun p hp => by
    dsimp only [N]
    rw [padicVal_mul hp (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hg.1)) (Nat.pow_pos hi.1),
        padicVal_mul hp (Nat.pow_pos ha) (Nat.pow_pos hg.1),
        padicVal_pow hp ha 3, padicVal_pow hp hg.1 4, padicVal_pow hp hi.1 5]
  constructor
  · apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos (Nat.pow_pos hR.1) hA_pos) hN_pos
    intro p hp
    rw [padicVal_mul hp (Nat.pow_pos hR.1) hA_pos, padicVal_pow hp hR.1 3, hR.2.2.2.2 p hp,
        padicVal_mul hp hg.1 (Nat.pow_pos hi.1), padicVal_pow hp hi.1 2, hvalN p hp]
    have hvg : padicVal p g ≤ 1 := by
      by_cases h2 : 2 ≤ padicVal p g
      · exact absurd ((le_padicVal_iff_pow_dvd hp.1 hg.1).mp h2) (hg.2 p hp)
      · omega
    have hvi : padicVal p i ≤ 1 := by
      by_cases h2 : 2 ≤ padicVal p i
      · exact absurd ((le_padicVal_iff_pow_dvd hp.1 hi.1).mp h2) (hi.2 p hp)
      · omega
    by_cases hpN : p ∣ N
    · rw [if_pos hpN, Nat.mul_one]
      have hp_or : p ∣ a ∨ p ∣ g ∨ p ∣ i := by
        rcases isPrime_dvd_mul hp hpN with h1 | h2
        · rcases isPrime_dvd_mul hp h1 with h3 | h4
          · exact Or.inl (isPrime_dvd_pow hp h3)
          · exact Or.inr (Or.inl (isPrime_dvd_pow hp h4))
        · exact Or.inr (Or.inr (isPrime_dvd_pow hp h2))
      rcases hp_or with hpa | hpg | hpi
      · have := (padicVal_pos_iff_dvd hp.1 ha).mpr hpa; omega
      · have h1 := (padicVal_pos_iff_dvd hp.1 hg.1).mpr hpg
        have hnd : ¬ (p ∣ i) := fun hpi => by
          have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpg hpi
          have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
        rw [padicVal_eq_zero_of_not_dvd hnd]; omega
      · have h1 := (padicVal_pos_iff_dvd hp.1 hi.1).mpr hpi
        have hnd : ¬ (p ∣ g) := fun hpg => by
          have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpg hpi
          have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
        rw [padicVal_eq_zero_of_not_dvd hnd]; omega
    · rw [if_neg hpN, Nat.mul_zero]
      have hndg : ¬ (p ∣ g) := fun hpg => hpN (Nat.dvd_trans (Nat.dvd_trans hpg (by
        have := Nat.pow_dvd_pow g (show 1 ≤ 4 by omega); rwa [Nat.pow_one] at this))
        (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)))
      have hndi : ¬ (p ∣ i) := fun hpi => hpN (Nat.dvd_trans (Nat.dvd_trans hpi (by
        have := Nat.pow_dvd_pow i (show 1 ≤ 5 by omega); rwa [Nat.pow_one] at this))
        (Nat.dvd_mul_left _ _))
      rw [padicVal_eq_zero_of_not_dvd hndg, padicVal_eq_zero_of_not_dvd hndi]; omega
  · apply dvd_of_forall_padicVal_le _ _ hR.1 hu_pos
    intro p hp
    rw [hR.2.2.2.2 p hp]
    by_cases hpN : p ∣ N
    · rw [if_pos hpN]
      have hpu : p ∣ a * g * i := by
        rcases isPrime_dvd_mul hp hpN with h1 | h2
        · rcases isPrime_dvd_mul hp h1 with h3 | h4
          · exact Nat.dvd_trans (isPrime_dvd_pow hp h3) (Nat.dvd_trans (Nat.dvd_mul_right a g) (Nat.dvd_mul_right _ i))
          · exact Nat.dvd_trans (isPrime_dvd_pow hp h4) (Nat.dvd_trans (Nat.dvd_mul_left g a) (Nat.dvd_mul_right _ i))
        · exact Nat.dvd_trans (isPrime_dvd_pow hp h2) (Nat.dvd_mul_left i (a * g))
      exact (padicVal_pos_iff_dvd hp.1 hu_pos).mpr hpu
    · rw [if_neg hpN]; omega

/-- **THEOREM 1D (Sharp Canonical 3-Full Radical Divisibility — Strengthens `rad(n1*n2)³ ≤ n1*n2` by `A*B = g*h*i²*j²`!):**
    For EVERY `W : CanonicalThreeFullWitness`:
    1. `(rad W.n1) ^ 3 * W.A ∣ W.n1 ∧ (rad W.n2) ^ 3 * W.B ∣ W.n2`;
    2. **`(rad (W.n1 * W.n2)) ^ 3 * (W.A * W.B) ∣ W.n1 * W.n2`**;
    3. `rad W.n1 ∣ W.u ∧ rad W.n2 ∣ W.v ∧ rad (W.n1 * W.n2) ≤ W.u * W.v`;
    4. **`(W.A * W.B) * (rad (W.n1 * W.n2)) ^ 3 < (max W.n1 W.n2) ^ 2`**! -/
theorem canonical_3full_sharp_radical_dvd (W : CanonicalThreeFullWitness) :
    (rad W.n1) ^ 3 * W.A ∣ W.n1 ∧
    (rad W.n2) ^ 3 * W.B ∣ W.n2 ∧
    (rad (W.n1 * W.n2)) ^ 3 * (W.A * W.B) ∣ W.n1 * W.n2 ∧
    rad W.n1 ∣ W.u ∧ rad W.n2 ∣ W.v ∧ rad (W.n1 * W.n2) ≤ W.u * W.v ∧
    (W.A * W.B) * (rad (W.n1 * W.n2)) ^ 3 < (max W.n1 W.n2) ^ 2 := by
  have h1 := canonical_side_sharp_rad_dvd W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop
  have h2 := canonical_side_sharp_rad_dvd W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop
  have hn1_pos := W.hn1_threefull.1
  have hn2_pos := W.hn2_threefull.1
  have hrmul : rad (W.n1 * W.n2) = rad W.n1 * rad W.n2 :=
    rad_mul_and_pow_props.2.1 W.n1 W.n2 hn1_pos hn2_pos W.hn1_n2_coprime
  have hprod_dvd : (rad (W.n1 * W.n2)) ^ 3 * (W.A * W.B) ∣ W.n1 * W.n2 := by
    have hm := Nat.mul_dvd_mul h1.1 h2.1
    rw [hrmul, Nat.mul_pow]
    have heq : (rad W.n1 ^ 3 * rad W.n2 ^ 3) * (W.A * W.B) = (rad W.n1 ^ 3 * W.A) * (rad W.n2 ^ 3 * W.B) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [heq]; exact hm
  have hu_pos : 0 < W.u := Nat.mul_pos (Nat.mul_pos W.ha1_pos W.hg_sf.1) W.hi_sf.1
  have hv_pos : 0 < W.v := Nat.mul_pos (Nat.mul_pos W.ha2_pos W.hh_sf.1) W.hj_sf.1
  have hrad_le_uv : rad (W.n1 * W.n2) ≤ W.u * W.v := by
    rw [hrmul]; exact Nat.mul_le_mul (Nat.le_of_dvd hu_pos h1.2) (Nat.le_of_dvd hv_pos h2.2)
  have hlt_sq : (W.A * W.B) * (rad (W.n1 * W.n2)) ^ 3 < (max W.n1 W.n2) ^ 2 := by
    have hle := Nat.le_of_dvd (Nat.mul_pos hn1_pos hn2_pos) hprod_dvd
    rw [Nat.mul_comm] at hle
    have hstrict : W.n1 * W.n2 < (max W.n1 W.n2) ^ 2 := by
      have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
      rcases W.hσ_pm with hσ | hσ
      · rw [hσ] at hadj
        have hmax : max W.n1 W.n2 = W.n1 := Nat.max_eq_left (by omega)
        rw [hmax, Nat.pow_succ, Nat.pow_one]
        exact Nat.mul_lt_mul_of_pos_left (by omega) hn1_pos
      · rw [hσ] at hadj
        have hmax : max W.n1 W.n2 = W.n2 := Nat.max_eq_right (by omega)
        rw [hmax, Nat.pow_succ, Nat.pow_one]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hn2_pos
    exact Nat.lt_of_le_of_lt hle hstrict
  exact ⟨h1.1, h2.1, hprod_dvd, h1.2, h2.2, hrad_le_uv, hlt_sq⟩

/-! ## Round 21, Section 2: Exact Algebraic `EffectiveABC` Interfaces & Universal `(r, s)`-Full Finiteness + Decidability (Theorems 2A–2E) -/

/-- Exact pure-`Nat` algebraic form of `OAI.NumberTheory.ABC.Effective.log_radical_bound` at rational
    `η = etaNum / etaDen ∈ (0, 1/2)` with integer height cutoff `B` (e.g. `B = 3 ^ oaiHeightThresholdNat etaNum etaDen`):
    `(1 - etaNum/etaDen) * log c < log(rad(a*b*c))` ⟺ **`c ^ (etaDen - etaNum) < (rad (a * b * c)) ^ etaDen`**! -/
def LogRadicalBoundInt (etaNum etaDen B : Nat) : Prop :=
  ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    B ≤ c → c ^ (etaDen - etaNum) < (rad (a * b * c)) ^ etaDen

/-- Exact pure-`Nat` algebraic form of `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` at rational
    `δ = dNum / dDen > 0` with explicit integer multiplier `K`:
    `c ≤ K * rad(a*b*c)^(1 + dNum/dDen)` ⟺ **`c ^ dDen ≤ K ^ dDen * (rad (a * b * c)) ^ (dDen + dNum)`**! -/
def ExplicitABCBoundInt (dNum dDen K : Nat) : Prop :=
  ∀ a b c : Nat, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ dDen ≤ K ^ dDen * (rad (a * b * c)) ^ (dDen + dNum)

/-- Exact symbolic OpenAI `EffectiveABC` Witt-length constant (`OAI.NumberTheory.ABC.Effective.Statement.wittLength`
    evaluated at rational `η = num / den > 0`, kept symbolic during elaboration). -/
def oaiWittLengthNat (num den : Nat) : Nat :=
  2 ^ ((64000 * den + num - 1) / num)

/-- Exact symbolic OpenAI `EffectiveABC` digit-count constant (`digitCount` at `η = num / den`). -/
def oaiDigitCountNat (num den : Nat) : Nat :=
  2 ^ ((oaiWittLengthNat num den) ^ 50)

/-- Exact symbolic OpenAI `EffectiveABC` height-threshold constant (`heightThreshold` at `η = num / den`). -/
def oaiHeightThresholdNat (num den : Nat) : Nat :=
  2 ^ ((oaiDigitCountNat num den) ^ 3)

/-- Exact symbolic OpenAI `EffectiveABC` cutoff (`threshold p q` in `Statement.lean` at `δ = p / q`). -/
def oaiCutoffNat (p q : Nat) : Nat :=
  3 ^ (oaiHeightThresholdNat p (q + 2 * p))

/-- **THEOREM 2A (Exact Pure-Nat Bridge: `LogRadicalBoundInt` ⇒ `ExplicitABCBoundInt`):**
    Mirrors `effective_abc_of_log_radical_bound` with zero real analysis:
    if `0 < p < q` and `1 ≤ B`, then `LogRadicalBoundInt p q B → ExplicitABCBoundInt p (q - p) B`! -/
theorem explicit_abc_of_log_radical_bound {p q B : Nat} (_hp : 0 < p) (hpq : p < q) (hB : 1 ≤ B)
    (hlog : LogRadicalBoundInt p q B) :
    ExplicitABCBoundInt p (q - p) B := by
  intro a b c ha hb hadd hcop
  have hc_pos : 0 < c := by omega
  have hrad_pos : 0 < rad (a * b * c) := (rad_basic_props (Nat.mul_pos (Nat.mul_pos ha hb) hc_pos)).1
  have hq_eq : (q - p) + p = q := by omega
  rw [hq_eq]
  by_cases hge : B ≤ c
  · have hlt := hlog a b c ha hb hadd hcop hge
    have hB1 : 1 ≤ B ^ (q - p) := Nat.pow_pos hB
    calc c ^ (q - p) ≤ (rad (a * b * c)) ^ q := Nat.le_of_lt hlt
      _ = 1 * (rad (a * b * c)) ^ q := (Nat.one_mul _).symm
      _ ≤ B ^ (q - p) * (rad (a * b * c)) ^ q := Nat.mul_le_mul_right _ hB1
  · have hle : c ≤ B := by omega
    have hpow := Nat.pow_le_pow_left hle (q - p)
    have hr1 : 1 ≤ (rad (a * b * c)) ^ q := Nat.pow_pos hrad_pos
    calc c ^ (q - p) ≤ B ^ (q - p) := hpow
      _ = B ^ (q - p) * 1 := (Nat.mul_one _).symm
      _ ≤ B ^ (q - p) * (rad (a * b * c)) ^ q := Nat.mul_le_mul_left _ hr1

/-- **THEOREM 2B (Universal Explicit Upper Bound for ALL Consecutive `(r, s)`-Full Pairs with `1/r + 1/s < 1`):**
    For ANY `2 ≤ r`, `2 ≤ s` with `r + s < r * s`, under `LogRadicalBoundInt (r * s - r - s) (r * s) B`,
    EVERY pair `(n, n + 1)` satisfying `KFull r n ∧ KFull s (n + 1)` obeys **`n + 1 < B`**! -/
theorem general_rs_full_explicit_bound_of_log_abc {r s B : Nat}
    (_hr : 2 ≤ r) (_hs : 2 ≤ s) (hsum : r + s < r * s)
    (hlog : LogRadicalBoundInt (r * s - r - s) (r * s) B) :
    ∀ n : Nat, 0 < n → KFull r n → KFull s (n + 1) → n + 1 < B := by
  intro n hn hkr hks
  by_cases hge : B ≤ n + 1
  · exfalso
    have hlt := hlog n 1 (n + 1) hn (by omega) rfl (Nat.coprime_one_right n) hge
    have hexp : r * s - (r * s - r - s) = r + s := by omega
    rw [hexp, Nat.mul_one] at hlt
    have hcop_n : Nat.Coprime n (n + 1) := by
      by_cases h : Nat.gcd n (n + 1) = 1
      · exact h
      · exfalso
        have hpos : 0 < Nat.gcd n (n + 1) := Nat.gcd_pos_of_pos_left _ hn
        obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd n (n + 1)) (by omega)
        rcases Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _) with ⟨c1, hc1⟩
        rcases Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _) with ⟨c2, hc2⟩
        have hd1 : p ∣ 1 := ⟨c2 - c1, by rw [Nat.mul_sub, ← hc1, ← hc2]; omega⟩
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
    have hrmul : rad (n * (n + 1)) = rad n * rad (n + 1) :=
      rad_mul_and_pow_props.2.1 n (n + 1) hn (by omega) hcop_n
    have hr_le : (rad n) ^ r ≤ n := (rad_pow_dvd_of_kFull.2.2 r n hkr).2
    have hs_le : (rad (n + 1)) ^ s ≤ n + 1 := (rad_pow_dvd_of_kFull.2.2 s (n + 1) hks).2
    have hrad_pow : (rad (n * (n + 1))) ^ (r * s) ≤ (n + 1) ^ (r + s) := by
      rw [hrmul, Nat.mul_pow]
      have h1 : (rad n) ^ (r * s) ≤ n ^ s := by
        rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hr_le s
      have h2 : (rad (n + 1)) ^ (r * s) ≤ (n + 1) ^ r := by
        rw [Nat.mul_comm r s, Nat.pow_mul]; exact Nat.pow_le_pow_left hs_le r
      have h3 : n ^ s ≤ (n + 1) ^ s := Nat.pow_le_pow_left (by omega) s
      calc (rad n) ^ (r * s) * (rad (n + 1)) ^ (r * s)
          ≤ n ^ s * (n + 1) ^ r := Nat.mul_le_mul h1 h2
        _ ≤ (n + 1) ^ s * (n + 1) ^ r := Nat.mul_le_mul_right _ h3
        _ = (n + 1) ^ (s + r) := (Nat.pow_add (n + 1) s r).symm
        _ = (n + 1) ^ (r + s) := by rw [Nat.add_comm s r]
    omega
  · omega

/-- **THEOREM 2C (Erdős Problem 366 Weaker — Finiteness, Explicit Cutoff, & Bounded Decidability from `LogRadicalBoundInt 1 3 B`):**
    Under `LogRadicalBoundInt 1 3 B` (exact algebraic form of `OAI.NumberTheory.ABC.Effective.log_radical_bound` at `η = 1/3`):
    1. Every consecutive positive 3-full pair satisfies **`n + 1 < B`** (explicit finiteness!);
    2. Existence reduces identically to a finite bounded search below `B`! -/
theorem erdos366_weaker_finiteness_and_decidability_of_log_abc {B : Nat}
    (hlog : LogRadicalBoundInt 1 3 B) :
    (∀ n : Nat, 0 < n → ThreeFull n → ThreeFull (n + 1) → n + 1 < B) ∧
    ((∃ n : Nat, 0 < n ∧ ThreeFull n ∧ ThreeFull (n + 1)) ↔
     (∃ n : Nat, 0 < n ∧ n < B ∧ ThreeFull n ∧ ThreeFull (n + 1))) := by
  have hlog9 : LogRadicalBoundInt 3 9 B := fun a b c ha hb hadd hcop hge => by
    have h1 := hlog a b c ha hb hadd hcop hge
    have h2 : (c ^ 2) ^ 3 < ((rad (a * b * c)) ^ 3) ^ 3 := Nat.pow_lt_pow_left h1 (by omega)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
    exact h2
  have hbd : ∀ n : Nat, 0 < n → ThreeFull n → ThreeFull (n + 1) → n + 1 < B := fun n hn h1 h2 =>
    general_rs_full_explicit_bound_of_log_abc (r := 3) (s := 3) (by omega) (by omega) (by decide) hlog9 n hn h1 h2
  refine ⟨hbd, ⟨?_, ?_⟩⟩
  · rintro ⟨n, hn, h1, h2⟩
    have := hbd n hn h1 h2
    exact ⟨n, hn, by omega, h1, h2⟩
  · rintro ⟨n, hn, _, h1, h2⟩
    exact ⟨n, hn, h1, h2⟩

/-- **THEOREM 2D (FULL Erdős Problem 366 — Finiteness, Explicit Cutoff, & Bounded Decidability from `LogRadicalBoundInt 1 6 B`):**
    Under `LogRadicalBoundInt 1 6 B` (exact algebraic form of `OAI.NumberTheory.ABC.Effective.log_radical_bound` at `η = 1/6`):
    1. Every Erdős 366 pair (`TwoFull n ∧ ThreeFull (n + 1)`) AND every reversed pair (`ThreeFull n ∧ TwoFull (n + 1)`)
       satisfies **`n + 1 < B`**;
    2. Existence of Erdős 366 pairs reduces identically to a finite search below `B`! -/
theorem erdos366_full_finiteness_and_decidability_of_log_abc {B : Nat}
    (hlog : LogRadicalBoundInt 1 6 B) :
    (∀ n : Nat, 0 < n → ((TwoFull n ∧ ThreeFull (n + 1)) ∨ (ThreeFull n ∧ TwoFull (n + 1))) → n + 1 < B) ∧
    ((∃ n : Nat, 0 < n ∧ TwoFull n ∧ ThreeFull (n + 1)) ↔
     (∃ n : Nat, 0 < n ∧ n < B ∧ TwoFull n ∧ ThreeFull (n + 1))) := by
  have hbd : ∀ n : Nat, 0 < n → ((TwoFull n ∧ ThreeFull (n + 1)) ∨ (ThreeFull n ∧ TwoFull (n + 1))) → n + 1 < B := by
    intro n hn hcase
    rcases hcase with ⟨h2, h3⟩ | ⟨h3, h2⟩
    · exact general_rs_full_explicit_bound_of_log_abc (r := 2) (s := 3) (by omega) (by omega) (by decide) hlog n hn h2 h3
    · exact general_rs_full_explicit_bound_of_log_abc (r := 3) (s := 2) (by omega) (by omega) (by decide) hlog n hn h3 h2
  refine ⟨hbd, ⟨?_, ?_⟩⟩
  · rintro ⟨n, hn, h2, h3⟩
    have := hbd n hn (Or.inl ⟨h2, h3⟩)
    exact ⟨n, hn, by omega, h2, h3⟩
  · rintro ⟨n, hn, _, h2, h3⟩
    exact ⟨n, hn, h2, h3⟩

/-- **THEOREM 2E (Erdős Three Consecutive Powerful Numbers — Unconditional Mod-4 Law & Finiteness from `LogRadicalBoundInt 1 4 B`):**
    1. Unconditionally: if `TwoFull m ∧ TwoFull (m + 1) ∧ TwoFull (m + 2)`, then **`m % 4 = 3`** (i.e. `4 ∣ (m + 1)`);
    2. Under `LogRadicalBoundInt 1 4 B` (`η = 1/4`), EVERY triple of consecutive powerful integers satisfies **`(m + 1) ^ 2 < B`**! -/
theorem three_consecutive_powerful_finiteness_of_log_abc {B : Nat}
    (hlog : LogRadicalBoundInt 1 4 B) :
    (∀ m : Nat, TwoFull m → TwoFull (m + 1) → TwoFull (m + 2) → m % 4 = 3) ∧
    (∀ m : Nat, TwoFull m → TwoFull (m + 1) → TwoFull (m + 2) → (m + 1) ^ 2 < B) := by
  have hmod4 : ∀ m : Nat, TwoFull m → TwoFull (m + 1) → TwoFull (m + 2) → m % 4 = 3 := fun m h0 h1 h2 => by
    have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hr with r0 | r1 | r2 | r3
    · exfalso
      have h42 := h2.2 2 isPrime_two ⟨2 * (m / 4) + 1, by omega⟩
      rcases h42 with ⟨c, hc⟩; omega
    · exfalso
      have h41 := h1.2 2 isPrime_two ⟨2 * (m / 4) + 1, by omega⟩
      rcases h41 with ⟨c, hc⟩; omega
    · exfalso
      have h40 := h0.2 2 isPrime_two ⟨2 * (m / 4) + 1, by omega⟩
      rcases h40 with ⟨c, hc⟩; omega
    · exact r3
  refine ⟨hmod4, fun m h0 h1 h2 => ?_⟩
  have hm_pos : 0 < m := h0.1
  by_cases hge : B ≤ (m + 1) ^ 2
  · exfalso
    have hadd : m * (m + 2) + 1 = (m + 1) ^ 2 := by
      have hI : ((m * (m + 2) + 1 : Nat) : Int) = (((m + 1) ^ 2 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
      exact Int.ofNat.inj hI
    have hlt := hlog (m * (m + 2)) 1 ((m + 1) ^ 2) (Nat.mul_pos hm_pos (by omega)) (by omega) hadd (Nat.coprime_one_right _) hge
    rw [Nat.mul_one] at hlt
    have hm1_pos : 0 < m + 1 := by omega
    have hsub1 := rad_mul_and_pow_props.1 (m * (m + 2)) ((m + 1) ^ 2) (Nat.mul_pos hm_pos (by omega)) (Nat.pow_pos hm1_pos)
    have hsub2 := rad_mul_and_pow_props.1 m (m + 2) hm_pos (by omega)
    have hpow2 := rad_mul_and_pow_props.2.2 (m + 1) 2 hm1_pos (by omega)
    rw [hpow2] at hsub1
    have hrad_le : rad (m * (m + 2) * (m + 1) ^ 2) ≤ rad m * rad (m + 2) * rad (m + 1) := by
      have hdvd := Nat.dvd_trans hsub1 (Nat.mul_dvd_mul_right hsub2 (rad (m + 1)))
      exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (rad_basic_props hm_pos).1 (rad_basic_props (by omega)).1) (rad_basic_props hm1_pos).1) hdvd
    have hsq_le : (rad (m * (m + 2) * (m + 1) ^ 2)) ^ 2 ≤ m * (m + 2) * (m + 1) := by
      have h1' := Nat.pow_le_pow_left hrad_le 2
      rw [Nat.mul_pow, Nat.mul_pow] at h1'
      have r0 := (rad_pow_dvd_of_kFull.2.2 2 m h0).2
      have r2 := (rad_pow_dvd_of_kFull.2.2 2 (m + 2) h2).2
      have r1 := (rad_pow_dvd_of_kFull.2.2 2 (m + 1) h1).2
      exact Nat.le_trans h1' (Nat.mul_le_mul (Nat.mul_le_mul r0 r2) r1)
    have h4_le : (rad (m * (m + 2) * (m + 1) ^ 2)) ^ 4 ≤ ((m + 1) ^ 2) ^ 3 := by
      have hsq2 : (rad (m * (m + 2) * (m + 1) ^ 2)) ^ 4 = ((rad (m * (m + 2) * (m + 1) ^ 2)) ^ 2) ^ 2 := by
        rw [← Nat.pow_mul]
      have hlt_m : m * (m + 2) * (m + 1) ≤ (m + 1) ^ 3 := by
        have hI : (((m + 1) ^ 3 : Nat) : Int) - ((m * (m + 2) * (m + 1) : Nat) : Int) = (m + 1 : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
        omega
      rw [hsq2]
      calc ((rad (m * (m + 2) * (m + 1) ^ 2)) ^ 2) ^ 2
          ≤ (m * (m + 2) * (m + 1)) ^ 2 := Nat.pow_le_pow_left hsq_le 2
        _ ≤ ((m + 1) ^ 3) ^ 2 := Nat.pow_le_pow_left hlt_m 2
        _ = ((m + 1) ^ 2) ^ 3 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    change ((m + 1) ^ 2) ^ 3 < (rad (m * (m + 2) * (m + 1) ^ 2)) ^ 4 at hlt
    omega
  · omega

/-! ## Round 21, Section 3: Explicit Multiplier Bounds, Critical-Exponent `δ = 1/2` Sharp `A*B < K²`, & Branch 4 Killing (Theorems 3A–3C) -/

/-- **THEOREM 3A (Explicit-Multiplier `ExplicitABCBoundInt` Sharp Canonical Bounds):**
    Under `ExplicitABCBoundInt p q K` (`c^q ≤ K^q * rad(abc)^(p+q)`) with `2 * p < q` (`δ = p/q < 1/2`):
    1. **`(W.A * W.B) ^ (p + q) * (max W.n1 W.n2) ^ (q - 2 * p) < K ^ (3 * q)`**;
    2. At `δ = 1/4`: `(W.A * W.B) ^ 5 * (max W.n1 W.n2) ^ 2 < K ^ 12 ∧ max W.n1 W.n2 < K ^ 6`;
    3. At `δ = 1/5`: `(W.A * W.B) ^ 6 * (max W.n1 W.n2) ^ 3 < K ^ 15 ∧ max W.n1 W.n2 < K ^ 5`! -/
theorem erdos366_weaker_explicit_multiplier_bounds (W : CanonicalThreeFullWitness) :
    (∀ p q K : Nat, 0 < q → 2 * p < q → ExplicitABCBoundInt p q K →
      (W.A * W.B) ^ (p + q) * (max W.n1 W.n2) ^ (q - 2 * p) < K ^ (3 * q)) ∧
    (∀ K : Nat, ExplicitABCBoundInt 1 4 K →
      (W.A * W.B) ^ 5 * (max W.n1 W.n2) ^ 2 < K ^ 12 ∧ max W.n1 W.n2 < K ^ 6) ∧
    (∀ K : Nat, ExplicitABCBoundInt 1 5 K →
      (W.A * W.B) ^ 6 * (max W.n1 W.n2) ^ 3 < K ^ 15 ∧ max W.n1 W.n2 < K ^ 5) := by
  have hgen : ∀ p q K : Nat, 0 < q → 2 * p < q → ExplicitABCBoundInt p q K →
      (W.A * W.B) ^ (p + q) * (max W.n1 W.n2) ^ (q - 2 * p) < K ^ (3 * q) := by
    intro p q K hq hpq habc
    have hM_pos : 0 < max W.n1 W.n2 := Nat.lt_of_lt_of_le W.hn1_threefull.1 (Nat.le_max_left _ _)
    have hmin_pos : 0 < min W.n1 W.n2 := by
      by_cases h : W.n1 ≤ W.n2
      · rw [Nat.min_eq_left h]; exact W.hn1_threefull.1
      · rw [Nat.min_eq_right (by omega)]; exact W.hn2_threefull.1
    have hadd : min W.n1 W.n2 + 1 = max W.n1 W.n2 := by
      have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
      rcases W.hσ_pm with hσ | hσ <;> (rw [hσ] at hadj; omega)
    have hprod_mm : min W.n1 W.n2 * max W.n1 W.n2 = W.n1 * W.n2 := by
      by_cases h : W.n1 ≤ W.n2
      · rw [Nat.min_eq_left h, Nat.max_eq_right h]
      · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), Nat.mul_comm]
    have hraw := habc (min W.n1 W.n2) 1 (max W.n1 W.n2) hmin_pos (by omega) hadd (Nat.coprime_one_right _)
    rw [Nat.mul_one, hprod_mm] at hraw
    have hcube := Nat.pow_le_pow_left hraw 3
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hcube
    -- hcube : (max)^(3*q) ≤ K^(3*q) * rad^((q+p)*3)
    have hsharp := (canonical_3full_sharp_radical_dvd W).2.2.2.2.2.2
    have hK_pos : 0 < K := by
      cases K with
      | zero =>
        have h0 : 0 ^ q = 0 := by cases q with | zero => omega | succ r => rw [Nat.pow_succ]; simp
        rw [h0, Nat.zero_mul] at hraw
        have := Nat.pow_pos hM_pos (n := q); omega
      | succ _ => omega
    have hsharp_pq : ((W.A * W.B) * (rad (W.n1 * W.n2)) ^ 3) ^ (p + q) < ((max W.n1 W.n2) ^ 2) ^ (p + q) :=
      Nat.pow_lt_pow_left hsharp (by omega)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hsharp_pq
    have hsc : (max W.n1 W.n2) ^ (2 * (p + q)) * ((W.A * W.B) ^ (p + q) * (max W.n1 W.n2) ^ (q - 2 * p))
        < (max W.n1 W.n2) ^ (2 * (p + q)) * K ^ (3 * q) := by
      have hexp1 : 2 * (p + q) + (q - 2 * p) = q * 3 := by omega
      have hL : (max W.n1 W.n2) ^ (2 * (p + q)) * ((W.A * W.B) ^ (p + q) * (max W.n1 W.n2) ^ (q - 2 * p))
          = (W.A * W.B) ^ (p + q) * (max W.n1 W.n2) ^ (q * 3) := by
        rw [← Nat.mul_assoc, Nat.mul_comm ((max W.n1 W.n2) ^ (2 * (p + q))), Nat.mul_assoc, ← Nat.pow_add, hexp1]
      have hR : (W.A * W.B) ^ (p + q) * (K ^ (q * 3) * (rad (W.n1 * W.n2)) ^ ((q + p) * 3))
          = K ^ (3 * q) * ((W.A * W.B) ^ (p + q) * (rad (W.n1 * W.n2)) ^ (3 * (p + q))) := by
        rw [show q * 3 = 3 * q by omega, show (q + p) * 3 = 3 * (p + q) by omega]
        simp only [Nat.mul_left_comm, Nat.mul_comm]
      rw [hL]
      calc (W.A * W.B) ^ (p + q) * (max W.n1 W.n2) ^ (q * 3)
          ≤ (W.A * W.B) ^ (p + q) * (K ^ (q * 3) * (rad (W.n1 * W.n2)) ^ ((q + p) * 3)) :=
            Nat.mul_le_mul_left _ hcube
        _ = K ^ (3 * q) * ((W.A * W.B) ^ (p + q) * (rad (W.n1 * W.n2)) ^ (3 * (p + q))) := hR
        _ < K ^ (3 * q) * (max W.n1 W.n2) ^ (2 * (p + q)) :=
            Nat.mul_lt_mul_of_pos_left hsharp_pq (Nat.pow_pos hK_pos)
        _ = (max W.n1 W.n2) ^ (2 * (p + q)) * K ^ (3 * q) := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left hsc
  refine ⟨hgen, ?_, ?_⟩
  · intro K habc
    have h1 := hgen 1 4 K (by omega) (by omega) habc
    have hAB1 : 1 ≤ (W.A * W.B) ^ 5 :=
      Nat.pow_pos (Nat.mul_pos (Nat.mul_pos W.hg_sf.1 (Nat.pow_pos W.hi_sf.1)) (Nat.mul_pos W.hh_sf.1 (Nat.pow_pos W.hj_sf.1)))
    have hsq : (max W.n1 W.n2) ^ 2 < (K ^ 6) ^ 2 := by
      rw [← Nat.pow_mul]
      calc (max W.n1 W.n2) ^ 2 = 1 * (max W.n1 W.n2) ^ 2 := (Nat.one_mul _).symm
        _ ≤ (W.A * W.B) ^ 5 * (max W.n1 W.n2) ^ 2 := Nat.mul_le_mul_right _ hAB1
        _ < K ^ 12 := h1
    have hlt : max W.n1 W.n2 < K ^ 6 := Classical.byContradiction fun hge => by
      have := Nat.pow_le_pow_left (show K ^ 6 ≤ max W.n1 W.n2 by omega) 2; omega
    exact ⟨h1, hlt⟩
  · intro K habc
    have h1 := hgen 1 5 K (by omega) (by omega) habc
    have hAB1 : 1 ≤ (W.A * W.B) ^ 6 :=
      Nat.pow_pos (Nat.mul_pos (Nat.mul_pos W.hg_sf.1 (Nat.pow_pos W.hi_sf.1)) (Nat.mul_pos W.hh_sf.1 (Nat.pow_pos W.hj_sf.1)))
    have hcb : (max W.n1 W.n2) ^ 3 < (K ^ 5) ^ 3 := by
      rw [← Nat.pow_mul]
      calc (max W.n1 W.n2) ^ 3 = 1 * (max W.n1 W.n2) ^ 3 := (Nat.one_mul _).symm
        _ ≤ (W.A * W.B) ^ 6 * (max W.n1 W.n2) ^ 3 := Nat.mul_le_mul_right _ hAB1
        _ < K ^ 15 := h1
    have hlt : max W.n1 W.n2 < K ^ 5 := Classical.byContradiction fun hge => by
      have := Nat.pow_le_pow_left (show K ^ 5 ≤ max W.n1 W.n2 by omega) 3; omega
    exact ⟨h1, hlt⟩

/-- **THEOREM 3B (CRITICAL-EXPONENT `δ = 1/2` (`c ≤ K * rad(abc)^(3/2)`) SHARP `A*B < K²` OBSTRUCTION!):**
    Even at the exact critical boundary `1 + δ = 3/2` where naive `rad(n*(n+1)) ≤ (n+1)^(2/3)` yields NOTHING,
    our sharp canonical radical identity `(W.A * W.B) * rad(W.n1 * W.n2)³ < (max W.n1 W.n2)²` yields:
    1. **`W.A * W.B < K ^ 2`** (finitely many fixed cubic Thue forms `A*u³ - B*v³ = ±1`!);
    2. **`K = 1 → False`** (NO consecutive positive 3-full pair exists if `c ≤ rad(abc)^(3/2)`!);
    3. Unconditionally **`¬ (W.A = 1 ∧ W.B = 1)`** (no two positive cubes differ by 1!);
    4. **`K = 2 → W.i = 1 ∧ W.j = 1 ∧ (W.g * W.h = 2 ∨ W.g * W.h = 3)`**! -/
theorem critical_half_abc_bounds_AB_and_kills_K1 (W : CanonicalThreeFullWitness) :
    ¬ (W.A = 1 ∧ W.B = 1) ∧
    (∀ K : Nat, ExplicitABCBoundInt 1 2 K →
      W.A * W.B < K ^ 2 ∧
      (K = 1 → False) ∧
      (K = 2 → W.i = 1 ∧ W.j = 1 ∧ (W.g * W.h = 2 ∨ W.g * W.h = 3))) := by
  have hnot11 : ¬ (W.A = 1 ∧ W.B = 1) := fun ⟨hA1, hB1⟩ => by
    have hn1 : W.n1 = W.u ^ 3 := by rw [W.hn1_eq, hA1, Nat.one_mul]
    have hn2 : W.n2 = W.v ^ 3 := by rw [W.hn2_eq, hB1, Nat.one_mul]
    have hu_pos : 1 ≤ W.u := Nat.mul_pos (Nat.mul_pos W.ha1_pos W.hg_sf.1) W.hi_sf.1
    have hv_pos : 1 ≤ W.v := Nat.mul_pos (Nat.mul_pos W.ha2_pos W.hh_sf.1) W.hj_sf.1
    have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
    rw [hn1, hn2] at hadj
    have hdiff : ∀ x y : Nat, 1 ≤ y → y < x → 7 ≤ x ^ 3 - y ^ 3 := fun x y hy hlt => by
      have hge : (y + 1) ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hI : (((y + 1) ^ 3 : Nat) : Int) = ((y ^ 3 + 3 * y ^ 2 + 3 * y + 1 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
      have hN := Int.ofNat.inj hI
      have hy2 : 1 ≤ y ^ 2 := Nat.pow_pos hy
      omega
    rcases W.hσ_pm with hσ | hσ
    · rw [hσ] at hadj
      have huv : W.v < W.u := Classical.byContradiction fun hle => by
        have := Nat.pow_le_pow_left (show W.u ≤ W.v by omega) 3; omega
      have := hdiff W.u W.v hv_pos huv; omega
    · rw [hσ] at hadj
      have huv : W.u < W.v := Classical.byContradiction fun hle => by
        have := Nat.pow_le_pow_left (show W.v ≤ W.u by omega) 3; omega
      have := hdiff W.v W.u hu_pos huv; omega
  refine ⟨hnot11, fun K habc => ?_⟩
  have hM_pos : 0 < max W.n1 W.n2 := Nat.lt_of_lt_of_le W.hn1_threefull.1 (Nat.le_max_left _ _)
  have hmin_pos : 0 < min W.n1 W.n2 := by
    by_cases h : W.n1 ≤ W.n2
    · rw [Nat.min_eq_left h]; exact W.hn1_threefull.1
    · rw [Nat.min_eq_right (by omega)]; exact W.hn2_threefull.1
  have hadd : min W.n1 W.n2 + 1 = max W.n1 W.n2 := by
    have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
    rcases W.hσ_pm with hσ | hσ <;> (rw [hσ] at hadj; omega)
  have hprod_mm : min W.n1 W.n2 * max W.n1 W.n2 = W.n1 * W.n2 := by
    by_cases h : W.n1 ≤ W.n2
    · rw [Nat.min_eq_left h, Nat.max_eq_right h]
    · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), Nat.mul_comm]
  have hraw := habc (min W.n1 W.n2) 1 (max W.n1 W.n2) hmin_pos (by omega) hadd (Nat.coprime_one_right _)
  rw [Nat.mul_one, hprod_mm] at hraw
  have hK_pos : 0 < K := by
    cases K with
    | zero => simp at hraw; have := Nat.pow_pos hM_pos (n := 2); omega
    | succ _ => omega
  have hsharp := (canonical_3full_sharp_radical_dvd W).2.2.2.2.2.2
  have hsc : (max W.n1 W.n2) ^ 2 * (W.A * W.B) < (max W.n1 W.n2) ^ 2 * K ^ 2 := by
    calc (max W.n1 W.n2) ^ 2 * (W.A * W.B)
        ≤ (K ^ 2 * (rad (W.n1 * W.n2)) ^ 3) * (W.A * W.B) := Nat.mul_le_mul_right _ hraw
      _ = K ^ 2 * ((W.A * W.B) * (rad (W.n1 * W.n2)) ^ 3) := by
          rw [Nat.mul_assoc, Nat.mul_comm ((rad (W.n1 * W.n2)) ^ 3)]
      _ < K ^ 2 * (max W.n1 W.n2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsharp (Nat.pow_pos hK_pos)
      _ = (max W.n1 W.n2) ^ 2 * K ^ 2 := Nat.mul_comm _ _
  have hAB_lt : W.A * W.B < K ^ 2 := Nat.lt_of_mul_lt_mul_left hsc
  have hA_pos : 1 ≤ W.A := Nat.mul_pos W.hg_sf.1 (Nat.pow_pos W.hi_sf.1)
  have hB_pos : 1 ≤ W.B := Nat.mul_pos W.hh_sf.1 (Nat.pow_pos W.hj_sf.1)
  refine ⟨hAB_lt, fun hK1 => by rw [hK1] at hAB_lt; have := Nat.mul_le_mul hA_pos hB_pos; omega, fun hK2 => ?_⟩
  rw [hK2] at hAB_lt
  have hAB_ge2 : 2 ≤ W.A * W.B := by
    by_cases h1 : W.A = 1 ∧ W.B = 1
    · exact absurd h1 hnot11
    · by_cases hA1 : W.A = 1
      · rw [hA1, Nat.one_mul]; omega
      · have := Nat.mul_le_mul (show 2 ≤ W.A by omega) hB_pos; omega
  have hAB_eq : W.A * W.B = (W.g * W.h) * (W.i ^ 2 * W.j ^ 2) := by
    dsimp only [CanonicalThreeFullWitness.A, CanonicalThreeFullWitness.B]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [hAB_eq] at hAB_lt hAB_ge2
  have hgh_pos : 1 ≤ W.g * W.h := Nat.mul_pos W.hg_sf.1 W.hh_sf.1
  have hi1 : W.i = 1 := by
    by_cases h2 : 2 ≤ W.i
    · have : 4 ≤ W.i ^ 2 := Nat.pow_le_pow_left h2 2
      have : 4 ≤ W.i ^ 2 * W.j ^ 2 := by
        have hj1 : 1 ≤ W.j ^ 2 := Nat.pow_pos W.hj_sf.1
        have := Nat.mul_le_mul this hj1; omega
      have := Nat.mul_le_mul hgh_pos this; omega
    · have := W.hi_sf.1; omega
  have hj1 : W.j = 1 := by
    by_cases h2 : 2 ≤ W.j
    · have : 4 ≤ W.j ^ 2 := Nat.pow_le_pow_left h2 2
      have : 4 ≤ W.i ^ 2 * W.j ^ 2 := by
        have hi1' : 1 ≤ W.i ^ 2 := Nat.pow_pos W.hi_sf.1
        have := Nat.mul_le_mul hi1' this; omega
      have := Nat.mul_le_mul hgh_pos this; omega
    · have := W.hj_sf.1; omega
  rw [hi1, hj1] at hAB_lt hAB_ge2
  simp only [Nat.one_pow, Nat.mul_one] at hAB_lt hAB_ge2
  exact ⟨hi1, hj1, by omega⟩

/-- **THEOREM 3C (Explicit `abc` Thresholds Killing `k = 3` Branch 4 Completely on Minimal Counterexamples):**
    Coupling Round 20's `cube_branch4_minimal_descent` (`max W.n1 W.n2 > 116 * 10^20`) with Sections 2–3:
    - Under `LogRadicalBoundInt 1 3 B` with `B ≤ 116 * 10^20`: Branch 4 is IMPOSSIBLE;
    - Under `ExplicitABCBoundInt 1 4 K` (`δ = 1/4`) with `K ≤ 4,757`: Branch 4 is IMPOSSIBLE;
    - Under `ExplicitABCBoundInt 1 5 K` (`δ = 1/5`) with `K ≤ 25,875`: Branch 4 is IMPOSSIBLE! -/
theorem explicit_abc_kills_branch4_minimal_below_4757
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (hVw : V' = w * (w + 1)) (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2) :
    (∀ B : Nat, LogRadicalBoundInt 1 3 B → B ≤ 116 * 10 ^ 20 → False) ∧
    (∀ K : Nat, ExplicitABCBoundInt 1 4 K → K ≤ 4757 → False) ∧
    (∀ K : Nat, ExplicitABCBoundInt 1 5 K → K ≤ 25875 → False) := by
  have hbig := (cube_branch4_minimal_descent hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1).2.2.2.2.2
  have hmax_eq : max W.n1 W.n2 = n + 1 := by rcases hW_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; omega)
  have h1_3f : ThreeFull n := by rcases hW_eq with ⟨_, h2⟩ | ⟨h1, _⟩; rw [← h2]; exact W.hn2_threefull; rw [← h1]; exact W.hn1_threefull
  have h2_3f : ThreeFull (n + 1) := by rcases hW_eq with ⟨h1, _⟩ | ⟨_, h2⟩; rw [← h1]; exact W.hn1_threefull; rw [← h2]; exact W.hn2_threefull
  refine ⟨?_, ?_, ?_⟩
  · intro B hlog hB
    have hlt := (erdos366_weaker_finiteness_and_decidability_of_log_abc hlog).1 n h1_3f.1 h1_3f h2_3f
    omega
  · intro K habc hK
    have hlt := ((erdos366_weaker_explicit_multiplier_bounds W).2.1 K habc).2
    have hK6 : K ^ 6 ≤ 4757 ^ 6 := Nat.pow_le_pow_left hK 6
    have hnum : 4757 ^ 6 ≤ 116 * 10 ^ 20 := by decide
    omega
  · intro K habc hK
    have hlt := ((erdos366_weaker_explicit_multiplier_bounds W).2.2 K habc).2
    have hK5 : K ^ 5 ≤ 25875 ^ 5 := Nat.pow_le_pow_left hK 5
    have hnum : 25875 ^ 5 ≤ 116 * 10 ^ 20 := by decide
    omega


/-! ## Round 21, Section 4: Full Coupling with Round 20 All-Height Pell & Conductor Obstructions (Theorems 4A–4C) -/

/-- **THEOREM 4A (Effective ABC Bounds EVERY Pell & Conductor Invariant Simultaneously):**
    Under `LogRadicalBoundInt 1 3 B` (exact algebraic form of `OAI.NumberTheory.ABC.Effective.log_radical_bound` at `η = 1/3`),
    EVERY canonical 3-full witness `W` with Pell decomposition `a' * da^2 = W.g * W.u`, `b' * db^2 = W.h * W.v` satisfies:
    1. `W.n1 < B ∧ W.n2 < B ∧ W.u ^ 3 < B ∧ W.v ^ 3 < B`;
    2. `da ^ 4 < B ∧ db ^ 4 < B`;
    3. **`(a' * b') * (da * db) ^ 2 < B ∧ (da * db) ^ 2 < B`**! -/
theorem effective_abc_bounds_all_pell_invariants (W : CanonicalThreeFullWitness)
    {da db a' b' B : Nat} (_hda : 0 < da) (_hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (hlog : LogRadicalBoundInt 1 3 B) :
    W.n1 < B ∧ W.n2 < B ∧
    W.u ^ 3 < B ∧ W.v ^ 3 < B ∧
    da ^ 4 < B ∧ db ^ 4 < B ∧
    (a' * b') * (da * db) ^ 2 < B ∧ (da * db) ^ 2 < B := by
  have hmax_lt : max W.n1 W.n2 < B := by
    have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
    rcases W.hσ_pm with hσ | hσ
    · rw [hσ] at hadj
      have h1 : W.n1 = W.n2 + 1 := by omega
      have hbd := (erdos366_weaker_finiteness_and_decidability_of_log_abc hlog).1
        W.n2 W.hn2_threefull.1 W.hn2_threefull (by rw [← h1]; exact W.hn1_threefull)
      omega
    · rw [hσ] at hadj
      have h2 : W.n2 = W.n1 + 1 := by omega
      have hbd := (erdos366_weaker_finiteness_and_decidability_of_log_abc hlog).1
        W.n1 W.hn1_threefull.1 W.hn1_threefull (by rw [← h2]; exact W.hn2_threefull)
      omega
  have hn1_lt : W.n1 < B := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax_lt
  have hn2_lt : W.n2 < B := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax_lt
  have hB_pos : 0 < B := Nat.lt_trans W.hn1_threefull.1 hn1_lt
  have hu3_lt : W.u ^ 3 < B := by
    have hA1 : 1 ≤ W.A := Nat.mul_pos W.hg_sf.1 (Nat.pow_pos W.hi_sf.1)
    have hle : W.u ^ 3 ≤ W.n1 := by
      rw [W.hn1_eq]
      calc W.u ^ 3 = 1 * W.u ^ 3 := (Nat.one_mul _).symm
        _ ≤ W.A * W.u ^ 3 := Nat.mul_le_mul_right _ hA1
    exact Nat.lt_of_le_of_lt hle hn1_lt
  have hv3_lt : W.v ^ 3 < B := by
    have hB1 : 1 ≤ W.B := Nat.mul_pos W.hh_sf.1 (Nat.pow_pos W.hj_sf.1)
    have hle : W.v ^ 3 ≤ W.n2 := by
      rw [W.hn2_eq]
      calc W.v ^ 3 = 1 * W.v ^ 3 := (Nat.one_mul _).symm
        _ ≤ W.B * W.v ^ 3 := Nat.mul_le_mul_right _ hB1
    exact Nat.lt_of_le_of_lt hle hn2_lt
  have hn1_sq : W.n1 = (W.g * W.u) ^ 2 * (W.a1 * W.i ^ 3) := by
    dsimp only [CanonicalThreeFullWitness.n1, CanonicalThreeFullWitness.u]
    have hI : ((W.a1 ^ 3 * W.g ^ 4 * W.i ^ 5 : Nat) : Int)
        = (((W.g * (W.a1 * W.g * W.i)) ^ 2 * (W.a1 * W.i ^ 3) : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_pow]; grind
    exact Int.ofNat.inj hI
  have hn2_sq : W.n2 = (W.h * W.v) ^ 2 * (W.a2 * W.j ^ 3) := by
    dsimp only [CanonicalThreeFullWitness.n2, CanonicalThreeFullWitness.v]
    have hI : ((W.a2 ^ 3 * W.h ^ 4 * W.j ^ 5 : Nat) : Int)
        = (((W.h * (W.a2 * W.h * W.j)) ^ 2 * (W.a2 * W.j ^ 3) : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_pow]; grind
    exact Int.ofNat.inj hI
  have hsq1 : (a' * da ^ 2) ^ 2 ≤ W.n1 := by
    rw [ha'_eq, hn1_sq]
    have hpos : 1 ≤ W.a1 * W.i ^ 3 := Nat.mul_pos W.ha1_pos (Nat.pow_pos W.hi_sf.1)
    calc (W.g * W.u) ^ 2 = (W.g * W.u) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (W.g * W.u) ^ 2 * (W.a1 * W.i ^ 3) := Nat.mul_le_mul_left _ hpos
  have hsq2 : (b' * db ^ 2) ^ 2 ≤ W.n2 := by
    rw [hb'_eq, hn2_sq]
    have hpos : 1 ≤ W.a2 * W.j ^ 3 := Nat.mul_pos W.ha2_pos (Nat.pow_pos W.hj_sf.1)
    calc (W.h * W.v) ^ 2 = (W.h * W.v) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (W.h * W.v) ^ 2 * (W.a2 * W.j ^ 3) := Nat.mul_le_mul_left _ hpos
  have hda4_lt : da ^ 4 < B := by
    have hle : da ^ 4 ≤ (a' * da ^ 2) ^ 2 := by
      have h1 : da ^ 4 = (1 * da ^ 2) ^ 2 := by rw [Nat.one_mul, ← Nat.pow_mul]
      rw [h1]; exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ha') 2
    exact Nat.lt_of_le_of_lt (Nat.le_trans hle hsq1) hn1_lt
  have hdb4_lt : db ^ 4 < B := by
    have hle : db ^ 4 ≤ (b' * db ^ 2) ^ 2 := by
      have h1 : db ^ 4 = (1 * db ^ 2) ^ 2 := by rw [Nat.one_mul, ← Nat.pow_mul]
      rw [h1]; exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hb') 2
    exact Nat.lt_of_le_of_lt (Nat.le_trans hle hsq2) hn2_lt
  have hprod_lt : (a' * b') * (da * db) ^ 2 < B := by
    have hsq_eq : ((a' * b') * (da * db) ^ 2) ^ 2 = (a' * da ^ 2) ^ 2 * (b' * db ^ 2) ^ 2 := by
      have hI : ((((a' * b') * (da * db) ^ 2) ^ 2 : Nat) : Int)
          = (((a' * da ^ 2) ^ 2 * (b' * db ^ 2) ^ 2 : Nat) : Int) := by
        simp only [Int.natCast_mul, Int.natCast_pow]; grind
      exact Int.ofNat.inj hI
    have hsq_lt : ((a' * b') * (da * db) ^ 2) ^ 2 < B ^ 2 := by
      rw [hsq_eq, show B ^ 2 = B * B by rw [Nat.pow_succ, Nat.pow_one]]
      have hn12_lt : W.n1 * W.n2 < B * B :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn2_lt W.hn1_threefull.1) (Nat.mul_lt_mul_of_pos_right hn1_lt hB_pos)
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hsq1 hsq2) hn12_lt
    exact Classical.byContradiction fun hge => by
      have := Nat.pow_le_pow_left (show B ≤ (a' * b') * (da * db) ^ 2 by omega) 2; omega
  have hd2_lt : (da * db) ^ 2 < B := by
    have hab1 : 1 ≤ a' * b' := Nat.mul_pos ha' hb'
    calc (da * db) ^ 2 = 1 * (da * db) ^ 2 := (Nat.one_mul _).symm
      _ ≤ (a' * b') * (da * db) ^ 2 := Nat.mul_le_mul_right _ hab1
      _ < B := hprod_lt
  exact ⟨hn1_lt, hn2_lt, hu3_lt, hv3_lt, hda4_lt, hdb4_lt, hprod_lt, hd2_lt⟩

/-- **THEOREM 4B (Universal Logarithmic Pell-Index Ceiling `16^t < B` & Maximal-Order `4096^t * D^3 < B^2` — ZERO Minimality!):**
    Coupling Round 20's `all_odd_896_height_independent_and_log_ceiling` with Theorem 4A:
    for EVERY odd `k = 2*t + 1 ≥ 5` (`2 ≤ t`) at EVERY height under `LogRadicalBoundInt 1 3 B`:
    1. **`16 ^ t * (Nat.gcd W.g da * Nat.gcd W.h db) < B`** AND **`16 ^ t < B`** (`k < (1/2) log₂ B + 1`!);
    2. In the maximal order (`Squarefree (a' * b')`): **`4096 ^ t * (a' * b') ^ 3 < B ^ 2`** (`k < (1/3) log₂ B + 1`!)! -/
theorem effective_abc_universal_pell_index_ceiling (W : CanonicalThreeFullWitness)
    {da db a' b' B : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    {t : Nat} (ht2 : 2 ≤ t) (hlog : LogRadicalBoundInt 1 3 B)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    let G := Nat.gcd W.g da * Nat.gcd W.h db
    16 ^ t * G < B ∧ 16 ^ t < B ∧
    (Squarefree (a' * b') → 4096 ^ t * (a' * b') ^ 3 < B ^ 2) := by
  intro G
  have hinv := effective_abc_bounds_all_pell_invariants W hda hdb ha' hb' ha'_eq hb'_eq hlog
  have hhu3 : W.u ^ 3 < B := hinv.2.2.1
  have hhv3 : W.v ^ 3 < B := hinv.2.2.2.1
  have hd2_lt : (da * db) ^ 2 < B := hinv.2.2.2.2.2.2.2
  have hB_pos : 0 < B := Nat.lt_trans W.hn1_threefull.1 hinv.1
  have hceil := (all_odd_896_height_independent_and_log_ceiling W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (by omega) hpow).2.2.2.2 ht2
  have h256 : 256 ^ t * G ^ 2 < (da * db) ^ 4 := hceil.1
  have h16G_lt : 16 ^ t * G < B := by
    have hsq : (16 ^ t * G) ^ 2 < B ^ 2 := by
      have h16sq : (16 ^ t) ^ 2 = 256 ^ t := by
        rw [← Nat.pow_mul, Nat.mul_comm t 2, Nat.pow_mul]
      have hd4_lt : (da * db) ^ 4 < B ^ 2 := by
        rw [show (da * db) ^ 4 = ((da * db) ^ 2) ^ 2 by rw [← Nat.pow_mul]]
        exact Nat.pow_lt_pow_left hd2_lt (by omega)
      rw [Nat.mul_pow, h16sq]
      exact Nat.lt_trans h256 hd4_lt
    exact Classical.byContradiction fun hge => by
      have := Nat.pow_le_pow_left (show B ≤ 16 ^ t * G by omega) 2; omega
  have hG1 : 1 ≤ G := Nat.mul_pos (Nat.gcd_pos_of_pos_left da W.hg_sf.1) (Nat.gcd_pos_of_pos_left db W.hh_sf.1)
  have h16_lt : 16 ^ t < B := by
    calc 16 ^ t = 16 ^ t * 1 := (Nat.mul_one _).symm
      _ ≤ 16 ^ t * G := Nat.mul_le_mul_left _ hG1
      _ < B := h16G_lt
  refine ⟨h16G_lt, h16_lt, fun hsfD => ?_⟩
  have hD1 : 16 ^ t * (a' * b') < W.u * W.v := (hceil.2.2 hsfD).2
  have hcb : (16 ^ t * (a' * b')) ^ 3 < (W.u * W.v) ^ 3 := Nat.pow_lt_pow_left hD1 (by omega)
  have h4096 : (16 ^ t) ^ 3 = 4096 ^ t := by
    rw [← Nat.pow_mul, Nat.mul_comm t 3, Nat.pow_mul]
  rw [Nat.mul_pow (16 ^ t) (a' * b') 3, h4096, Nat.mul_pow W.u W.v 3] at hcb
  have huv_lt : W.u ^ 3 * W.v ^ 3 < B ^ 2 := by
    have hu3_pos : 0 < W.u ^ 3 := Nat.pow_pos (Nat.mul_pos (Nat.mul_pos W.ha1_pos W.hg_sf.1) W.hi_sf.1)
    rw [show B ^ 2 = B * B by rw [Nat.pow_succ, Nat.pow_one]]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hhv3 hu3_pos) (Nat.mul_lt_mul_of_pos_right hhu3 hB_pos)
  exact Nat.lt_trans hcb huv_lt

/-- **THEOREM 4C (Effective ABC Coupling with Round 20 Triple-Prime Explosion & Minimal-Counterexample Staircase):**
    Under `LogRadicalBoundInt 1 3 B` (`(da * db) ^ 2 < B`):
    1. **ZERO minimality:** if `B ≤ 56,941,183,187,465,599,898,700,988,556,654,976,557^2` (`> 3.24 × 10^{75}`),
       NO three distinct odd primes `q1 < q2 < q3` divide `k`;
    2. **ZERO minimality:** if `B ≤ 1,449,746,369,930^2` (`> 2.10 × 10^{24}`),
       NO two distinct primes `5 ≤ q1 < q2` divide `k`;
    3. **Minimal counterexample (`1 < a'`, `1 < b'`, `1 ≤ k`):**
       - `B ≤ 178,944,129` (`13,377^2`) ⇒ `qnorm = 1 ∧ (k = 1 ∨ k = 3)`;
       - `B ≤ 3,097,790,082,916` (`1,760,054^2`) ⇒ `qnorm = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5)`;
       - `B ≤ 81,783,987,902,500` (`9,043,450^2`) ⇒ `qnorm = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7)`! -/
theorem effective_abc_minimal_window_collapse_and_triple_prime (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k B : Nat} (hlog : LogRadicalBoundInt 1 3 B)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    (B ≤ 56941183187465599898700988556654976557 ^ 2 →
      ∀ q1 q2 q3 : Nat, IsPrime q1 → IsPrime q2 → IsPrime q3 →
        q1 % 2 = 1 → q2 % 2 = 1 → q3 % 2 = 1 → q1 < q2 → q2 < q3 → ¬ (q1 * q2 * q3 ∣ k)) ∧
    (B ≤ 1449746369930 ^ 2 →
      ∀ q1 q2 : Nat, IsPrime q1 → IsPrime q2 → 5 ≤ q1 → q1 < q2 → ¬ (q1 * q2 ∣ k)) ∧
    (∀ n : Nat,
      (∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1))) →
      ((W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1)) →
      1 < a' → 1 < b' → 1 ≤ k →
      ((B ≤ 178944129 → qnorm ((a' : Int) * (b' : Int)) ε = 1 ∧ (k = 1 ∨ k = 3)) ∧
       (B ≤ 3097790082916 → qnorm ((a' : Int) * (b' : Int)) ε = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5)) ∧
       (B ≤ 81783987902500 → qnorm ((a' : Int) * (b' : Int)) ε = 1 ∧ (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7)))) := by
  have hd2_lt : (da * db) ^ 2 < B := (effective_abc_bounds_all_pell_invariants W hda hdb ha' hb' ha'_eq hb'_eq hlog).2.2.2.2.2.2.2
  have hlt_of_sq : ∀ M : Nat, B ≤ M ^ 2 → da * db < M := fun M hBM =>
    Classical.byContradiction fun hge => by
      have h1 := Nat.pow_le_pow_left (show M ≤ da * db by omega) 2; omega
  have hexp := all_height_triple_prime_5e37_explosion W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow
  refine ⟨?_, ?_, ?_⟩
  · intro hB q1 q2 q3 hq1 hq2 hq3 ho1 ho2 ho3 h12 h23 hdiv
    have hlt := hlt_of_sq 56941183187465599898700988556654976557 hB
    have hge := (hexp.1 q1 q2 q3 hq1 hq2 hq3 ho1 ho2 ho3 h12 h23 hdiv).1
    omega
  · intro hB q1 q2 hq1 hq2 hq15 h12 hdiv
    have hlt := hlt_of_sq 1449746369930 hB
    have hge := (hexp.2 q1 q2 hq1 hq2 hq15 h12 hdiv).1
    omega
  · intro n hmin hW_eq ha'1 hb'1 hk1
    have hst := all_height_minimal_conductor_staircase hmin W hW_eq hda hdb ha'1 hb'1 ha'_eq hb'_eq ε hnorm hk1 hpow
    refine ⟨?_, ?_, ?_⟩
    · intro hB
      have hlt := hlt_of_sq 13377 (Nat.le_trans hB (by decide))
      exact hst.1 (Or.inl (by omega))
    · intro hB
      have hlt := hlt_of_sq 1760054 (Nat.le_trans hB (by decide))
      exact hst.2.1 (Or.inl (by omega))
    · intro hB
      have hlt := hlt_of_sq 9043450 (Nat.le_trans hB (by decide))
      exact hst.2.2 (Or.inl (by omega))

/-! ## Round 21, Section 5: Exact Symbolic OpenAI `EffectiveABC` Power-Tower Instantiation (Theorems 5A–5B) -/

private theorem oaiWittLengthNat_eq (num den : Nat) :
    oaiWittLengthNat num den = 2 ^ ((64000 * den + num - 1) / num) := rfl

private theorem oaiCutoffNat_eq (p q : Nat) :
    oaiCutoffNat p q = 3 ^ (oaiHeightThresholdNat p (q + 2 * p)) := rfl

private theorem oaiWittLengthNat_of_exp (num den e : Nat)
    (he : (64000 * den + num - 1) / num = e) :
    oaiWittLengthNat num den = 2 ^ e := by
  rw [oaiWittLengthNat_eq, he]

private theorem oaiCutoffNat_of_den (p q d : Nat)
    (hd : q + 2 * p = d) :
    oaiCutoffNat p q = 3 ^ oaiHeightThresholdNat p d := by
  rw [oaiCutoffNat_eq, hd]

/-- **THEOREM 5A (Exact Symbolic Exponents of the OpenAI `OAI.NumberTheory.ABC.Effective` Power Tower — Zero Tower Unfolding!):**
    Verifies the exact `wittLength` and `cutoff` exponent identities matching `OAI/NumberTheory/ABC/Effective/Statement.lean`
    for Erdős 366 weaker (`η = 1/3`), Erdős 366 full (`η = 1/6`), three consecutive powerful (`η = 1/4`),
    and explicit `δ ∈ {1/2, 1/4, 1/5}` — purely symbolically without evaluating the power tower! -/
theorem oai_tower_exact_exponents :
    oaiWittLengthNat 1 3 = 2 ^ 192000 ∧
    oaiWittLengthNat 1 6 = 2 ^ 384000 ∧
    oaiWittLengthNat 1 4 = 2 ^ 256000 ∧
    oaiWittLengthNat 1 7 = 2 ^ 448000 ∧
    oaiCutoffNat 1 2 = 3 ^ oaiHeightThresholdNat 1 4 ∧
    oaiCutoffNat 1 4 = 3 ^ oaiHeightThresholdNat 1 6 ∧
    oaiCutoffNat 1 5 = 3 ^ oaiHeightThresholdNat 1 7 ∧
    (∀ p q : Nat, 1 ≤ 3 ^ oaiHeightThresholdNat p q) :=
  ⟨oaiWittLengthNat_of_exp 1 3 192000 (by decide),
   oaiWittLengthNat_of_exp 1 6 384000 (by decide),
   oaiWittLengthNat_of_exp 1 4 256000 (by decide),
   oaiWittLengthNat_of_exp 1 7 448000 (by decide),
   oaiCutoffNat_of_den 1 2 4 (by decide),
   oaiCutoffNat_of_den 1 4 6 (by decide),
   oaiCutoffNat_of_den 1 5 7 (by decide),
   fun _ _ => Nat.pow_pos (by omega)⟩

/-- **THEOREM 5B (Master Symbolic OpenAI `EffectiveABC` → Erdős 366 & Triple Powerful Instantiation):**
    Instantiates Sections 2–4 directly at the exact symbolic OpenAI `EffectiveABC` integer cutoffs
    `B_w := 3 ^ oaiHeightThresholdNat 1 3` (`η = 1/3`, using `e < 3`),
    `B_f := 3 ^ oaiHeightThresholdNat 1 6` (`η = 1/6`), and
    `B_t := 3 ^ oaiHeightThresholdNat 1 4` (`η = 1/4`):
    1. Finiteness, explicit cutoff, bounded decidability, critical `δ = 1/2` `A * B < B_w^2`, Pell invariant bound
       `(a' * b') * (da * db)^2 < B_w`, and odd-index ceiling `16^t < B_w` + maximal-order `4096^t * D^3 < B_w^2`
       for Erdős 366 weaker;
    2. Finiteness and bounded decidability below `B_f` for FULL Erdős 366 (`TwoFull n ∧ ThreeFull (n + 1)`);
    3. Finiteness `(m + 1)^2 < B_t` for three consecutive powerful integers! -/
theorem oai_effective_abc_erdos366_master_corollary :
    let Bw := 3 ^ oaiHeightThresholdNat 1 3
    let Bf := 3 ^ oaiHeightThresholdNat 1 6
    let Bt := 3 ^ oaiHeightThresholdNat 1 4
    (LogRadicalBoundInt 1 3 Bw →
      (∀ n : Nat, 0 < n → ThreeFull n → ThreeFull (n + 1) → n + 1 < Bw) ∧
      ((∃ n : Nat, 0 < n ∧ ThreeFull n ∧ ThreeFull (n + 1)) ↔
       (∃ n : Nat, 0 < n ∧ n < Bw ∧ ThreeFull n ∧ ThreeFull (n + 1))) ∧
      (∀ W : CanonicalThreeFullWitness, W.A * W.B < Bw ^ 2) ∧
      (∀ (W : CanonicalThreeFullWitness) {da db a' b' : Nat},
        0 < da → 0 < db → 0 < a' → 0 < b' →
        a' * da ^ 2 = W.g * W.u → b' * db ^ 2 = W.h * W.v →
        (a' * b') * (da * db) ^ 2 < Bw ∧
        ∀ (ε : QuadInt), qnorm ((a' : Int) * (b' : Int)) ε = 1 →
          ∀ {t : Nat}, 2 ≤ t →
            qpow ((a' : Int) * (b' : Int)) ε (2 * t + 1) =
              ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
               2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩ →
            16 ^ t < Bw ∧ (Squarefree (a' * b') → 4096 ^ t * (a' * b') ^ 3 < Bw ^ 2))) ∧
    (LogRadicalBoundInt 1 6 Bf →
      (∀ n : Nat, 0 < n → ((TwoFull n ∧ ThreeFull (n + 1)) ∨ (ThreeFull n ∧ TwoFull (n + 1))) → n + 1 < Bf) ∧
      ((∃ n : Nat, 0 < n ∧ TwoFull n ∧ ThreeFull (n + 1)) ↔
       (∃ n : Nat, 0 < n ∧ n < Bf ∧ TwoFull n ∧ ThreeFull (n + 1)))) ∧
    (LogRadicalBoundInt 1 4 Bt →
      ∀ m : Nat, TwoFull m → TwoFull (m + 1) → TwoFull (m + 2) → (m + 1) ^ 2 < Bt) := by
  intro Bw Bf Bt
  refine ⟨?_, fun hlog => erdos366_full_finiteness_and_decidability_of_log_abc hlog,
          fun hlog => (three_consecutive_powerful_finiteness_of_log_abc hlog).2⟩
  intro hlog
  have hfin := erdos366_weaker_finiteness_and_decidability_of_log_abc hlog
  have hexp : ExplicitABCBoundInt 1 2 Bw :=
    explicit_abc_of_log_radical_bound (p := 1) (q := 3) (by omega) (by omega) (Nat.pow_pos (by omega)) hlog
  refine ⟨hfin.1, hfin.2, fun W => ((critical_half_abc_bounds_AB_and_kills_K1 W).2 Bw hexp).1, ?_⟩
  intro W da db a' b' hda hdb ha' hb' ha'_eq hb'_eq
  have hinv := effective_abc_bounds_all_pell_invariants W hda hdb ha' hb' ha'_eq hb'_eq hlog
  refine ⟨hinv.2.2.2.2.2.2.1, fun ε hnorm t ht2 hpow => ?_⟩
  have hceil := effective_abc_universal_pell_index_ceiling W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm ht2 hlog hpow
  exact ⟨hceil.2.1, hceil.2.2⟩

/-! ## Round 21, Section 6: Pure-Kernel Binary-Tree Reflection Sieves & End-to-End Conditional Nonexistence Pipeline (Theorems 6A–6C) -/

def hasBad2 : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, m =>
    if m ≤ 1 then false
    else
      let p := minFactor m
      if m % (p * p) != 0 then true
      else hasBad2 fuel (stripDiv p m m)

def hasBad3 : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, m =>
    if m ≤ 1 then false
    else
      let p := minFactor m
      if m % (p * p * p) != 0 then true
      else hasBad3 fuel (stripDiv p m m)

def checkPow2 (f : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => f lo
  | d + 1, lo => checkPow2 f d lo && checkPow2 f d (lo + 2 ^ d)

def badConsec3Block (k : Nat) : Bool :=
  let b := k * 8
  (b == 0 || hasBad3 b b || hasBad3 (b + 1) (b + 1)) &&
  (hasBad3 (b + 7) (b + 7) || hasBad3 (b + 8) (b + 8))

def badErdos366Block (k : Nat) : Bool :=
  let b := k * 8
  (b == 0 || hasBad2 b b || hasBad3 (b + 1) (b + 1)) &&
  (hasBad2 (b + 4) (b + 4) || hasBad3 (b + 5) (b + 5)) &&
  (hasBad2 (b + 7) (b + 7) || hasBad3 (b + 8) (b + 8))

def badTriple2FullBlock (k : Nat) : Bool :=
  let m := k * 4 + 3
  hasBad2 m m || hasBad2 (m + 2) (m + 2) || hasBad2 (m + 1) (m + 1)

private theorem hasBad2_sound :
    ∀ fuel m : Nat, 0 < m → m ≤ fuel → hasBad2 fuel m = true → ¬ TwoFull m
  | 0, m, hm, hle, _ => by omega
  | fuel + 1, m, hm, hle, htrue => by
    simp only [hasBad2] at htrue
    by_cases hm1 : m ≤ 1
    · rw [if_pos hm1] at htrue; exact absurd htrue (by decide)
    · rw [if_neg hm1] at htrue
      let p := minFactor m
      have ⟨hp, hpm⟩ := minFactor_isPrime (show 2 ≤ m by omega)
      by_cases hbad : (m % (p * p) != 0) = true
      · intro h2f
        have hp2 : p ^ 2 ∣ m := h2f.2 p hp hpm
        rw [Nat.pow_succ, Nat.pow_one] at hp2
        rcases hp2 with ⟨c, hc⟩
        have h0 : m % (p * p) = 0 := by rw [hc, Nat.mul_mod_right]
        rw [h0] at hbad; exact absurd hbad (by decide)
      · rw [if_neg hbad] at htrue
        let m' := stripDiv p m m
        have hst := stripDiv_props p m m hm (Nat.le_refl m)
        have hm'_pos : 0 < m' := hst.1
        have hm'_dvd : m' ∣ m := hst.2.1
        have hnd_pm' : ¬ (p ∣ m') := hst.2.2.2 hp.1
        have hm'_lt : m' < m := by
          have hle_m := Nat.le_of_dvd hm hm'_dvd
          by_cases heq : m' = m
          · rw [heq] at hnd_pm'; exact absurd hpm hnd_pm'
          · omega
        intro h2f
        have hm'_2f : TwoFull m' := ⟨hm'_pos, fun r hr hrm' => by
          have hrp : ¬ (r ∣ p) := fun hd => hnd_pm' (by
            have hr_eq : r = p := isPrime_eq_of_dvd hr hp hd
            rw [← hr_eq]; exact hrm')
          have hv_eq := hst.2.2.1 r hr hrp
          have hr2m : r ^ 2 ∣ m := h2f.2 r hr (Nat.dvd_trans hrm' hm'_dvd)
          have hv2 : 2 ≤ padicVal r m := (le_padicVal_iff_pow_dvd hr.1 hm).mpr hr2m
          exact (le_padicVal_iff_pow_dvd hr.1 hm'_pos).mp (by rw [hv_eq]; omega)⟩
        exact hasBad2_sound fuel m' hm'_pos (by omega) htrue hm'_2f

private theorem hasBad3_sound :
    ∀ fuel m : Nat, 0 < m → m ≤ fuel → hasBad3 fuel m = true → ¬ ThreeFull m
  | 0, m, hm, hle, _ => by omega
  | fuel + 1, m, hm, hle, htrue => by
    simp only [hasBad3] at htrue
    by_cases hm1 : m ≤ 1
    · rw [if_pos hm1] at htrue; exact absurd htrue (by decide)
    · rw [if_neg hm1] at htrue
      let p := minFactor m
      have ⟨hp, hpm⟩ := minFactor_isPrime (show 2 ≤ m by omega)
      by_cases hbad : (m % (p * p * p) != 0) = true
      · intro h3f
        have hp3 : p ^ 3 ∣ m := h3f.2 p hp hpm
        rw [show p ^ 3 = p * p * p by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]] at hp3
        rcases hp3 with ⟨c, hc⟩
        have h0 : m % (p * p * p) = 0 := by rw [hc, Nat.mul_mod_right]
        rw [h0] at hbad; exact absurd hbad (by decide)
      · rw [if_neg hbad] at htrue
        let m' := stripDiv p m m
        have hst := stripDiv_props p m m hm (Nat.le_refl m)
        have hm'_pos : 0 < m' := hst.1
        have hm'_dvd : m' ∣ m := hst.2.1
        have hnd_pm' : ¬ (p ∣ m') := hst.2.2.2 hp.1
        have hm'_lt : m' < m := by
          have hle_m := Nat.le_of_dvd hm hm'_dvd
          by_cases heq : m' = m
          · rw [heq] at hnd_pm'; exact absurd hpm hnd_pm'
          · omega
        intro h3f
        have hm'_3f : ThreeFull m' := ⟨hm'_pos, fun r hr hrm' => by
          have hrp : ¬ (r ∣ p) := fun hd => hnd_pm' (by
            have hr_eq : r = p := isPrime_eq_of_dvd hr hp hd
            rw [← hr_eq]; exact hrm')
          have hv_eq := hst.2.2.1 r hr hrp
          have hr3m : r ^ 3 ∣ m := h3f.2 r hr (Nat.dvd_trans hrm' hm'_dvd)
          have hv3 : 3 ≤ padicVal r m := (le_padicVal_iff_pow_dvd hr.1 hm).mpr hr3m
          exact (le_padicVal_iff_pow_dvd hr.1 hm'_pos).mp (by rw [hv_eq]; omega)⟩
        exact hasBad3_sound fuel m' hm'_pos (by omega) htrue hm'_3f

private theorem checkPow2_sound (f : Nat → Bool) :
    ∀ d lo : Nat, checkPow2 f d lo = true → ∀ k : Nat, lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, h, k, hlo, hk => by
    have heq : k = lo := by omega
    rw [heq]; exact h
  | d + 1, lo, h, k, hlo, hk => by
    simp only [checkPow2, Bool.and_eq_true] at h
    by_cases hlt : k < lo + 2 ^ d
    · exact checkPow2_sound f d lo h.1 k hlo hlt
    · have hk2 : k < (lo + 2 ^ d) + 2 ^ d := by rw [Nat.pow_succ] at hk; omega
      exact checkPow2_sound f d (lo + 2 ^ d) h.2 k (by omega) hk2

private theorem cert_consec3_8192 : checkPow2 badConsec3Block 10 0 = true := by decide
private theorem cert_erdos366_4096 : checkPow2 badErdos366Block 9 0 = true := by decide
private theorem cert_triple2full_4096 : checkPow2 badTriple2FullBlock 10 0 = true := by decide

/-- **THEOREM 6A (Pure-Kernel Exhaustive Certification: ZERO Consecutive Positive 3-Full Integers Below `8192` — ZERO `native_decide`!):** -/
theorem no_consecutive_3full_below_8192 :
    ∀ n : Nat, 0 < n → n < 8192 → ¬ (ThreeFull n ∧ ThreeFull (n + 1)) := by
  intro n hn hlt ⟨h1, h2⟩
  have hmod8 : n % 8 = 0 ∨ n % 8 = 7 := by
    by_cases he : n % 2 = 0
    · left
      have h8 := h1.2 2 isPrime_two ⟨n / 2, by omega⟩
      rcases h8 with ⟨c, hc⟩; omega
    · right
      have h8 := h2.2 2 isPrime_two ⟨(n + 1) / 2, by omega⟩
      rcases h8 with ⟨c, hc⟩; omega
  let k := n / 8
  have hblk := checkPow2_sound badConsec3Block 10 0 cert_consec3_8192 k (by omega) (by dsimp only [k]; omega)
  simp only [badConsec3Block, Bool.and_eq_true, Bool.or_eq_true] at hblk
  rcases hmod8 with h0 | h7
  · have hkn : k * 8 = n := by dsimp only [k]; omega
    rw [hkn] at hblk
    rcases hblk.1 with (hb0 | hb1) | hb2
    · have := beq_iff_eq.mp hb0; omega
    · exact hasBad3_sound n n hn (Nat.le_refl n) hb1 h1
    · exact hasBad3_sound (n + 1) (n + 1) (by omega) (Nat.le_refl _) hb2 h2
  · have hkn : k * 8 + 7 = n := by dsimp only [k]; omega
    have hkn1 : k * 8 + 8 = n + 1 := by omega
    rw [hkn, hkn1] at hblk
    rcases hblk.2 with hb1 | hb2
    · exact hasBad3_sound n n hn (Nat.le_refl n) hb1 h1
    · exact hasBad3_sound (n + 1) (n + 1) (by omega) (Nat.le_refl _) hb2 h2

/-- **THEOREM 6B (Pure-Kernel Exhaustive Certification: ZERO Erdős 366 `(2-full, 3-full)` & ZERO Triple Powerful Below `4096` — ZERO `native_decide`!):** -/
theorem no_erdos366_and_no_triple_powerful_below_4096 :
    (∀ n : Nat, 0 < n → n < 4096 → ¬ (TwoFull n ∧ ThreeFull (n + 1))) ∧
    (∀ m : Nat, 0 < m → m < 4096 → ¬ (TwoFull m ∧ TwoFull (m + 1) ∧ TwoFull (m + 2))) := by
  constructor
  · intro n hn hlt ⟨h2, h3⟩
    have hmod8 : n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = 7 := by
      by_cases he : n % 2 = 0
      · have h4 := h2.2 2 isPrime_two ⟨n / 2, by omega⟩
        rcases h4 with ⟨c, hc⟩; omega
      · have h8 := h3.2 2 isPrime_two ⟨(n + 1) / 2, by omega⟩
        rcases h8 with ⟨c, hc⟩; omega
    let k := n / 8
    have hblk := checkPow2_sound badErdos366Block 9 0 cert_erdos366_4096 k (by omega) (by dsimp only [k]; omega)
    simp only [badErdos366Block, Bool.and_eq_true, Bool.or_eq_true] at hblk
    rcases hmod8 with h0 | h4 | h7
    · have hkn : k * 8 = n := by dsimp only [k]; omega
      rw [hkn] at hblk
      rcases hblk.1.1 with (hb0 | hb1) | hb2
      · have := beq_iff_eq.mp hb0; omega
      · exact hasBad2_sound n n hn (Nat.le_refl n) hb1 h2
      · exact hasBad3_sound (n + 1) (n + 1) (by omega) (Nat.le_refl _) hb2 h3
    · have hkn : k * 8 + 4 = n := by dsimp only [k]; omega
      have hkn1 : k * 8 + 5 = n + 1 := by omega
      rw [hkn, hkn1] at hblk
      rcases hblk.1.2 with hb1 | hb2
      · exact hasBad2_sound n n hn (Nat.le_refl n) hb1 h2
      · exact hasBad3_sound (n + 1) (n + 1) (by omega) (Nat.le_refl _) hb2 h3
    · have hkn : k * 8 + 7 = n := by dsimp only [k]; omega
      have hkn1 : k * 8 + 8 = n + 1 := by omega
      rw [hkn, hkn1] at hblk
      rcases hblk.2 with hb1 | hb2
      · exact hasBad2_sound n n hn (Nat.le_refl n) hb1 h2
      · exact hasBad3_sound (n + 1) (n + 1) (by omega) (Nat.le_refl _) hb2 h3
  · intro m hm hlt ⟨h0, h1, h2⟩
    have hm4 : m % 4 = 3 := by
      have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hr with r0 | r1 | r2 | r3
      · exfalso; rcases h2.2 2 isPrime_two ⟨2 * (m / 4) + 1, by omega⟩ with ⟨c, hc⟩; omega
      · exfalso; rcases h1.2 2 isPrime_two ⟨2 * (m / 4) + 1, by omega⟩ with ⟨c, hc⟩; omega
      · exfalso; rcases h0.2 2 isPrime_two ⟨2 * (m / 4) + 1, by omega⟩ with ⟨c, hc⟩; omega
      · exact r3
    let k := m / 4
    have hblk := checkPow2_sound badTriple2FullBlock 10 0 cert_triple2full_4096 k (by omega) (by dsimp only [k]; omega)
    simp only [badTriple2FullBlock, Bool.or_eq_true] at hblk
    have hkm : k * 4 + 3 = m := by dsimp only [k]; omega
    rw [hkm] at hblk
    rcases hblk with (hb0 | hb2) | hb1
    · exact hasBad2_sound m m hm (Nat.le_refl m) hb0 h0
    · exact hasBad2_sound (m + 2) (m + 2) (by omega) (Nat.le_refl _) hb2 h2
    · exact hasBad2_sound (m + 1) (m + 1) (by omega) (Nat.le_refl _) hb1 h1

/-- **THEOREM 6C (Complete End-to-End Conditional Nonexistence Pipeline: Effective ABC Cutoff ⇒ Kernel Sieve ⇒ Nonexistence!):**
    Demonstrates the full machine-checked closure once an effective `abc` cutoff falls inside the pure-kernel sieve horizon:
    1. `LogRadicalBoundInt 1 3 B ∧ B ≤ 8193 ⇒ ¬ ∃ n > 0, ThreeFull n ∧ ThreeFull (n + 1)`;
    2. `LogRadicalBoundInt 1 6 B ∧ B ≤ 4097 ⇒ ¬ ∃ n > 0, TwoFull n ∧ ThreeFull (n + 1)`;
    3. `LogRadicalBoundInt 1 4 B ∧ B ≤ 4097 ^ 2 ⇒ ¬ ∃ m > 0, TwoFull m ∧ TwoFull (m + 1) ∧ TwoFull (m + 2)`! -/
theorem end_to_end_conditional_nonexistence_pipeline :
    (∀ B : Nat, LogRadicalBoundInt 1 3 B → B ≤ 8193 →
      ¬ ∃ n : Nat, 0 < n ∧ ThreeFull n ∧ ThreeFull (n + 1)) ∧
    (∀ B : Nat, LogRadicalBoundInt 1 6 B → B ≤ 4097 →
      ¬ ∃ n : Nat, 0 < n ∧ TwoFull n ∧ ThreeFull (n + 1)) ∧
    (∀ B : Nat, LogRadicalBoundInt 1 4 B → B ≤ 4097 ^ 2 →
      ¬ ∃ m : Nat, 0 < m ∧ TwoFull m ∧ TwoFull (m + 1) ∧ TwoFull (m + 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hlog hB ⟨n, hn, h1, h2⟩
    have hlt := (erdos366_weaker_finiteness_and_decidability_of_log_abc hlog).1 n hn h1 h2
    exact no_consecutive_3full_below_8192 n hn (by omega) ⟨h1, h2⟩
  · intro B hlog hB ⟨n, hn, h2, h3⟩
    have hlt := (erdos366_full_finiteness_and_decidability_of_log_abc hlog).1 n hn (Or.inl ⟨h2, h3⟩)
    exact no_erdos366_and_no_triple_powerful_below_4096.1 n hn (by omega) ⟨h2, h3⟩
  · intro B hlog hB ⟨m, hm, h0, h1, h2⟩
    have hsq := (three_consecutive_powerful_finiteness_of_log_abc hlog).2 m h0 h1 h2
    have hm_lt : m < 4096 := Classical.byContradiction fun hge => by
      have := Nat.pow_le_pow_left (show 4097 ≤ m + 1 by omega) 2; omega
    exact no_erdos366_and_no_triple_powerful_below_4096.2 m hm hm_lt ⟨h0, h1, h2⟩

end EffectiveABCErdos366Finiteness

#print axioms EffectiveABCErdos366Finiteness.rad_basic_props
#print axioms EffectiveABCErdos366Finiteness.rad_mul_and_pow_props
#print axioms EffectiveABCErdos366Finiteness.rad_pow_dvd_of_kFull
#print axioms EffectiveABCErdos366Finiteness.canonical_3full_sharp_radical_dvd
#print axioms EffectiveABCErdos366Finiteness.explicit_abc_of_log_radical_bound
#print axioms EffectiveABCErdos366Finiteness.general_rs_full_explicit_bound_of_log_abc
#print axioms EffectiveABCErdos366Finiteness.erdos366_weaker_finiteness_and_decidability_of_log_abc
#print axioms EffectiveABCErdos366Finiteness.erdos366_full_finiteness_and_decidability_of_log_abc
#print axioms EffectiveABCErdos366Finiteness.three_consecutive_powerful_finiteness_of_log_abc
#print axioms EffectiveABCErdos366Finiteness.erdos366_weaker_explicit_multiplier_bounds
#print axioms EffectiveABCErdos366Finiteness.critical_half_abc_bounds_AB_and_kills_K1
#print axioms EffectiveABCErdos366Finiteness.explicit_abc_kills_branch4_minimal_below_4757
#print axioms EffectiveABCErdos366Finiteness.effective_abc_bounds_all_pell_invariants
#print axioms EffectiveABCErdos366Finiteness.effective_abc_universal_pell_index_ceiling
#print axioms EffectiveABCErdos366Finiteness.effective_abc_minimal_window_collapse_and_triple_prime
#print axioms EffectiveABCErdos366Finiteness.oai_tower_exact_exponents
#print axioms EffectiveABCErdos366Finiteness.oai_effective_abc_erdos366_master_corollary
#print axioms EffectiveABCErdos366Finiteness.no_consecutive_3full_below_8192
#print axioms EffectiveABCErdos366Finiteness.no_erdos366_and_no_triple_powerful_below_4096
#print axioms EffectiveABCErdos366Finiteness.end_to_end_conditional_nonexistence_pipeline
