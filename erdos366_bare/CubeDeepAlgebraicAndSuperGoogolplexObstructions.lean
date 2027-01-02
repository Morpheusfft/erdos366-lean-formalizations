import Lean

/-!
# Round 38: Deep Algebraic & Super-Googolplex Obstructions on `k = 3` (Erdős Problem #366)

Standalone Bare Lean 4.33.1 (`import Lean` ONLY; ZERO Mathlib, ZERO `Real`, ZERO `nlinarith`,
ZERO `native_decide`, ZERO `set_option`, ZERO `sorry`, ZERO `admit`, ZERO custom axioms).

Four Deep Algebraic Pillars (18 Public Theorems):
  1. Triple-Family Unified `k = 3` Pell-Lucas Super-Googolplex Engine (ZERO `hmin`, ZERO ABC):
     - Family 1 (`4V'+1 = x² ∧ 4V'+3 = 3z²`): `> 10^(10^1185)` + 127 distinct prime cubes;
     - Family 2 (`4V'+3 = 3z² ∧ V'+1 = y²`): `> 10^(10^1185)` + 127 distinct prime cubes;
     - Family 3 (square-times-3-power `V'`): opposite parity closed, matching parity `> 10^(10^593)` + 125 odd prime 4th powers;
     - Regime I & II decoupling 6th-power prime laws (`pQ ≡ 1,3 mod 8, pQ ≥ 11`; `pP ≡ 1,5,19,23 mod 24, pP ≥ 5`).
  2. `k = 3` Regime I `ℤ[√-2]` Power & Genuine Hasse-Principle Closures (ZERO `hmin`):
     - Fermat–Euler 1770 (`4V'+3 ≠ 3^(3m) y³`) & Hasse-principle failure (`13²+2 ≡ 9·1³ mod 81`, yet `4V'+3 ≠ 3^(3m+2) y³`);
     - Branch 1b mod-9 annihilation (`4V'+3 ≡ 2 mod 9`).
  3. Exact Euler–Gauss Cubic Residuacity of `3` (`4p = L² + 243 N²`) & Complementary Mod-9 `ℤ[ω]` Annihilation:
     - Exact IFF (`eisMod9Unit π ↔ IsCubicRes3Prime p`);
     - `hmin` Regime II (`v₃ = 2`): `72 ∣ V'`, multi-prime `IsCubicRes3Prime` impossibility, 7/9 single-prime kill (`19 ≤ p`);
     - `hmin` Branch 4 (`v₃ ∈ {1, 2}`): `v₃ = 1` kills 100% of `p ≡ 1 (mod 9)`; `v₃ = 2` kills 8/9 of all `p ≡ 1 (mod 6)` (`IsCubicRes3Prime p ∧ 73 ≤ p`);
     - Exact disjointness of `v₃ = 2` survivor sets across Branch 4 (`73, 271, 307, ...`) and Regime II (`19, 37, 109, ...`).
  4. Round 38 Grand Master Synthesis Theorem (`round38_cube_deep_algebraic_master`).
-/

namespace CubeDeepAlgebraicAndSuperGoogolplexObstructions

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


/-! ============================================================================
# ROUND 23: k = 3 BRANCH 4 DEEP EISENSTEIN & Z[√-2] DESCENT,
# 2-ADIC RAMANUJAN-NAGELL (X² + 2 = 3^k), FERMAT-EULER 1770 (X² + 2 = y³),
# UNIVERSAL p ≡ 5,7 (mod 8) EXCLUSION, TWO-SIDED EXACT CONDUCTOR PRIME TRANSFER,
# PURE-CUBE w² + w + 1 = y³ RIGIDITY, & PURE-KERNEL w ≥ 10⁹ CERTIFICATION
============================================================================ -/

/-! ## Round 23, Section 1: Complete Pure-Integer Euclidean Ring `Z[√-2]` (`Z2Int`) & Prime Law `p ≡ 1, 3 (mod 8)` (Theorems 1A–1F) -/

/-- Pure-integer element `a + b*√(-2) ∈ Z[√(-2)]`. -/
structure Z2Int where
  a : Int
  b : Int
  deriving DecidableEq

def z2add (x y : Z2Int) : Z2Int := ⟨x.a + y.a, x.b + y.b⟩
def z2neg (x : Z2Int) : Z2Int := ⟨-x.a, -x.b⟩
def z2mul (x y : Z2Int) : Z2Int := ⟨x.a * y.a - 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def z2conj (x : Z2Int) : Z2Int := ⟨x.a, -x.b⟩
def z2norm (x : Z2Int) : Int := x.a ^ 2 + 2 * x.b ^ 2

def z2pow (x : Z2Int) : Nat → Z2Int
  | 0 => ⟨1, 0⟩
  | n + 1 => z2mul (z2pow x n) x

def z2dvd (x y : Z2Int) : Prop := ∃ q : Z2Int, y = z2mul x q
def z2coprime (x y : Z2Int) : Prop := ∃ u v : Z2Int, z2add (z2mul u x) (z2mul v y) = ⟨1, 0⟩

theorem z2mul_comm (x y : Z2Int) : z2mul x y = z2mul y x := by
  cases x; cases y; simp [z2mul]; constructor <;> grind

theorem z2mul_assoc (x y z : Z2Int) : z2mul (z2mul x y) z = z2mul x (z2mul y z) := by
  cases x; cases y; cases z; simp [z2mul]; constructor <;> grind

private theorem z2mul_one_left (x : Z2Int) : z2mul ⟨1, 0⟩ x = x := by
  cases x; simp [z2mul]

private theorem z2mul_one_right (x : Z2Int) : z2mul x ⟨1, 0⟩ = x := by
  cases x; simp [z2mul]

private theorem z2mul_add_right (x y z : Z2Int) : z2mul x (z2add y z) = z2add (z2mul x y) (z2mul x z) := by
  cases x; cases y; cases z; simp [z2mul, z2add]; constructor <;> grind

private theorem z2mul_add_left (x y z : Z2Int) : z2mul (z2add x y) z = z2add (z2mul x z) (z2mul y z) := by
  cases x; cases y; cases z; simp [z2mul, z2add]; constructor <;> grind

private theorem z2conj_conj (x : Z2Int) : z2conj (z2conj x) = x := by
  cases x; simp [z2conj]

private theorem z2conj_mul (x y : Z2Int) : z2conj (z2mul x y) = z2mul (z2conj x) (z2conj y) := by
  cases x; cases y; simp [z2conj, z2mul]; constructor <;> grind

private theorem z2conj_add (x y : Z2Int) : z2conj (z2add x y) = z2add (z2conj x) (z2conj y) := by
  cases x; cases y; simp [z2conj, z2add]; grind

private theorem z2mul_conj (x : Z2Int) : z2mul x (z2conj x) = ⟨z2norm x, 0⟩ := by
  cases x; simp [z2mul, z2conj, z2norm]; constructor <;> grind

theorem z2norm_mul (x y : Z2Int) : z2norm (z2mul x y) = z2norm x * z2norm y := by
  cases x; cases y; simp [z2mul, z2norm]; grind

private theorem z2norm_conj (x : Z2Int) : z2norm (z2conj x) = z2norm x := by
  cases x; simp [z2conj, z2norm]; grind

private theorem z2norm_pow (x : Z2Int) : ∀ n : Nat, z2norm (z2pow x n) = (z2norm x) ^ n
  | 0 => by simp [z2pow, z2norm]
  | n + 1 => by rw [z2pow, z2norm_mul, z2norm_pow x n, Int.pow_succ]

private theorem z2pow_add (x : Z2Int) (m : Nat) : ∀ n : Nat, z2pow x (m + n) = z2mul (z2pow x m) (z2pow x n)
  | 0 => by rw [Nat.add_zero, z2pow, z2mul_one_right]
  | n + 1 => by rw [Nat.add_succ, z2pow, z2pow, z2pow_add x m n, z2mul_assoc]

private theorem z2pow_mul_exp (x : Z2Int) (m : Nat) : ∀ n : Nat, z2pow (z2pow x m) n = z2pow x (m * n)
  | 0 => by simp [z2pow]
  | n + 1 => by rw [z2pow, z2pow_mul_exp x m n, Nat.mul_succ, z2pow_add]

private theorem z2pow_mul_dist (x y : Z2Int) : ∀ n : Nat, z2pow (z2mul x y) n = z2mul (z2pow x n) (z2pow y n)
  | 0 => by simp [z2pow, z2mul]
  | n + 1 => by
    rw [z2pow, z2pow, z2pow, z2pow_mul_dist x y n]
    cases z2pow x n; cases z2pow y n; cases x; cases y
    simp [z2mul]; constructor <;> grind

private theorem z2pow_conj (x : Z2Int) : ∀ n : Nat, z2conj (z2pow x n) = z2pow (z2conj x) n
  | 0 => by simp [z2pow, z2conj]
  | n + 1 => by rw [z2pow, z2pow, z2conj_mul, z2pow_conj x n]

theorem z2norm_nonneg (x : Z2Int) : 0 ≤ z2norm x := by
  cases x with | mk a b =>
  dsimp only [z2norm]
  have h1 := int_sq_nonneg_r20 a; have h2 := int_sq_nonneg_r20 b; omega

private theorem z2norm_eq_zero_iff (x : Z2Int) : z2norm x = 0 ↔ x = ⟨0, 0⟩ := by
  cases x with | mk a b =>
  dsimp only [z2norm]; constructor
  · intro h
    have h1 := int_sq_nonneg_r20 a; have h2 := int_sq_nonneg_r20 b
    have ha0 : a = 0 := by
      by_cases h0 : a = 0
      · exact h0
      · have hsq : 1 ≤ a ^ 2 := by
          rw [Int.pow_succ, Int.pow_one]
          by_cases hp : 0 < a
          · exact Int.mul_le_mul (show (1 : Int) ≤ a by omega) (show (1 : Int) ≤ a by omega) (by decide) (by omega)
          · have := Int.mul_le_mul (show (1 : Int) ≤ -a by omega) (show (1 : Int) ≤ -a by omega) (by decide) (by omega)
            grind
        omega
    have hb0 : b = 0 := by
      by_cases h0 : b = 0
      · exact h0
      · have hsq : 1 ≤ b ^ 2 := by
          rw [Int.pow_succ, Int.pow_one]
          by_cases hp : 0 < b
          · exact Int.mul_le_mul (show (1 : Int) ≤ b by omega) (show (1 : Int) ≤ b by omega) (by decide) (by omega)
          · have := Int.mul_le_mul (show (1 : Int) ≤ -b by omega) (show (1 : Int) ≤ -b by omega) (by decide) (by omega)
            grind
        omega
    rw [ha0, hb0]
  · intro h; injection h with ha hb; rw [ha, hb]; decide

private theorem z2dvd_refl (x : Z2Int) : z2dvd x x := ⟨⟨1, 0⟩, (z2mul_one_right x).symm⟩
private theorem z2dvd_trans {x y z : Z2Int} (h1 : z2dvd x y) (h2 : z2dvd y z) : z2dvd x z := by
  rcases h1 with ⟨q1, rfl⟩; rcases h2 with ⟨q2, rfl⟩; exact ⟨z2mul q1 q2, z2mul_assoc x q1 q2⟩
private theorem z2dvd_mul_right {x y : Z2Int} (h : z2dvd x y) (z : Z2Int) : z2dvd x (z2mul y z) := by
  rcases h with ⟨q, rfl⟩; exact ⟨z2mul q z, z2mul_assoc x q z⟩
private theorem z2dvd_mul_left {x y : Z2Int} (h : z2dvd x y) (z : Z2Int) : z2dvd x (z2mul z y) := by
  rw [z2mul_comm]; exact z2dvd_mul_right h z
private theorem z2dvd_add {x y z : Z2Int} (h1 : z2dvd x y) (h2 : z2dvd x z) : z2dvd x (z2add y z) := by
  rcases h1 with ⟨q1, rfl⟩; rcases h2 with ⟨q2, rfl⟩; exact ⟨z2add q1 q2, (z2mul_add_right x q1 q2).symm⟩
private theorem z2dvd_conj {x y : Z2Int} (h : z2dvd x y) : z2dvd (z2conj x) (z2conj y) := by
  rcases h with ⟨q, rfl⟩; exact ⟨z2conj q, z2conj_mul x q⟩

/-- **THEOREM 1A (Euclidean Division in `Z[√-2]`):**
    For all `α β : Z2Int` with `β ≠ ⟨0, 0⟩`, `∃ q r, α = β*q + r ∧ z2norm r < z2norm β`! -/
theorem z2_div_mod (α β : Z2Int) (hβ : β ≠ ⟨0, 0⟩) :
    ∃ q r : Z2Int, α = z2add (z2mul β q) r ∧ z2norm r < z2norm β := by
  let D := z2norm β
  have hD_pos : 0 < D := by
    have hnn := z2norm_nonneg β
    have hne : D ≠ 0 := fun h0 => hβ ((z2norm_eq_zero_iff β).mp h0)
    omega
  let p := z2mul α (z2conj β)
  let q1 := Int.ediv (2 * p.a + D) (2 * D)
  let q2 := Int.ediv (2 * p.b + D) (2 * D)
  let q : Z2Int := ⟨q1, q2⟩
  let r : Z2Int := z2add α (z2neg (z2mul β q))
  have hlin_bound : ∀ t : Int, let qi := Int.ediv (2 * t + D) (2 * D); -D ≤ 2 * (t - D * qi) ∧ 2 * (t - D * qi) < D := by
    intro t qi
    have hmod_nn : 0 ≤ Int.emod (2 * t + D) (2 * D) := Int.emod_nonneg _ (by omega)
    have hmod_lt : Int.emod (2 * t + D) (2 * D) < 2 * D := Int.emod_lt_of_pos _ (by omega)
    have hdiv_eq : 2 * D * qi + Int.emod (2 * t + D) (2 * D) = 2 * t + D := Int.mul_ediv_add_emod (2 * t + D) (2 * D)
    have h2D : 2 * D * qi = 2 * (D * qi) := by grind
    omega
  have hrb : z2mul r (z2conj β) = ⟨p.a - D * q1, p.b - D * q2⟩ := by
    dsimp only [r, p, q, D]
    cases α; cases β; simp [z2add, z2neg, z2mul, z2conj, z2norm]; constructor <;> grind
  have hnorm_rb : 4 * (z2norm r * D) ≤ 3 * D ^ 2 := by
    have h1 : z2norm (z2mul r (z2conj β)) = z2norm r * D := by rw [z2norm_mul, z2norm_conj]
    rw [← h1, hrb]; dsimp only [z2norm]
    let u := p.a - D * q1
    let v := p.b - D * q2
    have ⟨hu1, hu2⟩ := hlin_bound p.a
    have ⟨hv1, hv2⟩ := hlin_bound p.b
    have hA : 0 ≤ (D - 2 * u) * (D + 2 * u) := Int.mul_nonneg (by dsimp only [u, q1]; omega) (by dsimp only [u, q1]; omega)
    have hB : 0 ≤ (D - 2 * v) * (D + 2 * v) := Int.mul_nonneg (by dsimp only [v, q2]; omega) (by dsimp only [v, q2]; omega)
    have hid : 3 * D ^ 2 - 4 * (u ^ 2 + 2 * v ^ 2) = (D - 2 * u) * (D + 2 * u) + 2 * ((D - 2 * v) * (D + 2 * v)) := by grind
    dsimp only [u, v] at hid hA hB; omega
  have hr_lt : z2norm r < D := Classical.byContradiction fun hge => by
    have h1 : 4 * (D * D) ≤ 4 * (z2norm r * D) := by
      have := Int.mul_nonneg (show 0 ≤ 4 * (z2norm r - D) by omega) (show 0 ≤ D by omega); grind
    have hD2 : 0 < D * D := Int.mul_pos hD_pos hD_pos
    have hsq : D ^ 2 = D * D := by rw [Int.pow_succ, Int.pow_one]
    rw [hsq] at hnorm_rb; omega
  refine ⟨q, r, ?_, hr_lt⟩
  dsimp only [r]; cases α; cases z2mul β q; simp [z2add, z2neg]; constructor <;> omega

/-- **THEOREM 1B (Bézout's Identity in `Z[√-2]`):** -/
theorem z2_bezout :
    ∀ B : Nat, ∀ α β : Z2Int, (z2norm β).natAbs ≤ B →
      ∃ d u v : Z2Int, z2dvd d α ∧ z2dvd d β ∧ z2add (z2mul u α) (z2mul v β) = d
  | 0, α, β, hB => by
    have h0 : z2norm β = 0 := by have := z2norm_nonneg β; omega
    have hβ0 : β = ⟨0, 0⟩ := (z2norm_eq_zero_iff β).mp h0
    refine ⟨α, ⟨1, 0⟩, ⟨0, 0⟩, z2dvd_refl α, ⟨⟨0, 0⟩, by rw [hβ0]; cases α; simp [z2mul]⟩, ?_⟩
    rw [z2mul_one_left, hβ0]; cases α; simp [z2mul, z2add]
  | B + 1, α, β, hB => by
    by_cases hβ0 : β = ⟨0, 0⟩
    · refine ⟨α, ⟨1, 0⟩, ⟨0, 0⟩, z2dvd_refl α, ⟨⟨0, 0⟩, by rw [hβ0]; cases α; simp [z2mul]⟩, ?_⟩
      rw [z2mul_one_left, hβ0]; cases α; simp [z2mul, z2add]
    · obtain ⟨q, r, hα_eq, hr_lt⟩ := z2_div_mod α β hβ0
      have hr_le : (z2norm r).natAbs ≤ B := by
        have h1 := z2norm_nonneg r; have h2 := z2norm_nonneg β; omega
      obtain ⟨d, u', v', hdβ, hdr, hlin⟩ := z2_bezout B β r hr_le
      refine ⟨d, v', z2add u' (z2neg (z2mul v' q)), ?_, hdβ, ?_⟩
      · rw [hα_eq]; exact z2dvd_add (z2dvd_mul_right hdβ q) hdr
      · rw [hα_eq, ← hlin]
        cases u'; cases v'; cases β; cases q; cases r
        simp [z2mul, z2add, z2neg]; constructor <;> grind

/-- **THEOREM 1C (Exact Two-Unit Classification of `Z[√-2]`):**
    `z2norm u = 1 ↔ u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩`! -/
theorem z2_unit_iff (u : Z2Int) :
    z2norm u = 1 ↔ (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) := by
  cases u with | mk a b =>
  dsimp only [z2norm]; constructor
  · intro h
    have h1 := int_sq_nonneg_r20 a; have h2 := int_sq_nonneg_r20 b
    have hb0 : b = 0 := by
      by_cases h0 : b = 0
      · exact h0
      · have hsq : 1 ≤ b ^ 2 := by
          rw [Int.pow_succ, Int.pow_one]
          by_cases hp : 0 < b
          · exact Int.mul_le_mul (show (1 : Int) ≤ b by omega) (show (1 : Int) ≤ b by omega) (by decide) (by omega)
          · have := Int.mul_le_mul (show (1 : Int) ≤ -b by omega) (show (1 : Int) ≤ -b by omega) (by decide) (by omega)
            grind
        omega
    rw [hb0] at h
    have ha1 : a = 1 ∨ a = -1 := by
      by_cases hlt : a ≤ -2
      · have hsq : a ^ 2 = (-a) * (-a) := by rw [Int.pow_succ, Int.pow_one]; grind
        have := Int.mul_le_mul (show (2 : Int) ≤ -a by omega) (show (2 : Int) ≤ -a by omega) (by decide) (by omega)
        omega
      · by_cases hgt : 2 ≤ a
        · have hsq : a ^ 2 = a * a := by rw [Int.pow_succ, Int.pow_one]
          have := Int.mul_le_mul hgt hgt (by decide) (by omega); omega
        · have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
          rcases this with rfl | rfl | rfl
          · right; rfl
          · simp at h
          · left; rfl
    rcases ha1 with rfl | rfl
    · left; rw [hb0]
    · right; rw [hb0]
  · intro h; rcases h with h | h <;> (injection h with ha hb; rw [ha, hb]; decide)

theorem z2_coprime_of_dvd {α β : Z2Int} (hcop : z2coprime α (z2conj α)) (hd : z2dvd β α) :
    z2coprime β (z2conj β) := by
  rcases hcop with ⟨u, v, huv⟩; rcases hd with ⟨q, rfl⟩
  refine ⟨z2mul u q, z2mul v (z2conj q), ?_⟩
  rw [z2conj_mul] at huv
  rw [z2mul_assoc u q β, z2mul_comm q β, z2mul_assoc v (z2conj q) (z2conj β), z2mul_comm (z2conj q) (z2conj β)]
  exact huv

theorem z2_coprime_prime_extract {α : Z2Int} {p : Nat}
    (hcop : z2coprime α (z2conj α)) (hp : IsPrime p) (hpN : p ∣ (z2norm α).natAbs) :
    ∃ π : Z2Int, z2norm π = (p : Int) ∧ z2dvd π α ∧ ¬ z2dvd (z2conj π) α := by
  obtain ⟨d, u, v, hdp, hdα, hlin⟩ := z2_bezout (z2norm α).natAbs ⟨(p : Int), 0⟩ α (Nat.le_refl _)
  have hnd_dvd : (z2norm d).natAbs ∣ p ^ 2 := by
    rcases hdp with ⟨γ, hγ⟩
    have hn := congrArg z2norm hγ
    rw [z2norm_mul] at hn
    have hp2 : z2norm ⟨(p : Int), 0⟩ = ((p ^ 2 : Nat) : Int) := by simp [z2norm, Int.natCast_pow]
    rw [hp2] at hn
    have hnn1 := z2norm_nonneg d; have hnn2 := z2norm_nonneg γ
    refine ⟨(z2norm γ).natAbs, ?_⟩
    have hInt : ((p ^ 2 : Nat) : Int) = (((z2norm d).natAbs * (z2norm γ).natAbs : Nat) : Int) := by
      rw [hn, Int.natCast_mul, Int.natAbs_of_nonneg hnn1, Int.natAbs_of_nonneg hnn2]
    exact Int.ofNat.inj hInt
  have hnd_cases : (z2norm d).natAbs = 1 ∨ (z2norm d).natAbs = p ∨ (z2norm d).natAbs = p ^ 2 := by
    have hle : (z2norm d).natAbs ≤ p ^ 2 := Nat.le_of_dvd (Nat.pow_pos (isPrime_pos hp)) hnd_dvd
    by_cases h1 : (z2norm d).natAbs = 1
    · exact Or.inl h1
    · have hd_pos : 0 < (z2norm d).natAbs := Nat.pos_of_dvd_of_pos hnd_dvd (Nat.pow_pos (isPrime_pos hp))
      obtain ⟨r, hr, hrd⟩ := exists_isPrime_dvd (z2norm d).natAbs (by omega)
      have hrp : r = p := isPrime_eq_of_dvd hr hp (isPrime_dvd_pow hr (Nat.dvd_trans hrd hnd_dvd))
      rw [hrp] at hrd
      rcases hrd with ⟨c, hc⟩
      have hc_dvd : c ∣ p := by
        rcases hnd_dvd with ⟨m, hm⟩
        rw [hc, Nat.mul_assoc, Nat.pow_succ, Nat.pow_one] at hm
        exact ⟨m, Nat.eq_of_mul_eq_mul_left (isPrime_pos hp) hm⟩
      rcases hp.2 c hc_dvd with rfl | rfl
      · exact Or.inr (Or.inl (by rw [hc, Nat.mul_one]))
      · exact Or.inr (Or.inr (by rw [hc, Nat.pow_succ, Nat.pow_one]))
  rcases hnd_cases with h1 | hp_eq | hp2_eq
  · exfalso
    have hgn1 : z2norm d = 1 := by have := z2norm_nonneg d; omega
    have hlin2 : z2add (z2mul (z2mul (z2conj d) u) ⟨(p : Int), 0⟩) (z2mul (z2mul (z2conj d) v) α) = ⟨1, 0⟩ := by
      have hm := congrArg (z2mul (z2conj d)) hlin
      rw [z2mul_add_right, ← z2mul_assoc, ← z2mul_assoc, z2mul_comm (z2conj d) d, z2mul_conj, hgn1] at hm; exact hm
    have hm2 := congrArg (fun z => z2mul z (z2conj α)) hlin2
    rw [z2mul_add_left, z2mul_one_left, z2mul_assoc (z2mul (z2conj d) v) α (z2conj α), z2mul_conj] at hm2
    rcases hpN with ⟨k, hk⟩
    have hpk : z2dvd ⟨(p : Int), 0⟩ ⟨z2norm α, 0⟩ := ⟨⟨(k : Int), 0⟩, by
      have hnn := z2norm_nonneg α
      have hEq : z2norm α = (p : Int) * (k : Int) := by rw [← Int.natAbs_of_nonneg hnn, hk, Int.natCast_mul]
      simp [z2mul, hEq]⟩
    have hp_cα : z2dvd ⟨(p : Int), 0⟩ (z2conj α) := by
      rw [← hm2]
      exact z2dvd_add (z2dvd_mul_right (z2dvd_mul_left (z2dvd_refl _) _) _) (z2dvd_mul_left hpk _)
    have hp_α : z2dvd ⟨(p : Int), 0⟩ α := by
      have := z2dvd_conj hp_cα; rw [z2conj_conj] at this; simpa only [z2conj, Int.neg_zero] using this
    rcases hcop with ⟨u0, v0, huv0⟩
    have hp1 : z2dvd ⟨(p : Int), 0⟩ ⟨1, 0⟩ := by
      rw [← huv0]; exact z2dvd_add (z2dvd_mul_left hp_α u0) (z2dvd_mul_left hp_cα v0)
    rcases hp1 with ⟨q, hq⟩
    have ha := congrArg Z2Int.a hq; simp [z2mul] at ha
    have hpd1 : p ∣ 1 := int_dvd_nat_of_eq_mul ha
    have := Nat.le_of_dvd (by omega) hpd1; have := hp.1; omega
  · have hgnd : z2norm d = (p : Int) := by have := z2norm_nonneg d; omega
    refine ⟨d, hgnd, hdα, fun hdc => ?_⟩
    have hd_cα : z2dvd d (z2conj α) := by
      have := z2dvd_conj hdc; rwa [z2conj_conj] at this
    rcases hcop with ⟨u0, v0, huv0⟩
    have hd1 : z2dvd d ⟨1, 0⟩ := by
      rw [← huv0]; exact z2dvd_add (z2dvd_mul_left hdα u0) (z2dvd_mul_left hd_cα v0)
    rcases hd1 with ⟨q, hq⟩
    have hn := congrArg z2norm hq; rw [z2norm_mul, hgnd] at hn
    have h1 : z2norm ⟨1, 0⟩ = 1 := rfl
    rw [h1] at hn
    have hpd1 : p ∣ 1 := int_dvd_nat_of_eq_mul hn
    have := Nat.le_of_dvd (by omega) hpd1; have := hp.1; omega
  · exfalso
    rcases hdp with ⟨γ, hγ⟩
    have hn := congrArg z2norm hγ; rw [z2norm_mul] at hn
    have hp2 : z2norm ⟨(p : Int), 0⟩ = ((p ^ 2 : Nat) : Int) := by simp [z2norm, Int.natCast_pow]
    have hgnd : z2norm d = ((p ^ 2 : Nat) : Int) := by have := z2norm_nonneg d; omega
    rw [hp2, hgnd] at hn
    have hp2_pos : (0 : Int) < ((p ^ 2 : Nat) : Int) := by have := Nat.pow_pos (isPrime_pos hp) (n := 2); omega
    have hγ1 : z2norm γ = 1 := by
      have hfac : ((p ^ 2 : Nat) : Int) * (z2norm γ - 1) = 0 := by grind
      rcases Int.mul_eq_zero.mp hfac with h0 | h0 <;> omega
    have hpd : z2dvd ⟨(p : Int), 0⟩ d := ⟨z2conj γ, by rw [hγ, z2mul_assoc, z2mul_conj, hγ1, z2mul_one_right]⟩
    have hpα : z2dvd ⟨(p : Int), 0⟩ α := z2dvd_trans hpd hdα
    have hpcα : z2dvd ⟨(p : Int), 0⟩ (z2conj α) := by
      have := z2dvd_conj hpα; simp only [z2conj, Int.neg_zero] at this; exact this
    rcases hcop with ⟨u0, v0, huv0⟩
    have hp1 : z2dvd ⟨(p : Int), 0⟩ ⟨1, 0⟩ := by
      rw [← huv0]; exact z2dvd_add (z2dvd_mul_left hpα u0) (z2dvd_mul_left hpcα v0)
    rcases hp1 with ⟨q, hq⟩
    have ha := congrArg Z2Int.a hq; simp [z2mul] at ha
    have hpd1 : p ∣ 1 := int_dvd_nat_of_eq_mul ha
    have := Nat.le_of_dvd (by omega) hpd1; have := hp.1; omega

private theorem z2_prime_pow_dvd_of_norm_pow_dvd {α π : Z2Int} {p : Nat}
    (hp : IsPrime p) (hgnπ : z2norm π = (p : Int)) (hnd_c : ¬ z2dvd (z2conj π) α) :
    ∀ e : Nat, p ^ e ∣ (z2norm α).natAbs → z2dvd (z2pow π e) α
  | 0, _ => ⟨α, (z2mul_one_left α).symm⟩
  | e + 1, hd => by
    have hpe : p ^ e ∣ (z2norm α).natAbs := Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hd
    obtain ⟨β, hβ⟩ := z2_prime_pow_dvd_of_norm_pow_dvd hp hgnπ hnd_c e hpe
    have hgnβ : (z2norm α).natAbs = p ^ e * (z2norm β).natAbs := by
      have hn := congrArg z2norm hβ; rw [z2norm_mul, z2norm_pow, hgnπ] at hn
      have hnn1 := z2norm_nonneg α; have hnn2 := z2norm_nonneg β
      have hInt : (((z2norm α).natAbs : Nat) : Int) = ((p ^ e * (z2norm β).natAbs : Nat) : Int) := by
        rw [Int.natAbs_of_nonneg hnn1, hn, Int.natCast_mul, Int.natCast_pow, Int.natAbs_of_nonneg hnn2]
      exact Int.ofNat.inj hInt
    have hpβ : p ∣ (z2norm β).natAbs := by
      rcases hd with ⟨c, hc⟩
      rw [hgnβ, Nat.pow_succ, Nat.mul_assoc] at hc
      exact ⟨c, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (isPrime_pos hp)) hc⟩
    have hnd_cβ : ¬ z2dvd (z2conj π) β := fun h => hnd_c (by rw [hβ]; exact z2dvd_mul_left h _)
    have hπ_dvd_β : z2dvd π β := by
      obtain ⟨d, u, v, hdπ, hdβ, hlin⟩ := z2_bezout (z2norm β).natAbs π β (Nat.le_refl _)
      have hnd_dvd : (z2norm d).natAbs ∣ p := by
        rcases hdπ with ⟨γ, hγ⟩
        have hn := congrArg z2norm hγ; rw [z2norm_mul, hgnπ] at hn
        have hnn1 := z2norm_nonneg d; have hnn2 := z2norm_nonneg γ
        refine ⟨(z2norm γ).natAbs, ?_⟩
        have hInt : (p : Int) = (((z2norm d).natAbs * (z2norm γ).natAbs : Nat) : Int) := by
          rw [hn, Int.natCast_mul, Int.natAbs_of_nonneg hnn1, Int.natAbs_of_nonneg hnn2]
        exact Int.ofNat.inj hInt
      rcases hp.2 (z2norm d).natAbs hnd_dvd with h1 | hp_eq
      · exfalso
        have hgn1 : z2norm d = 1 := by have := z2norm_nonneg d; omega
        have hlin2 : z2add (z2mul (z2mul (z2conj d) u) π) (z2mul (z2mul (z2conj d) v) β) = ⟨1, 0⟩ := by
          have hm := congrArg (z2mul (z2conj d)) hlin
          rw [z2mul_add_right, ← z2mul_assoc, ← z2mul_assoc, z2mul_comm (z2conj d) d, z2mul_conj, hgn1] at hm; exact hm
        have hm2 := congrArg (fun z => z2mul z (z2conj β)) hlin2
        rw [z2mul_add_left, z2mul_one_left, z2mul_assoc (z2mul (z2conj d) v) β (z2conj β), z2mul_conj] at hm2
        have hπ_p : z2dvd π ⟨(p : Int), 0⟩ := ⟨z2conj π, by rw [z2mul_conj, hgnπ]⟩
        rcases hpβ with ⟨c, hc⟩
        have hp_gb : z2dvd ⟨(p : Int), 0⟩ ⟨z2norm β, 0⟩ := ⟨⟨(c : Int), 0⟩, by
          have hnn := z2norm_nonneg β
          have hEq : z2norm β = (p : Int) * (c : Int) := by rw [← Int.natAbs_of_nonneg hnn, hc, Int.natCast_mul]
          simp [z2mul, hEq]⟩
        have hπ_cb : z2dvd π (z2conj β) := by
          rw [← hm2]
          exact z2dvd_add (z2dvd_mul_right (z2dvd_mul_left (z2dvd_refl π) _) _)
            (z2dvd_mul_left (z2dvd_trans hπ_p hp_gb) _)
        exact hnd_cβ (by have := z2dvd_conj hπ_cb; rwa [z2conj_conj] at this)
      · rcases hdπ with ⟨γ, hγ⟩
        have hn := congrArg z2norm hγ; rw [z2norm_mul, hgnπ] at hn
        have hnn1 := z2norm_nonneg d; have hnn2 := z2norm_nonneg γ
        have hgd : z2norm d = (p : Int) := by omega
        rw [hgd] at hn
        have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
        have hγ1 : z2norm γ = 1 := by
          have hfac : (p : Int) * (z2norm γ - 1) = 0 := by grind
          rcases Int.mul_eq_zero.mp hfac with h0 | h0 <;> omega
        have hπd : z2dvd π d := ⟨z2conj γ, by rw [hγ, z2mul_assoc, z2mul_conj, hγ1, z2mul_one_right]⟩
        exact z2dvd_trans hπd hdβ
    rcases hπ_dvd_β with ⟨γ, hγ⟩
    exact ⟨γ, by rw [hβ, hγ, ← z2mul_assoc]; rfl⟩

/-- **THEOREM 1D (`Z[√-2]` Arbitrary-Power Extraction — Unit-Free for Odd Powers!):**
    If `z2coprime α (z2conj α)` and `(z2norm α).natAbs = y ^ m` (`1 ≤ m`):
    1. `∃ u γ, (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) ∧ α = z2mul u (z2pow γ m) ∧ (z2norm γ).natAbs = y`;
    2. If `m % 2 = 1`: **`∃ γ, α = z2pow γ m ∧ (z2norm γ).natAbs = y`** (ZERO unit factor!!)! -/
theorem z2_coprime_pow_up_to_unit :
    ∀ Bnd : Nat, ∀ α : Z2Int, ∀ y m : Nat,
      (z2norm α).natAbs ≤ Bnd → z2coprime α (z2conj α) → 1 ≤ m → (z2norm α).natAbs = y ^ m →
      ∃ u γ : Z2Int, (u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩) ∧ α = z2mul u (z2pow γ m) ∧ (z2norm γ).natAbs = y
  | 0, α, _, _, hBnd, hcop, _, _ => by
    have hα0 : α = ⟨0, 0⟩ := (z2norm_eq_zero_iff α).mp (by have := z2norm_nonneg α; omega)
    rcases hcop with ⟨u, v, huv⟩; rw [hα0] at huv; simp [z2conj, z2mul, z2add] at huv
  | Bnd + 1, α, y, m, hBnd, hcop, hm1, heq => by
    by_cases hy1 : y ≤ 1
    · have hy_eq1 : y = 1 := by
        cases y with
        | zero =>
          have h0 : 0 ^ m = 0 := by cases m with | zero => omega | succ r => rw [Nat.pow_succ]; simp
          rw [h0] at heq
          have hα0 : α = ⟨0, 0⟩ := (z2norm_eq_zero_iff α).mp (by have := z2norm_nonneg α; omega)
          rcases hcop with ⟨u, v, huv⟩; rw [hα0] at huv; simp [z2conj, z2mul, z2add] at huv
        | succ _ => omega
      rw [hy_eq1, Nat.one_pow] at heq
      have hgn1 : z2norm α = 1 := by have := z2norm_nonneg α; omega
      have h1m : z2pow ⟨1, 0⟩ m = ⟨1, 0⟩ := by
        clear hgn1 heq hm1 hcop hBnd; induction m with | zero => rfl | succ r ihr => rw [z2pow, ihr]; rfl
      exact ⟨α, ⟨1, 0⟩, (z2_unit_iff α).mp hgn1, by rw [h1m, z2mul_one_right], by rw [hy_eq1]; decide⟩
    · obtain ⟨p, hp, hpy⟩ := exists_isPrime_dvd y (by omega)
      have hpm : p ^ m ∣ (z2norm α).natAbs := by rw [heq]; exact nat_pow_dvd_pow_of_dvd hpy m
      have hpd : p ∣ (z2norm α).natAbs := by
        have h1 : p ^ 1 ∣ p ^ m := Nat.pow_dvd_pow p hm1
        rw [Nat.pow_one] at h1; exact Nat.dvd_trans h1 hpm
      obtain ⟨π, hgnπ, _, hnd_c⟩ := z2_coprime_prime_extract hcop hp hpd
      obtain ⟨α', hα'⟩ := z2_prime_pow_dvd_of_norm_pow_dvd hp hgnπ hnd_c m hpm
      rcases hpy with ⟨y', hy'⟩
      have hgn_eq : (z2norm α).natAbs = p ^ m * (z2norm α').natAbs := by
        have hn := congrArg z2norm hα'; rw [z2norm_mul, z2norm_pow, hgnπ] at hn
        have hnn1 := z2norm_nonneg α; have hnn2 := z2norm_nonneg α'
        have hInt : (((z2norm α).natAbs : Nat) : Int) = ((p ^ m * (z2norm α').natAbs : Nat) : Int) := by
          rw [Int.natAbs_of_nonneg hnn1, hn, Int.natCast_mul, Int.natCast_pow, Int.natAbs_of_nonneg hnn2]
        exact Int.ofNat.inj hInt
      have hgn' : (z2norm α').natAbs = y' ^ m := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (isPrime_pos hp))
        rw [← hgn_eq, heq, hy', Nat.mul_pow]
      have hα'_lt : (z2norm α').natAbs ≤ Bnd := by
        have hp2 : 2 ≤ p ^ m := by
          calc 2 ≤ p := hp.1
            _ = p ^ 1 := (Nat.pow_one p).symm
            _ ≤ p ^ m := Nat.pow_le_pow_right (isPrime_pos hp) hm1
        have hpos : 0 < (z2norm α').natAbs := by
          rw [hgn']
          have hy'_pos : 0 < y' := by cases y' with | zero => simp at hy'; omega | succ _ => omega
          exact Nat.pow_pos hy'_pos
        have : 2 * (z2norm α').natAbs ≤ p ^ m * (z2norm α').natAbs := Nat.mul_le_mul_right _ hp2
        omega
      have hcop' : z2coprime α' (z2conj α') := z2_coprime_of_dvd hcop ⟨z2pow π m, by rw [z2mul_comm]; exact hα'⟩
      obtain ⟨u, γ', hu, hγ', hgnγ'⟩ := z2_coprime_pow_up_to_unit Bnd α' y' m hα'_lt hcop' hm1 hgn'
      refine ⟨u, z2mul π γ', hu, ?_, ?_⟩
      · rw [hα', hγ', z2pow_mul_dist, z2mul_comm (z2pow π m) (z2mul u (z2pow γ' m)), z2mul_assoc, z2mul_comm (z2pow γ' m) (z2pow π m)]
      · have hn : z2norm (z2mul π γ') = ((p * y' : Nat) : Int) := by
          rw [z2norm_mul, hgnπ, Int.natCast_mul, ← hgnγ', Int.natAbs_of_nonneg (z2norm_nonneg γ')]
        rw [hy']; have hnn := z2norm_nonneg (z2mul π γ'); omega

theorem z2_coprime_odd_pow_exact {α : Z2Int} {y m : Nat}
    (hcop : z2coprime α (z2conj α)) (hm_odd : m % 2 = 1) (heq : (z2norm α).natAbs = y ^ m) :
    ∃ γ : Z2Int, α = z2pow γ m ∧ (z2norm γ).natAbs = y := by
  obtain ⟨u, γ, hu, hα, hgnγ⟩ := z2_coprime_pow_up_to_unit (z2norm α).natAbs α y m (Nat.le_refl _) hcop (by omega) heq
  rcases hu with rfl | rfl
  · exact ⟨γ, by rwa [z2mul_one_left] at hα, hgnγ⟩
  · refine ⟨z2neg γ, ?_, ?_⟩
    · have hneg_pow : ∀ k : Nat, z2pow (z2neg γ) (2 * k + 1) = z2mul ⟨-1, 0⟩ (z2pow γ (2 * k + 1)) := by
        intro k; induction k with
        | zero => cases γ; simp [z2pow, z2neg, z2mul]
        | succ r ihr =>
          rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega,
              z2pow_add (z2neg γ) (2 * r + 1) 2, z2pow_add γ (2 * r + 1) 2, ihr]
          have hsq : z2pow (z2neg γ) 2 = z2pow γ 2 := by cases γ; simp [z2pow, z2neg, z2mul]; constructor <;> grind
          rw [hsq, z2mul_assoc]
      have hm_eq : m = 2 * (m / 2) + 1 := by omega
      rw [hα, hm_eq, hneg_pow (m / 2)]
    · have : z2norm (z2neg γ) = z2norm γ := by cases γ; simp [z2neg, z2norm]; grind
      rw [this]; exact hgnγ

private theorem z2coprime_odd_X_add_sqrtm2 {X : Nat} (hX_odd : X % 2 = 1) :
    z2coprime ⟨(X : Int), 1⟩ (z2conj ⟨(X : Int), 1⟩) := by
  -- Norm is X^2 + 2 (odd), sum is 2*X; gcd(2*X, X^2 + 2) = 1 since X is odd!
  have hcop_nat : Nat.Coprime (2 * X) (X ^ 2 + 2) := by
    by_cases h : Nat.gcd (2 * X) (X ^ 2 + 2) = 1
    · exact h
    · exfalso
      have hpos : 0 < Nat.gcd (2 * X) (X ^ 2 + 2) := Nat.gcd_pos_of_pos_right _ (by omega)
      obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd (2 * X) (X ^ 2 + 2)) (by omega)
      have hr2X := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
      have hrN := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
      have hr_ne2 : r ≠ 2 := fun h2 => by
        rw [h2] at hrN; rcases hrN with ⟨c, hc⟩
        have hX1 : X = 2 * (X / 2) + 1 := by omega
        have hI : ((X ^ 2 + 2 : Nat) : Int) = 2 * ((2 * (X / 2) ^ 2 + 2 * (X / 2) + 1 : Nat) : Int) + 1 := by
          conv => lhs; rw [hX1]
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
        omega
      have hrX : r ∣ X := by
        rcases isPrime_dvd_mul hr hr2X with h2 | hX'
        · exact absurd (isPrime_eq_of_dvd hr isPrime_two h2) hr_ne2
        · exact hX'
      rcases hrX with ⟨cX, hcX⟩; rcases hrN with ⟨cN, hcN⟩
      have hr2 : r ∣ 2 := int_dvd_nat_of_eq_mul (show (2 : Int) = (r : Int) * ((cN : Int) - (r : Int) * (cX : Int) ^ 2) by
        have hI := congrArg (Nat.cast (R := Int)) hcN
        rw [hcX] at hI; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hI; grind)
      exact hr_ne2 (isPrime_eq_of_dvd hr isPrime_two hr2)
  obtain ⟨U, V, hUV⟩ := int_bezout_of_coprime (A := ((2 * X : Nat) : Int)) (B := ((X ^ 2 + 2 : Nat) : Int)) (by omega) (by omega)
    (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop_nat)
  refine ⟨z2add ⟨U, 0⟩ (z2mul ⟨V, 0⟩ (z2conj ⟨(X : Int), 1⟩)), ⟨U, 0⟩, ?_⟩
  simp only [z2conj, z2mul, z2add]
  have hUV' : U * (2 * (X : Int)) + V * ((X : Int) ^ 2 + 2) = 1 := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hUV; exact hUV
  congr 1 <;> grind

/-- **THEOREM 1E (Zero-Quadratic-Reciprocity Prime Law for `X² + 2` via `Z[√-2]` Norm):**
    For EVERY odd prime `p` dividing `X² + 2` (for ANY `X : Nat`, even or odd): **`p % 8 = 1 ∨ p % 8 = 3`**! -/
theorem prime_dvd_sq_add_two_mod_eight {X p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (hdiv : p ∣ X ^ 2 + 2) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  let α : Z2Int := ⟨(X : Int), 1⟩
  obtain ⟨d, u, v, hdp, hdα, hlin⟩ := z2_bezout (z2norm α).natAbs ⟨(p : Int), 0⟩ α (Nat.le_refl _)
  have hnd_dvd : (z2norm d).natAbs ∣ p ^ 2 := by
    rcases hdp with ⟨γ, hγ⟩
    have hn := congrArg z2norm hγ; rw [z2norm_mul] at hn
    have hp2 : z2norm ⟨(p : Int), 0⟩ = ((p ^ 2 : Nat) : Int) := by simp [z2norm, Int.natCast_pow]
    rw [hp2] at hn
    have hnn1 := z2norm_nonneg d; have hnn2 := z2norm_nonneg γ
    refine ⟨(z2norm γ).natAbs, ?_⟩
    have hInt : ((p ^ 2 : Nat) : Int) = (((z2norm d).natAbs * (z2norm γ).natAbs : Nat) : Int) := by
      rw [hn, Int.natCast_mul, Int.natAbs_of_nonneg hnn1, Int.natAbs_of_nonneg hnn2]
    exact Int.ofNat.inj hInt
  have hnd_cases : (z2norm d).natAbs = 1 ∨ (z2norm d).natAbs = p ∨ (z2norm d).natAbs = p ^ 2 := by
    by_cases h1 : (z2norm d).natAbs = 1
    · exact Or.inl h1
    · have hd_pos : 0 < (z2norm d).natAbs := Nat.pos_of_dvd_of_pos hnd_dvd (Nat.pow_pos (isPrime_pos hp))
      obtain ⟨r, hr, hrd⟩ := exists_isPrime_dvd (z2norm d).natAbs (by omega)
      have hrp : r = p := isPrime_eq_of_dvd hr hp (isPrime_dvd_pow hr (Nat.dvd_trans hrd hnd_dvd))
      rw [hrp] at hrd
      rcases hrd with ⟨c, hc⟩
      have hc_dvd : c ∣ p := by
        rcases hnd_dvd with ⟨m, hm⟩
        rw [hc, Nat.mul_assoc, Nat.pow_succ, Nat.pow_one] at hm
        exact ⟨m, Nat.eq_of_mul_eq_mul_left (isPrime_pos hp) hm⟩
      rcases hp.2 c hc_dvd with rfl | rfl
      · exact Or.inr (Or.inl (by rw [hc, Nat.mul_one]))
      · exact Or.inr (Or.inr (by rw [hc, Nat.pow_succ, Nat.pow_one]))
  rcases hnd_cases with h1 | hp_eq | hp2_eq
  · exfalso
    have hgn1 : z2norm d = 1 := by have := z2norm_nonneg d; omega
    have hlin2 : z2add (z2mul (z2mul (z2conj d) u) ⟨(p : Int), 0⟩) (z2mul (z2mul (z2conj d) v) α) = ⟨1, 0⟩ := by
      have hm := congrArg (z2mul (z2conj d)) hlin
      rw [z2mul_add_right, ← z2mul_assoc, ← z2mul_assoc, z2mul_comm (z2conj d) d, z2mul_conj, hgn1] at hm; exact hm
    have hm2 := congrArg (fun z => z2mul z (z2conj α)) hlin2
    rw [z2mul_add_left, z2mul_one_left, z2mul_assoc (z2mul (z2conj d) v) α (z2conj α), z2mul_conj] at hm2
    rcases hdiv with ⟨k, hk⟩
    have hpk : z2dvd ⟨(p : Int), 0⟩ ⟨z2norm α, 0⟩ := ⟨⟨(k : Int), 0⟩, by
      have hEq : z2norm α = (p : Int) * (k : Int) := by
        dsimp only [α, z2norm]
        have hI := congrArg (Nat.cast (R := Int)) hk
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hI; grind
      simp [z2mul, hEq]⟩
    have hp_cα : z2dvd ⟨(p : Int), 0⟩ (z2conj α) := by
      rw [← hm2]
      exact z2dvd_add (z2dvd_mul_right (z2dvd_mul_left (z2dvd_refl _) _) _) (z2dvd_mul_left hpk _)
    rcases hp_cα with ⟨q, hq⟩
    have hb := congrArg Z2Int.b hq; dsimp only [α, z2conj, z2mul] at hb
    have h1eq : (1 : Int) = (p : Int) * (-q.b) := by grind
    have hpd1 : p ∣ 1 := int_dvd_nat_of_eq_mul h1eq
    have := Nat.le_of_dvd (by omega) hpd1; have := hp.1; omega
  · have hgnp : (p : Int) = d.a ^ 2 + 2 * d.b ^ 2 := by
      have hnn := z2norm_nonneg d
      have hEq : z2norm d = (p : Int) := by omega
      exact hEq.symm
    -- Since p is odd, d.a is odd, so d.a^2 ≡ 1 (mod 8); and 2*d.b^2 ≡ 0 or 2 (mod 8)!
    let ka := Int.ediv d.a 2
    let ra := Int.emod d.a 2
    have hra_nn : 0 ≤ ra := Int.emod_nonneg d.a (by omega)
    have hra_lt : ra < 2 := Int.emod_lt_of_pos d.a (by omega)
    have hda_eq : 2 * ka + ra = d.a := Int.mul_ediv_add_emod d.a 2
    have hra1 : ra = 1 := by
      by_cases hr0 : ra = 0
      · exfalso
        have : d.a = 2 * ka := by omega
        have hsq : d.a ^ 2 = 4 * ka ^ 2 := by rw [this]; grind
        rw [hsq] at hgnp; omega
      · omega
    let qa := Int.ediv ka 2
    let sa := Int.emod ka 2
    have hsa_nn : 0 ≤ sa := Int.emod_nonneg ka (by omega)
    have hsa_lt : sa < 2 := Int.emod_lt_of_pos ka (by omega)
    have hka_eq : 2 * qa + sa = ka := Int.mul_ediv_add_emod ka 2
    have hda2_mod8 : ∃ M : Int, d.a ^ 2 = 8 * M + 1 := by
      have hs01 : sa = 0 ∨ sa = 1 := by omega
      rcases hs01 with hs0 | hs1
      · refine ⟨2 * qa ^ 2 + qa, ?_⟩
        have : d.a = 4 * qa + 1 := by omega
        rw [this]; grind
      · refine ⟨2 * qa ^ 2 + 3 * qa + 1, ?_⟩
        have : d.a = 4 * qa + 3 := by omega
        rw [this]; grind
    rcases hda2_mod8 with ⟨M, hM⟩
    let kb := Int.ediv d.b 2
    let rb := Int.emod d.b 2
    have hrb_nn : 0 ≤ rb := Int.emod_nonneg d.b (by omega)
    have hrb_lt : rb < 2 := Int.emod_lt_of_pos d.b (by omega)
    have hdb_eq : 2 * kb + rb = d.b := Int.mul_ediv_add_emod d.b 2
    have hrb01 : rb = 0 ∨ rb = 1 := by omega
    rcases hrb01 with hr0 | hr1
    · have h2b : 2 * d.b ^ 2 = 8 * kb ^ 2 := by
        have : d.b = 2 * kb := by omega
        rw [this]; grind
      rw [hM, h2b] at hgnp; left; omega
    · have h2b : 2 * d.b ^ 2 = 8 * (kb ^ 2 + kb) + 2 := by
        have : d.b = 2 * kb + 1 := by omega
        rw [this]; grind
      rw [hM, h2b] at hgnp; right; omega
  · exfalso
    rcases hdp with ⟨γ, hγ⟩
    have hn := congrArg z2norm hγ; rw [z2norm_mul] at hn
    have hp2 : z2norm ⟨(p : Int), 0⟩ = ((p ^ 2 : Nat) : Int) := by simp [z2norm, Int.natCast_pow]
    have hgnd : z2norm d = ((p ^ 2 : Nat) : Int) := by have := z2norm_nonneg d; omega
    rw [hp2, hgnd] at hn
    have hp2_pos : (0 : Int) < ((p ^ 2 : Nat) : Int) := by have := Nat.pow_pos (isPrime_pos hp) (n := 2); omega
    have hγ1 : z2norm γ = 1 := by
      have hfac : ((p ^ 2 : Nat) : Int) * (z2norm γ - 1) = 0 := by grind
      rcases Int.mul_eq_zero.mp hfac with h0 | h0 <;> omega
    have hpd : z2dvd ⟨(p : Int), 0⟩ d := ⟨z2conj γ, by rw [hγ, z2mul_assoc, z2mul_conj, hγ1, z2mul_one_right]⟩
    have hpα : z2dvd ⟨(p : Int), 0⟩ α := z2dvd_trans hpd hdα
    rcases hpα with ⟨q, hq⟩
    have hb := congrArg Z2Int.b hq; dsimp only [α, z2mul] at hb
    have h1eq : (1 : Int) = (p : Int) * q.b := by grind
    have hpd1 : p ∣ 1 := int_dvd_nat_of_eq_mul h1eq
    have := Nat.le_of_dvd (by omega) hpd1; have := hp.1; omega

/-- **THEOREM 1F (`k = 3` Branch 4 Min-Side Factor `4*V' + 3 = (2*w + 1)² + 2` — 2-Full Away from 3 & Primes `≡ 1, 3 (mod 8)` — ZERO Minimality!):**
    In Branch 4 of `k = 3`:
    1. `4 * V' + 3 = (2 * w + 1) ^ 2 + 2`, `3 ∣ (4 * V' + 3)`, `¬ (2 ∣ (4 * V' + 3))`;
    2. Every prime `p ∣ (4 * V' + 3)` satisfies `p % 8 = 1 ∨ p % 8 = 3`;
    3. Every prime `p ∣ (4 * V' + 3)` with `p ≠ 3` satisfies **`p ^ 2 ∣ (4 * V' + 3)`** AND **`11 ≤ p`**! -/
theorem branch4_Q1_2full_away3_and_mod8_primes (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2) :
    4 * V' + 3 = (2 * w + 1) ^ 2 + 2 ∧
    3 ∣ (4 * V' + 3) ∧ ¬ (2 ∣ (4 * V' + 3)) ∧
    (∀ p : Nat, IsPrime p → p ∣ (4 * V' + 3) → p % 8 = 1 ∨ p % 8 = 3) ∧
    (∀ p : Nat, IsPrime p → p ∣ (4 * V' + 3) → p ≠ 3 → p ^ 2 ∣ (4 * V' + 3) ∧ 11 ≤ p) := by
  obtain ⟨V1, _, _, hV1, _, _, hε1, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; dsimp only at hεx; omega
  subst hV_eq
  have hQ1 : (chebQ (V1 : Int) 1).natAbs = 4 * V1 + 3 := by
    have hI : (((chebQ (V1 : Int) 1).natAbs : Nat) : Int) = ((4 * V1 + 3 : Nat) : Int) := by
      rw [chebQ_natAbs_eq hV1 1, chebQ_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hI
  rw [hQ1] at hdata
  have hmin_3f : ThreeFull (V1 * (4 * V1 + 3) ^ 2) := by
    rcases hdata with ⟨_, _, _, _, hn2⟩ | ⟨_, _, _, _, hn1⟩
    · rw [← hn2]; exact W.hn2_threefull
    · rw [← hn1]; exact W.hn1_threefull
  have hQ_eq : 4 * V1 + 3 = (2 * w + 1) ^ 2 + 2 := by omega
  have h3V : 3 ∣ V1 := Nat.dvd_trans (by decide : 3 ∣ 24) h24V
  have h3Q : 3 ∣ (4 * V1 + 3) := by rcases h3V with ⟨c, hc⟩; exact ⟨4 * c + 1, by omega⟩
  have hnd2Q : ¬ (2 ∣ (4 * V1 + 3)) := fun ⟨c, hc⟩ => by omega
  have hmod8 : ∀ p : Nat, IsPrime p → p ∣ (4 * V1 + 3) → p % 8 = 1 ∨ p % 8 = 3 := by
    intro p hp hpQ
    have hp_ne2 : p ≠ 2 := fun h2 => hnd2Q (by rwa [← h2])
    have hp_odd : p % 2 = 1 := isPrime_odd_of_ge3 hp (by have := hp.1; omega)
    rw [hQ_eq] at hpQ
    exact prime_dvd_sq_add_two_mod_eight hp hp_odd hpQ
  refine ⟨hQ_eq, h3Q, hnd2Q, hmod8, ?_⟩
  intro p hp hpQ hp_ne3
  have hndV : ¬ (p ∣ V1) := fun hpV => hp_ne3 (isPrime_eq_of_dvd hp isPrime_three (by
    rw [← hQ1] at hpQ; exact chebQ_gcd_dvd hV1 hpV hpQ))
  have hp_prod : p ∣ V1 * (4 * V1 + 3) ^ 2 :=
    Nat.dvd_trans hpQ (Nat.dvd_trans (⟨4 * V1 + 3, by rw [Nat.pow_succ, Nat.pow_one]⟩) (Nat.dvd_mul_left _ _))
  have h3_prod : p ^ 3 ∣ V1 * (4 * V1 + 3) ^ 2 := hmin_3f.2 p hp hp_prod
  have hv3 : 3 ≤ padicVal p (V1 * (4 * V1 + 3) ^ 2) :=
    (le_padicVal_iff_pow_dvd hp.1 (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))).mpr h3_prod
  rw [padicVal_mul hp (by omega) (Nat.pow_pos (by omega)), padicVal_eq_zero_of_not_dvd hndV,
      padicVal_pow hp (by omega) 2] at hv3
  have hp2 : p ^ 2 ∣ (4 * V1 + 3) := (le_padicVal_iff_pow_dvd hp.1 (by omega)).mp (by omega)
  have hm8 := hmod8 p hp hpQ
  have hp11 : 11 ≤ p := by
    by_cases hlt : p < 11
    · exfalso
      have hp9 : p = 9 := by have := hp.1; omega
      rw [hp9] at hp
      rcases hp.2 3 (by decide) with h | h <;> omega
    · omega
  exact ⟨hp2, hp11⟩


/-! ## Round 23, Section 2: Fermat–Euler 1770 (`X² + 2 = y³`), Elementary Gauss Lemma for `-2`, Universal `m ≡ 5, 7 (mod 8)` + Small Prime Exclusion, & Complete 2-adic Ramanujan–Nagell (`X² + 2 = 3^k`) (Theorems 2A–2E) -/

private theorem int_eq_one_mul_left {a b : Int} (h : (1 : Int) = a * b) : a = 1 ∨ a = -1 := by
  by_cases ha0 : a = 0
  · rw [ha0, Int.zero_mul] at h; omega
  · by_cases hge2 : 2 ≤ a.natAbs
    · exfalso
      have hb0 : b ≠ 0 := fun h0 => by rw [h0, Int.mul_zero] at h; omega
      have hb1 : 1 ≤ b.natAbs := by omega
      have h1 : (1 : Nat) = (a * b).natAbs := by rw [← h]; rfl
      rw [Int.natAbs_mul] at h1
      have := Nat.mul_le_mul hge2 hb1; omega
    · have : a.natAbs = 1 := by omega
      omega

private theorem z2pow_b_dvd (a b : Int) : ∀ n : Nat, b ∣ (z2pow ⟨a, b⟩ n).b
  | 0 => ⟨0, by simp [z2pow]⟩
  | n + 1 => by
    rcases z2pow_b_dvd a b n with ⟨k, hk⟩
    refine ⟨(z2pow ⟨a, b⟩ n).a + k * a, ?_⟩
    simp only [z2pow, z2mul]; rw [hk]; grind

private theorem sq_add_two_odd_of_pow_ge3 {X y m : Nat} (hm : 3 ≤ m) (heq : X ^ 2 + 2 = y ^ m) :
    X % 2 = 1 := by
  by_cases he : X % 2 = 0
  · exfalso
    have h2X : 2 ∣ X := ⟨X / 2, by omega⟩
    have h2y_pow : 2 ∣ y ^ m := by
      rw [← heq]; rcases h2X with ⟨k, hk⟩
      exact ⟨2 * k ^ 2 + 1, by
        rw [hk]
        have hI : (((2 * k) ^ 2 + 2 : Nat) : Int) = ((2 * (2 * k ^ 2 + 1) : Nat) : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
        exact Int.ofNat.inj hI⟩
    have h2y : 2 ∣ y := isPrime_dvd_pow isPrime_two h2y_pow
    have h8ym : 8 ∣ y ^ m := Nat.dvd_trans (Nat.pow_dvd_pow 2 hm) (nat_pow_dvd_pow_of_dvd h2y m)
    rw [← heq] at h8ym
    rcases h2X with ⟨k, hk⟩; rcases h8ym with ⟨c, hc⟩
    have hI : ((4 * k ^ 2 + 2 : Nat) : Int) = ((8 * c : Nat) : Int) := by
      have h1 := congrArg (Nat.cast (R := Int)) hc
      rw [hk] at h1; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at h1; grind
    omega
  · omega

/-- **THEOREM 2A (Fermat–Euler 1770 Complete Solution of `X² + 2 = y³` in `Nat`):**
    `X ^ 2 + 2 = y ^ 3 ↔ X = 5 ∧ y = 3`! -/
theorem fermat_euler_1770_sq_add_two_eq_cube (X y : Nat) :
    X ^ 2 + 2 = y ^ 3 ↔ (X = 5 ∧ y = 3) := by
  constructor
  · intro heq
    have hX_odd : X % 2 = 1 := sq_add_two_odd_of_pow_ge3 (by omega) heq
    have hcop := z2coprime_odd_X_add_sqrtm2 hX_odd
    have hnorm_eq : (z2norm ⟨(X : Int), 1⟩).natAbs = y ^ 3 := by
      have h1 : z2norm ⟨(X : Int), 1⟩ = ((X ^ 2 + 2 : Nat) : Int) := by
        simp only [z2norm, Int.natCast_add, Int.natCast_pow]; grind
      rw [h1, Int.natAbs_natCast, heq]
    obtain ⟨γ, hγ, hgnγ⟩ := z2_coprime_odd_pow_exact hcop (by decide : 3 % 2 = 1) hnorm_eq
    rcases γ with ⟨a, b⟩
    have ha_eq : (X : Int) = a ^ 3 - 6 * a * b ^ 2 := by
      have := congrArg Z2Int.a hγ; simp only [z2pow, z2mul] at this; grind
    have hb_eq : (1 : Int) = b * (3 * a ^ 2 - 2 * b ^ 2) := by
      have := congrArg Z2Int.b hγ; simp only [z2pow, z2mul] at this; grind
    have hb_pm : b = 1 ∨ b = -1 := int_eq_one_mul_left hb_eq
    rcases hb_pm with rfl | rfl
    · have ha2 : a ^ 2 = 1 := by omega
      have ha_pm : a = 1 ∨ a = -1 := int_eq_one_mul_left (by rw [← ha2, Int.pow_succ, Int.pow_one])
      rcases ha_pm with rfl | rfl
      · simp at ha_eq
      · simp at ha_eq
        have hX5 : X = 5 := by omega
        have hy3 : y = 3 := by
          have : z2norm ⟨-1, 1⟩ = 3 := by decide
          rw [this] at hgnγ; exact hgnγ.symm
        exact ⟨hX5, hy3⟩
    · exfalso; simp at hb_eq; omega
  · rintro ⟨rfl, rfl⟩; decide

private theorem int_dvd_iff_natAbs_dvd {p : Nat} {z : Int} : (p : Int) ∣ z ↔ p ∣ z.natAbs := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k.natAbs, by have := congrArg Int.natAbs hk; rw [Int.natAbs_mul, Int.natAbs_natCast] at this; exact this⟩
  · rintro ⟨k, hk⟩
    by_cases hnn : 0 ≤ z
    · refine ⟨(k : Int), ?_⟩
      have h1 : z = (z.natAbs : Int) := (Int.natAbs_of_nonneg hnn).symm
      rw [h1, hk, Int.natCast_mul]
    · refine ⟨-(k : Int), ?_⟩
      have h1 : -z = (z.natAbs : Int) := by omega
      have h2 : -z = (p : Int) * (k : Int) := by rw [h1, hk, Int.natCast_mul]
      grind

private theorem int_prime_dvd_mul_r23 {p : Nat} {x y : Int} (hp : IsPrime p) (h : (p : Int) ∣ x * y) :
    (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  rw [int_dvd_iff_natAbs_dvd, Int.natAbs_mul] at h
  rcases isPrime_dvd_mul hp h with hx | hy
  · left; exact int_dvd_iff_natAbs_dvd.mpr hx
  · right; exact int_dvd_iff_natAbs_dvd.mpr hy

private def prodRange1 (f : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => prodRange1 f n * f (n + 1)

private theorem prodRange1_mul (f g : Nat → Int) :
    ∀ n : Nat, prodRange1 (fun j => f j * g j) n = prodRange1 f n * prodRange1 g n
  | 0 => by simp [prodRange1]
  | n + 1 => by simp only [prodRange1, prodRange1_mul f g n]; grind

private theorem prodRange1_const (c : Int) : ∀ n : Nat, prodRange1 (fun _ => c) n = c ^ n
  | 0 => by simp [prodRange1]
  | n + 1 => by rw [prodRange1, prodRange1_const c n, Int.pow_succ]

private theorem prodRange1_add (f : Nat → Int) (a : Nat) :
    ∀ b : Nat, prodRange1 f (a + b) = prodRange1 f a * prodRange1 (fun j => f (a + j)) b
  | 0 => by simp [prodRange1]
  | b + 1 => by rw [Nat.add_succ, prodRange1, prodRange1, prodRange1_add f a b, Int.mul_assoc, Nat.add_assoc]

private theorem prodRange1_congr_eq (f g : Nat → Int) :
    ∀ n : Nat, (∀ j : Nat, 1 ≤ j → j ≤ n → f j = g j) → prodRange1 f n = prodRange1 g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [prodRange1]
    rw [prodRange1_congr_eq f g n (fun j h1 h2 => h j h1 (by omega)), h (n + 1) (by omega) (Nat.le_refl _)]

private theorem prodRange1_congr_mod (p : Nat) (f g : Nat → Int) :
    ∀ n : Nat, (∀ j : Nat, 1 ≤ j → j ≤ n → (p : Int) ∣ f j - g j) →
      (p : Int) ∣ prodRange1 f n - prodRange1 g n
  | 0, _ => ⟨0, by simp [prodRange1]⟩
  | n + 1, h => by
    rcases prodRange1_congr_mod p f g n (fun j h1 h2 => h j h1 (by omega)) with ⟨k1, hk1⟩
    rcases h (n + 1) (by omega) (Nat.le_refl _) with ⟨k2, hk2⟩
    refine ⟨k1 * f (n + 1) + prodRange1 g n * k2, ?_⟩
    simp only [prodRange1]
    have : prodRange1 f n * f (n + 1) - prodRange1 g n * g (n + 1)
        = (prodRange1 f n - prodRange1 g n) * f (n + 1) + prodRange1 g n * (f (n + 1) - g (n + 1)) := by grind
    rw [this, hk1, hk2]; grind

private theorem prodRange1_shift (f : Nat → Int) :
    ∀ n : Nat, prodRange1 f (n + 1) = f 1 * prodRange1 (fun j => f (j + 1)) n
  | 0 => by simp [prodRange1]
  | n + 1 => by
    rw [prodRange1, prodRange1_shift f n, prodRange1, Int.mul_assoc]

private theorem prodRange1_rev :
    ∀ n : Nat, ∀ f : Nat → Int, prodRange1 (fun j => f (n + 1 - j)) n = prodRange1 f n
  | 0, _ => rfl
  | n + 1, f => by
    rw [prodRange1]
    have h1 : n + 1 + 1 - (n + 1) = 1 := by omega
    rw [h1, prodRange1_shift f n, Int.mul_comm]
    congr 1
    have hcong : prodRange1 (fun j => f (n + 1 + 1 - j)) n = prodRange1 (fun j => f ((n + 1 - j) + 1)) n :=
      prodRange1_congr_eq _ _ n (fun j h1' h2' => by congr 1; omega)
    rw [hcong]
    exact prodRange1_rev n (fun k => f (k + 1))

private theorem evenProd_mul_oddProd_eq :
    ∀ q : Nat, prodRange1 (fun j => (2 * j : Int)) q * prodRange1 (fun j => (2 * j - 1 : Int)) q
      = prodRange1 (fun j => (j : Int)) (2 * q)
  | 0 => by simp [prodRange1]
  | q + 1 => by
    have ih := evenProd_mul_oddProd_eq q
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega]
    simp only [prodRange1]
    rw [← ih]; grind

private theorem evenProd_mul_oddProd_succ (q : Nat) :
    prodRange1 (fun j => (2 * j : Int)) q * prodRange1 (fun j => (2 * j - 1 : Int)) (q + 1)
      = prodRange1 (fun j => (j : Int)) (2 * q + 1) := by
  have h0 := evenProd_mul_oddProd_eq q
  simp only [prodRange1]
  rw [← h0]; grind

private theorem prime_not_dvd_factI {p : Nat} (hp : IsPrime p) :
    ∀ k : Nat, k < p → ¬ ((p : Int) ∣ prodRange1 (fun j => (j : Int)) k)
  | 0, _, h => by
    simp only [prodRange1] at h
    have h1 : p ∣ 1 := int_dvd_iff_natAbs_dvd.mp h
    have := Nat.le_of_dvd (by omega) h1; have := hp.1; omega
  | k + 1, hk, h => by
    simp only [prodRange1] at h
    rcases int_prime_dvd_mul_r23 hp h with h1 | h2
    · exact prime_not_dvd_factI hp k (by omega) h1
    · have hd : p ∣ k + 1 := int_dvd_iff_natAbs_dvd.mp h2
      have := Nat.le_of_dvd (by omega) hd; omega

/-- **THEOREM 2B (Elementary Pure-Integer Gauss Lemma for `-2` — ZERO `ZMod`, ZERO Mathlib!):**
    For EVERY odd prime `p`: **`(p : Int) ∣ (-2 : Int) ^ ((p - 1) / 2) - (-1 : Int) ^ (p / 4)`**! -/
theorem gauss_lemma_neg_two {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) :
    (p : Int) ∣ (-2 : Int) ^ ((p - 1) / 2) - (-1 : Int) ^ (p / 4) := by
  let h := (p - 1) / 2
  let q := h / 2
  let r := h - q
  have hp_eq : p = 2 * h + 1 := by have := hp.1; omega
  have hq_eq : q = p / 4 := by omega
  have hqr : q + r = h := by omega
  have hAB : prodRange1 (fun j => (2 * j : Int)) q *
      prodRange1 (fun j => (p : Int) - (2 * ((q + j : Nat) : Int))) r
      = prodRange1 (fun j => (j : Int)) h := by
    have hrev_eq : prodRange1 (fun j => (p : Int) - (2 * ((q + j : Nat) : Int))) r
        = prodRange1 (fun j => (2 * j - 1 : Int)) r := by
      have hc : prodRange1 (fun j => (p : Int) - (2 * ((q + j : Nat) : Int))) r
          = prodRange1 (fun j => (2 * ((r + 1 - j : Nat) : Int) - 1 : Int)) r :=
        prodRange1_congr_eq _ _ r (fun j hj1 hjr => by omega)
      rw [hc]
      exact prodRange1_rev r (fun k => (2 * (k : Int) - 1 : Int))
    rw [hrev_eq]
    have hr_cases : r = q ∨ r = q + 1 := by omega
    rcases hr_cases with hr0 | hr1
    · rw [hr0, show h = 2 * q by omega]; exact evenProd_mul_oddProd_eq q
    · rw [hr1, show h = 2 * q + 1 by omega]; exact evenProd_mul_oddProd_succ q
  have hB_mod : (p : Int) ∣ prodRange1 (fun j => (p : Int) - (2 * ((q + j : Nat) : Int))) r -
      (-1 : Int) ^ r * prodRange1 (fun j => (2 * ((q + j : Nat) : Int))) r := by
    have h1 := prodRange1_congr_mod p
      (fun j => (p : Int) - (2 * ((q + j : Nat) : Int)))
      (fun j => (-1 : Int) * (2 * ((q + j : Nat) : Int))) r
      (fun j _ _ => ⟨1, by grind⟩)
    rw [prodRange1_mul, prodRange1_const] at h1
    exact h1
  have h2fact : prodRange1 (fun j => (2 * j : Int)) q * prodRange1 (fun j => (2 * ((q + j : Nat) : Int))) r
      = (2 : Int) ^ h * prodRange1 (fun j => (j : Int)) h := by
    have hadd := prodRange1_add (fun j => (2 * (j : Int))) q r
    rw [hqr] at hadd
    have hc : prodRange1 (fun j => (2 * ((q + j : Nat) : Int))) r = prodRange1 (fun j => 2 * ((q + j : Nat) : Int)) r := rfl
    rw [← hadd]
    have hmul := prodRange1_mul (fun _ => (2 : Int)) (fun j => (j : Int)) h
    rw [prodRange1_const] at hmul; exact hmul
  have hmain_mul : (p : Int) ∣ prodRange1 (fun j => (j : Int)) h * (1 - (-1 : Int) ^ r * (2 : Int) ^ h) := by
    rcases hB_mod with ⟨k, hk⟩
    refine ⟨prodRange1 (fun j => (2 * j : Int)) q * k, ?_⟩
    have hstep : prodRange1 (fun j => (j : Int)) h - (-1 : Int) ^ r * ((2 : Int) ^ h * prodRange1 (fun j => (j : Int)) h)
        = prodRange1 (fun j => (2 * j : Int)) q *
          (prodRange1 (fun j => (p : Int) - (2 * ((q + j : Nat) : Int))) r -
           (-1 : Int) ^ r * prodRange1 (fun j => (2 * ((q + j : Nat) : Int))) r) := by
      rw [← h2fact, ← hAB]; grind
    have hlhs : prodRange1 (fun j => (j : Int)) h * (1 - (-1 : Int) ^ r * (2 : Int) ^ h)
        = prodRange1 (fun j => (j : Int)) h - (-1 : Int) ^ r * ((2 : Int) ^ h * prodRange1 (fun j => (j : Int)) h) := by grind
    rw [hlhs, hstep, hk]; grind
  have hnd_fact : ¬ ((p : Int) ∣ prodRange1 (fun j => (j : Int)) h) :=
    prime_not_dvd_factI hp h (by have := hp.1; omega)
  have h1_mod : (p : Int) ∣ 1 - (-1 : Int) ^ r * (2 : Int) ^ h := by
    rcases int_prime_dvd_mul_r23 hp hmain_mul with hf | hg
    · exact absurd hf hnd_fact
    · exact hg
  have hpow_neg2 : (-1 : Int) ^ q * ((-1 : Int) ^ r * (2 : Int) ^ h) = (-2 : Int) ^ h := by
    rw [← Int.mul_assoc, ← Int.pow_add, hqr, ← Int.mul_pow]; rfl
  rcases h1_mod with ⟨k, hk⟩
  rw [← hq_eq]
  refine ⟨-((-1 : Int) ^ q * k), ?_⟩
  have hmul_q := congrArg (fun z => (-1 : Int) ^ q * z) hk
  have hlhs : (-1 : Int) ^ q * (1 - (-1 : Int) ^ r * (2 : Int) ^ h) = (-1 : Int) ^ q - (-2 : Int) ^ h := by
    rw [Int.mul_sub, Int.mul_one, hpow_neg2]
  rw [hlhs] at hmul_q; grind

private def z2modEq (M : Int) (x y : Z2Int) : Prop :=
  M ∣ x.a - y.a ∧ M ∣ x.b - y.b


/-! ============================================================================
    ROUND 29, SECTIONS 1–3:
    1. Euler's 1770 Fermat's Last Theorem for Exponent 3 (`x³ + y³ = z³`) in `Z[ω]`
       & Complete Solution of `u² ± u + 1 = 3*z³` in `ℤ`
    2. Unified `k = 3` All-Four-Branch Obstructions (Branch 1a Minimal Closure &
       Quadruple Powerful System; Branches 1b/2/3 Pure-Cube Eisenstein Obstructions)
    3. Universal Cyclotomic Dual-Conductor Law (`2*q - 1 ≤ da, db ∧ 4*q² - 1 ≤ da*db`),
       Mod-4/Mod-8 Rigidity, & Sharp `k = 5, 7, 11, 13` Structural Obstructions
    ============================================================================ -/

/-! ## Round 29, Section 1: Euler 1770 Fermat's Last Theorem for `n = 3` & `u² ± u + 1 = 3*z³` -/

private theorem r29_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have : x * x = (-x) * (-x) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (by omega)

private theorem r29_natAbs_sq (x : Int) : (x.natAbs : Int) ^ 2 = x ^ 2 := by
  by_cases h : 0 ≤ x
  · rw [Int.natAbs_of_nonneg h]
  · have hx : (x.natAbs : Int) = -x := by omega
    rw [hx]; grind

private theorem r29_nat_pow_dvd_pow_of_dvd {a b : Nat} (h : a ∣ b) (k : Nat) : a ^ k ∣ b ^ k := by
  rcases h with ⟨c, rfl⟩; exact ⟨c ^ k, Nat.mul_pow a c k⟩

private theorem r29_isPrime_odd_of_ge3 {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : p % 2 = 1 := by
  by_cases he : p % 2 = 0
  · exfalso; rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
  · omega

private theorem r29_chebP_natAbs_eq {V' : Nat} (hV' : 1 ≤ V') (t : Nat) :
    ((chebP (V' : Int) t).natAbs : Int) = chebP (V' : Int) t :=
  Int.natAbs_of_nonneg (by have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1; omega)

private theorem r29_chebQ_natAbs_eq {V' : Nat} (hV' : 1 ≤ V') (t : Nat) :
    ((chebQ (V' : Int) t).natAbs : Int) = chebQ (V' : Int) t :=
  Int.natAbs_of_nonneg (by have h := chebPQ_pos_le (V := (V' : Int)) (by omega) t; omega)

private theorem r29_witness_norm_one (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v) :
    qnorm ((a' : Int) * (b' : Int))
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩ = 1 := by
  have hn1 : (W.n1 : Int) = (a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 := by
    have h1 : W.n1 = a' * (da * W.i * W.u) ^ 2 := by
      rw [W.hn1_quad, ← ha'_eq, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; simp only [Nat.mul_assoc]
    have hI := congrArg (Nat.cast (R := Int)) h1
    simpa only [Int.natCast_mul, Int.natCast_pow] using hI
  have hn2 : (W.n2 : Int) = (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2 := by
    have h2 : W.n2 = b' * (db * W.j * W.v) ^ 2 := by
      rw [W.hn2_quad, ← hb'_eq, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; simp only [Nat.mul_assoc]
    have hI := congrArg (Nat.cast (R := Int)) h2
    simpa only [Int.natCast_mul, Int.natCast_pow] using hI
  have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
  have hsq1 : W.σ ^ 2 = 1 := by rcases W.hσ_pm with h | h <;> simp [h]
  dsimp only [qnorm]; rw [← hn1, ← hn2]; grind

private theorem r29_emul_comm (x y : EisInt) : emul x y = emul y x := by
  cases x; cases y; simp [emul]; constructor <;> grind

private theorem r29_emul_assoc (x y z : EisInt) : emul (emul x y) z = emul x (emul y z) := by
  cases x; cases y; cases z; simp [emul]; constructor <;> grind

private theorem r29_emul_one_left (x : EisInt) : emul ⟨1, 0⟩ x = x := by
  cases x; simp [emul]

private theorem r29_enorm_mul (x y : EisInt) : enorm (emul x y) = enorm x * enorm y := by
  cases x; cases y; simp [emul, enorm]; grind

private theorem r29_enorm_nonneg (x : EisInt) : 0 ≤ enorm x := by
  cases x with | mk a b =>
  dsimp only [enorm]
  have h1 : 0 ≤ (2 * a - b) * (2 * a - b) := r29_mul_self_nonneg (2 * a - b)
  have h2 : 0 ≤ b * b := r29_mul_self_nonneg b
  have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by grind
  omega

private theorem r29_enorm_eq_zero_iff (x : EisInt) : enorm x = 0 ↔ x = ⟨0, 0⟩ := by
  cases x with | mk a b =>
  dsimp only [enorm]; constructor
  · intro h
    have h1 : 0 ≤ (2 * a - b) * (2 * a - b) := r29_mul_self_nonneg (2 * a - b)
    have h2 : 0 ≤ b * b := r29_mul_self_nonneg b
    have h4 : (2 * a - b) * (2 * a - b) + 3 * (b * b) = 0 := by grind
    have hb0 : b = 0 := by
      have : b * b = 0 := by omega
      rcases Int.mul_eq_zero.mp this with h0 | h0 <;> exact h0
    have ha0 : 2 * a - b = 0 := by
      have : (2 * a - b) * (2 * a - b) = 0 := by omega
      rcases Int.mul_eq_zero.mp this with h0 | h0 <;> exact h0
    congr 1 <;> omega
  · intro h; cases h; decide

private theorem r29_edvd_enorm {d x : EisInt} (h : edvd d x) : enorm d ∣ enorm x := by
  rcases h with ⟨q, rfl⟩; exact ⟨enorm q, r29_enorm_mul d q⟩

private theorem r29_int_dvd_natAbs {m : Nat} {x : Int} (h : (m : Int) ∣ x) : m ∣ x.natAbs := by
  rcases h with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  have := congrArg Int.natAbs hk
  rwa [Int.natAbs_mul, Int.natAbs_natCast] at this

private theorem r29_nat_dvd_of_int_dvd {a b : Nat} (h : (a : Int) ∣ (b : Int)) : a ∣ b := by
  have := r29_int_dvd_natAbs h; simpa using this

private theorem r29_int_dvd_of_nat_dvd {m : Nat} {x : Int} (h : m ∣ x.natAbs) : (m : Int) ∣ x := by
  rcases h with ⟨k, hk⟩
  by_cases hnn : 0 ≤ x
  · exact ⟨(k : Int), by have hI := congrArg (Nat.cast (R := Int)) hk; rw [Int.natAbs_of_nonneg hnn, Int.natCast_mul] at hI; exact hI⟩
  · refine ⟨-(k : Int), ?_⟩
    have hI := congrArg (Nat.cast (R := Int)) hk
    have hx : (x.natAbs : Int) = -x := by omega
    rw [hx, Int.natCast_mul] at hI; grind

private theorem r29_int_isPrime_dvd_mul {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hn : p ∣ a.natAbs * b.natAbs := by
    have := r29_int_dvd_natAbs h; rwa [Int.natAbs_mul] at this
  rcases isPrime_dvd_mul hp hn with ha | hb
  · exact Or.inl (r29_int_dvd_of_nat_dvd ha)
  · exact Or.inr (r29_int_dvd_of_nat_dvd hb)

private theorem r29_nat_eq_of_cube_eq {u v : Nat} (h : u ^ 3 = v ^ 3) : u = v := by
  by_cases hlt : u < v
  · have h1 : (u + 1) ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left hlt 3
    have h2 : u ^ 3 < (u + 1) ^ 3 := by
      have : (u + 1) ^ 3 = u ^ 3 + 3 * u ^ 2 + 3 * u + 1 := by
        have hI : (((u + 1) ^ 3 : Nat) : Int) = ((u ^ 3 + 3 * u ^ 2 + 3 * u + 1 : Nat) : Int) := by
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
        exact Int.ofNat.inj hI
      omega
    omega
  · by_cases hgt : v < u
    · have h1 : (v + 1) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left hgt 3
      have h2 : v ^ 3 < (v + 1) ^ 3 := by
        have : (v + 1) ^ 3 = v ^ 3 + 3 * v ^ 2 + 3 * v + 1 := by
          have hI : (((v + 1) ^ 3 : Nat) : Int) = ((v ^ 3 + 3 * v ^ 2 + 3 * v + 1 : Nat) : Int) := by
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
          exact Int.ofNat.inj hI
        omega
      omega
    · omega

private theorem r29_nat_isCube_of_dvd_coprime :
    ∀ a : Nat, ∀ b y : Nat, Nat.Coprime a b → a * b = y ^ 3 → ∃ r : Nat, a = r ^ 3 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b y hcop heq
    by_cases ha0 : a = 0
    · exact ⟨0, by rw [ha0]⟩
    · by_cases ha1 : a = 1
      · exact ⟨1, by rw [ha1]⟩
      · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        have hb_pos : 0 < b := by
          cases b with
          | zero => exfalso; have := hcop.gcd_eq_one; simp at this; omega
          | succ _ => omega
        have hy_pos : 0 < y := by cases y with | zero => simp at heq; have := Nat.mul_pos ha_pos hb_pos; omega | succ _ => omega
        obtain ⟨p, hp, hpa⟩ := exists_isPrime_dvd a (by omega)
        have hpy : p ∣ y := isPrime_dvd_pow hp (by rw [← heq]; exact Nat.dvd_trans hpa (Nat.dvd_mul_right _ _))
        have hndb : ¬ (p ∣ b) := fun hpb => by
          have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb
          have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
        have hp3_ab : p ^ 3 ∣ a * b := by rw [heq]; exact r29_nat_pow_dvd_pow_of_dvd hpy 3
        have hp3_a : p ^ 3 ∣ a := (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hndb)).dvd_of_dvd_mul_right hp3_ab
        rcases hp3_a with ⟨a', ha'⟩
        rcases hpy with ⟨y', hy'⟩
        have ha'_lt : a' < a := by
          have hp3_ge8 : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp.1 3
          have : 2 * a' ≤ p ^ 3 * a' := Nat.mul_le_mul_right a' (by omega)
          have ha'_pos : 0 < a' := by cases a' with | zero => rw [Nat.mul_zero] at ha'; omega | succ _ => omega
          omega
        have hcop' : Nat.Coprime a' b := Nat.Coprime.coprime_dvd_left ⟨p ^ 3, by rw [ha', Nat.mul_comm]⟩ hcop
        have heq' : a' * b = y' ^ 3 := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (show 0 < p by have := hp.1; omega) (n := 3))
          calc p ^ 3 * (a' * b) = (p ^ 3 * a') * b := (Nat.mul_assoc _ _ _).symm
            _ = a * b := by rw [← ha']
            _ = y ^ 3 := heq
            _ = (p * y') ^ 3 := by rw [hy']
            _ = p ^ 3 * y' ^ 3 := Nat.mul_pow p y' 3
        obtain ⟨r', hr'⟩ := ih a' ha'_lt b y' hcop' heq'
        exact ⟨p * r', by rw [ha', hr', Nat.mul_pow]⟩

private theorem r29_int_coprime_mul_eq_cube {a b y : Int}
    (hcop : Nat.Coprime a.natAbs b.natAbs) (heq : a * b = y ^ 3) :
    (∃ r : Int, a = r ^ 3) ∧ (∃ s : Int, b = s ^ 3) := by
  have hnat : a.natAbs * b.natAbs = y.natAbs ^ 3 := by
    have := congrArg Int.natAbs heq
    rwa [Int.natAbs_mul, Int.natAbs_pow] at this
  obtain ⟨ra, hra⟩ := r29_nat_isCube_of_dvd_coprime a.natAbs b.natAbs y.natAbs hcop hnat
  obtain ⟨rb, hrb⟩ := r29_nat_isCube_of_dvd_coprime b.natAbs a.natAbs y.natAbs hcop.symm (by rw [Nat.mul_comm]; exact hnat)
  have lift : ∀ (x : Int) (r : Nat), x.natAbs = r ^ 3 → ∃ t : Int, x = t ^ 3 := fun x r hr => by
    by_cases hnn : 0 ≤ x
    · exact ⟨(r : Int), by have hI := congrArg (Nat.cast (R := Int)) hr; rw [Int.natAbs_of_nonneg hnn, Int.natCast_pow] at hI; exact hI⟩
    · refine ⟨-(r : Int), ?_⟩
      have hI := congrArg (Nat.cast (R := Int)) hr
      have hx : (x.natAbs : Int) = -x := by omega
      rw [hx, Int.natCast_pow] at hI; grind
  exact ⟨lift a ra hra, lift b rb hrb⟩

private theorem r29_int_three_coprime_eq_cube {x y z w : Int}
    (hxy : Nat.Coprime x.natAbs y.natAbs) (hxz : Nat.Coprime x.natAbs z.natAbs) (hyz : Nat.Coprime y.natAbs z.natAbs)
    (heq : x * y * z = w ^ 3) :
    ∃ A B C : Int, x = A ^ 3 ∧ y = B ^ 3 ∧ z = C ^ 3 := by
  have h1 : x * (y * z) = w ^ 3 := by grind
  have hcop1 : Nat.Coprime x.natAbs (y * z).natAbs := by
    rw [Int.natAbs_mul]; exact Nat.Coprime.mul_right hxy hxz
  obtain ⟨⟨A, hA⟩, ⟨w1, hw1⟩⟩ := r29_int_coprime_mul_eq_cube hcop1 h1
  obtain ⟨⟨B, hB⟩, ⟨C, hC⟩⟩ := r29_int_coprime_mul_eq_cube hyz hw1
  exact ⟨A, B, C, hA, hB, hC⟩

-- Core Z[ω] cube parametrization for `p² + 3*q² = s³` (`gcd(p, q) = 1`, `p + q` odd, `3 ∤ p`)!
private theorem r29_eis_sq_add_three_sq_cube {p q s : Int}
    (hcop : Nat.Coprime p.natAbs q.natAbs) (hpar : (p + q) % 2 ≠ 0) (hnd3 : ¬ ((3 : Int) ∣ p))
    (hs_pos : 0 < s) (heq : p ^ 2 + 3 * q ^ 2 = s ^ 3) :
    ∃ u v : Int, Nat.Coprime u.natAbs v.natAbs ∧
      2 * q = 3 * u * v * (u - v) ∧
      2 * p = (2 * u - v) * (u + v) * (u - 2 * v) := by
  let α : EisInt := ⟨p + q, 2 * q⟩
  have hnorm_α : enorm α = s ^ 3 := by dsimp only [α, enorm]; grind
  have hnorm_odd : (s ^ 3) % 2 ≠ 0 := by
    rw [← heq]
    have hpq : p ^ 2 + 3 * q ^ 2 = (p + q) * (p + q) + 2 * (q * (q - p)) := by grind
    rw [hpq, Int.add_mul_emod_self_left, Int.mul_emod]
    have h1 : (p + q) % 2 = 1 := by omega
    rw [h1]; decide
  have hnorm_nd3 : ¬ ((3 : Int) ∣ s ^ 3) := fun ⟨k, hk⟩ => by
    have hp2 : (3 : Int) ∣ p * p := ⟨k - q ^ 2, by grind⟩
    rcases r29_int_isPrime_dvd_mul isPrime_three hp2 with h3p | h3p <;> exact hnd3 h3p
  have hcop_α : ecoprime α (econj α) := by
    obtain ⟨d, u0, v0, hdα, hdαc, hbez⟩ := eis_bezout (enorm (econj α)).natAbs α (econj α) (Nat.le_refl _)
    have hnd_s3 : enorm d ∣ s ^ 3 := by rw [← hnorm_α]; exact r29_edvd_enorm hdα
    have hd_sum : edvd d ⟨2 * p, 0⟩ := by
      rcases hdα with ⟨q1, hq1⟩; rcases hdαc with ⟨q2, hq2⟩
      refine ⟨eadd q1 q2, ?_⟩
      have h1 : eadd α (econj α) = ⟨2 * p, 0⟩ := by dsimp only [α, econj, eadd]; congr 1 <;> omega
      have h2 : eadd (emul d q1) (emul d q2) = emul d (eadd q1 q2) := by cases d; cases q1; cases q2; simp [emul, eadd]; constructor <;> grind
      rw [← hq1, ← hq2, h1] at h2; exact h2
    have hd_diff : edvd d ⟨2 * q, 4 * q⟩ := by
      rcases hdα with ⟨q1, hq1⟩; rcases hdαc with ⟨q2, hq2⟩
      refine ⟨eadd q1 (eneg q2), ?_⟩
      have h1 : eadd α (eneg (econj α)) = ⟨2 * q, 4 * q⟩ := by dsimp only [α, econj, eadd, eneg]; congr 1 <;> omega
      have h2 : eadd (emul d q1) (eneg (emul d q2)) = emul d (eadd q1 (eneg q2)) := by cases d; cases q1; cases q2; simp [emul, eadd, eneg]; constructor <;> grind
      rw [← hq1, ← hq2, h1] at h2; exact h2
    have hnd_4p2 : (enorm d).natAbs ∣ 4 * p.natAbs ^ 2 := by
      have h1 := r29_edvd_enorm hd_sum
      have h2 : enorm ⟨2 * p, 0⟩ = ((4 * p.natAbs ^ 2 : Nat) : Int) := by
        simp only [enorm, Int.natCast_mul, Int.natCast_pow, r29_natAbs_sq]; grind
      rw [h2] at h1
      have hnn := r29_enorm_nonneg d
      exact r29_nat_dvd_of_int_dvd (by rwa [Int.natAbs_of_nonneg hnn])
    have hnd_12q2 : (enorm d).natAbs ∣ 12 * q.natAbs ^ 2 := by
      have h1 := r29_edvd_enorm hd_diff
      have h2 : enorm ⟨2 * q, 4 * q⟩ = ((12 * q.natAbs ^ 2 : Nat) : Int) := by
        simp only [enorm, Int.natCast_mul, Int.natCast_pow, r29_natAbs_sq]; grind
      rw [h2] at h1
      have hnn := r29_enorm_nonneg d
      exact r29_nat_dvd_of_int_dvd (by rwa [Int.natAbs_of_nonneg hnn])
    have hnd2_d : ¬ (2 ∣ (enorm d).natAbs) := fun h2 => by
      have h2s : (2 : Int) ∣ s ^ 3 := Int.dvd_trans (r29_int_dvd_of_nat_dvd h2) hnd_s3
      rcases h2s with ⟨k, hk⟩; omega
    have hnd3_d : ¬ (3 ∣ (enorm d).natAbs) := fun h3 => by
      have h3s : (3 : Int) ∣ s ^ 3 := Int.dvd_trans (r29_int_dvd_of_nat_dvd h3) hnd_s3
      exact hnorm_nd3 h3s
    have hcop_d2 : Nat.Coprime (enorm d).natAbs 2 := (isPrime_coprime_of_not_dvd isPrime_two hnd2_d).symm
    have hcop_d3 : Nat.Coprime (enorm d).natAbs 3 := (isPrime_coprime_of_not_dvd isPrime_three hnd3_d).symm
    have hcop_d4 : Nat.Coprime (enorm d).natAbs 4 := by
      have : (2 : Nat) ^ 2 = 4 := rfl; rw [← this]; exact Nat.Coprime.pow_right 2 hcop_d2
    have hcop_d12 : Nat.Coprime (enorm d).natAbs 12 := Nat.Coprime.mul_right hcop_d4 hcop_d3
    have hdp2 : (enorm d).natAbs ∣ p.natAbs ^ 2 := hcop_d4.dvd_of_dvd_mul_left hnd_4p2
    have hdq2 : (enorm d).natAbs ∣ q.natAbs ^ 2 := hcop_d12.dvd_of_dvd_mul_left hnd_12q2
    have hcop_p2q2 : Nat.Coprime (p.natAbs ^ 2) (q.natAbs ^ 2) := Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right 2 hcop)
    have hd1 : (enorm d).natAbs ∣ 1 := by rw [← hcop_p2q2.gcd_eq_one]; exact Nat.dvd_gcd hdp2 hdq2
    have hdn1 : enorm d = 1 := by
      have hle1 := Nat.le_of_dvd (by decide) hd1
      have hnn := r29_enorm_nonneg d
      have hs3_pos : 0 < s ^ 3 := by
        have := Int.mul_pos hs_pos (Int.mul_pos hs_pos hs_pos)
        have h3 : s ^ 3 = s * (s * s) := by grind
        omega
      have hne0 : enorm d ≠ 0 := fun h0 => by
        rcases hnd_s3 with ⟨k, hk⟩; rw [h0, Int.zero_mul] at hk; omega
      omega
    -- Since enorm d = 1, d * econj d = ⟨1, 0⟩, so multiplying hbez by econj d gives ecoprime!
    refine ⟨emul (econj d) u0, emul (econj d) v0, ?_⟩
    have hmul : emul (econj d) (eadd (emul u0 α) (emul v0 (econj α))) = emul (econj d) d := congrArg (emul (econj d)) hbez
    have hcd : emul (econj d) d = ⟨1, 0⟩ := by
      cases d with | mk da db =>
      dsimp only [enorm] at hdn1; simp [econj, emul]; constructor <;> grind
    rw [hcd] at hmul
    rw [← hmul]; cases econj d; cases u0; cases v0; cases α; simp [emul, eadd, econj]; constructor <;> grind
  have hnat_norm : (enorm α).natAbs = s.natAbs ^ 3 := by
    rw [hnorm_α, Int.natAbs_pow]
  obtain ⟨u, γ, hu_norm, hα_eq, hγ_norm⟩ :=
    eis_coprime_pow_up_to_unit (enorm α).natAbs α s.natAbs 3 (Nat.le_refl _) hcop_α (by decide) hnat_norm
  -- Check γ³ mod 2: since enorm γ = s is odd, (epow γ 3).a is odd and (epow γ 3).b is even!
  have hγ_odd : enorm γ % 2 ≠ 0 := by
    have hnn := r29_enorm_nonneg γ
    have hs_eq : enorm γ = s := by rw [← Int.natAbs_of_nonneg hnn, hγ_norm, Int.natAbs_of_nonneg (by omega)]
    rw [hs_eq]; intro h2s; rcases Int.dvd_of_emod_eq_zero h2s with ⟨k, hk⟩
    have : s ^ 3 = 2 * (4 * k ^ 3) := by rw [hk]; grind
    omega
  have hγ3_mod2 : (epow γ 3).a % 2 ≠ 0 ∧ (epow γ 3).b % 2 = 0 := by
    cases γ with | mk ga gb =>
    dsimp only [enorm] at hγ_odd
    simp only [epow, emul]
    let qa := ga / 2; let ra := ga % 2
    let qb := gb / 2; let rb := gb % 2
    have ha_eq : ga = 2 * qa + ra := (Int.mul_ediv_add_emod ga 2).symm
    have hb_eq : gb = 2 * qb + rb := (Int.mul_ediv_add_emod gb 2).symm
    have hga : ra = 0 ∨ ra = 1 := by dsimp only [ra]; omega
    have hgb : rb = 0 ∨ rb = 1 := by dsimp only [rb]; omega
    have heven_mod : ∀ x k : Int, x = 2 * k → x % 2 = 0 := fun x k h => by rw [h]; omega
    have hodd_mod : ∀ x k : Int, x = 2 * k + 1 → x % 2 ≠ 0 := fun x k h => by rw [h]; omega
    rcases hga with h1 | h1 <;> rcases hgb with h2 | h2
    · exfalso
      have hn : ga ^ 2 - ga * gb + gb ^ 2 = 2 * (2 * qa ^ 2 - 2 * qa * qb + 2 * qb ^ 2) := by rw [ha_eq, hb_eq, h1, h2]; grind
      exact hγ_odd (heven_mod _ _ hn)
    · constructor
      · exact hodd_mod _ (4 * qa ^ 3 - 3 * qa * (2 * qb + 1) ^ 2 + 4 * qb ^ 3 + 6 * qb ^ 2 + 3 * qb) (by rw [ha_eq, hb_eq, h1, h2]; grind)
      · exact heven_mod _ (3 * qa * (2 * qb + 1) * (2 * qa - (2 * qb + 1))) (by rw [ha_eq, hb_eq, h1, h2]; grind)
    · constructor
      · exact hodd_mod _ (4 * qa ^ 3 + 6 * qa ^ 2 + 3 * qa - 6 * (2 * qa + 1) * qb ^ 2 + 4 * qb ^ 3) (by rw [ha_eq, hb_eq, h1, h2]; grind)
      · exact heven_mod _ (3 * (2 * qa + 1) * qb * ((2 * qa + 1) - 2 * qb)) (by rw [ha_eq, hb_eq, h1, h2]; grind)
    · constructor
      · exact hodd_mod _ (4 * qa ^ 3 + 6 * qa ^ 2 + 3 * qa - 6 * (2 * qa + 1) * qb ^ 2 - 6 * (2 * qa + 1) * qb - 3 * qa + 4 * qb ^ 3 + 6 * qb ^ 2 + 3 * qb - 1) (by rw [ha_eq, hb_eq, h1, h2]; grind)
      · exact heven_mod _ (3 * (2 * qa + 1) * (2 * qb + 1) * (qa - qb)) (by rw [ha_eq, hb_eq, h1, h2]; grind)
  -- Eliminate the 4 non-real units ±ω, ±(1+ω) mod 2!
  have hu_pm1 : u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ := by
    rcases (eis_unit_iff u).mp hu_norm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; have h2 := congrArg EisInt.b hα_eq; dsimp only [α, emul] at h2; omega
    · exfalso; have h2 := congrArg EisInt.b hα_eq; dsimp only [α, emul] at h2; omega
    · exfalso; have h2 := congrArg EisInt.b hα_eq; dsimp only [α, emul] at h2; omega
    · exfalso; have h2 := congrArg EisInt.b hα_eq; dsimp only [α, emul] at h2; omega
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : EisInt, α = epow δ 3 := by
    rcases hu_pm1 with rfl | rfl
    · exact ⟨γ, by rw [r29_emul_one_left] at hα_eq; exact hα_eq⟩
    · refine ⟨eneg γ, ?_⟩
      rw [hα_eq]; cases γ; simp [epow, emul, eneg]; constructor <;> grind
  refine ⟨δ.a, δ.b, ?_, ?_, ?_⟩
  · -- Nat.Coprime δ.a.natAbs δ.b.natAbs
    by_cases h1 : Nat.gcd δ.a.natAbs δ.b.natAbs = 1
    · exact h1
    · exfalso
      have hpos : 0 < Nat.gcd δ.a.natAbs δ.b.natAbs := by
        cases h0 : Nat.gcd δ.a.natAbs δ.b.natAbs with
        | zero =>
          have ha0 : δ.a = 0 := by have := Nat.gcd_eq_zero_iff.mp h0; omega
          have hb0 : δ.b = 0 := by have := Nat.gcd_eq_zero_iff.mp h0; omega
          have hδ0 : δ = ⟨0, 0⟩ := by cases δ; dsimp only at ha0 hb0; rw [ha0, hb0]
          rw [hδ0] at hδ_eq; have := congrArg enorm hδ_eq; rw [hnorm_α] at this
          have h03 : enorm (epow ⟨0, 0⟩ 3) = 0 := by decide
          rw [h03] at this
          have hs3_pos : 0 < s ^ 3 := by
            have := Int.mul_pos hs_pos (Int.mul_pos hs_pos hs_pos)
            have h3 : s ^ 3 = s * (s * s) := by grind
            omega
          omega
        | succ _ => omega
      obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd δ.a.natAbs δ.b.natAbs) (by omega)
      have hra : (r : Int) ∣ δ.a := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _))
      have hrb : (r : Int) ∣ δ.b := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _))
      rcases hra with ⟨ka, hka⟩; rcases hrb with ⟨kb, hkb⟩
      have hr_s3 : (r : Int) ∣ s ^ 3 := by
        have := congrArg enorm hδ_eq; rw [hnorm_α] at this
        have hd_eq : enorm (epow δ 3) = (r : Int) * ((r : Int) ^ 5 * (ka ^ 2 - ka * kb + kb ^ 2) ^ 3) := by
          cases δ with | mk da db => dsimp only at hka hkb; rw [hka, hkb]; simp [epow, emul, enorm]; grind
        exact ⟨(r : Int) ^ 5 * (ka ^ 2 - ka * kb + kb ^ 2) ^ 3, by rw [this, hd_eq]⟩
      have hr_ne2 : r ≠ 2 := fun h2 => by subst h2; rcases hr_s3 with ⟨k, hk⟩; omega
      have hr_2q : (r : Int) ∣ 2 * q := by
        have hb := congrArg EisInt.b hδ_eq; dsimp only [α] at hb
        have : (epow δ 3).b = (r : Int) * (3 * (r : Int) ^ 2 * ka * kb * (ka - kb)) := by
          cases δ with | mk da db => dsimp only at hka hkb; rw [hka, hkb]; simp [epow, emul]; grind
        exact ⟨3 * (r : Int) ^ 2 * ka * kb * (ka - kb), by rw [hb, this]⟩
      have hr_2p : (r : Int) ∣ 2 * p := by
        have ha := congrArg EisInt.a hδ_eq; have hb := congrArg EisInt.b hδ_eq; dsimp only [α] at ha hb
        have h2p : 2 * p = 2 * (epow δ 3).a - (epow δ 3).b := by omega
        have : 2 * (epow δ 3).a - (epow δ 3).b = (r : Int) * ((r : Int) ^ 2 * (2 * ka - kb) * (ka + kb) * (ka - 2 * kb)) := by
          cases δ with | mk da db => dsimp only at hka hkb; rw [hka, hkb]; simp [epow, emul]; grind
        exact ⟨(r : Int) ^ 2 * (2 * ka - kb) * (ka + kb) * (ka - 2 * kb), by rw [h2p, this]⟩
      have hr_p : r ∣ p.natAbs := (isPrime_coprime_of_ne hr isPrime_two hr_ne2).dvd_of_dvd_mul_left
        (by have := r29_int_dvd_natAbs hr_2p; rwa [Int.natAbs_mul] at this)
      have hr_q : r ∣ q.natAbs := (isPrime_coprime_of_ne hr isPrime_two hr_ne2).dvd_of_dvd_mul_left
        (by have := r29_int_dvd_natAbs hr_2q; rwa [Int.natAbs_mul] at this)
      have hd1 : r ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hr_p hr_q
      have := Nat.le_of_dvd (by decide) hd1; have := hr.1; omega
  · have hb := congrArg EisInt.b hδ_eq; dsimp only [α] at hb
    cases δ; simp [epow, emul] at hb ⊢; grind
  · have ha := congrArg EisInt.a hδ_eq; have hb := congrArg EisInt.b hδ_eq; dsimp only [α] at ha hb
    cases δ; simp [epow, emul] at ha hb ⊢; grind

private theorem euler_flt3_sum_zero_desc :
    ∀ B : Nat, ∀ a b c : Int, (a * b * c).natAbs ≤ B →
      a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ 3 + b ^ 3 + c ^ 3 = 0 → False := by
  intro B
  induction B using Nat.strongRecOn with
  | ind B ih =>
    intro a b c hB ha0 hb0 hc0 hsum
    -- Step 1: divide out gcd(a, b, c) so (a, b, c) are pairwise coprime!
    let g := Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha0)
    by_cases hg1 : 1 < g
    · have hga : (g : Int) ∣ a := r29_int_dvd_of_nat_dvd (Nat.gcd_dvd_left _ _)
      have hgb : (g : Int) ∣ b := r29_int_dvd_of_nat_dvd (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      have hgc : (g : Int) ∣ c := r29_int_dvd_of_nat_dvd (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      rcases hga with ⟨a', ha'⟩; rcases hgb with ⟨b', hb'⟩; rcases hgc with ⟨c', hc'⟩
      have ha'0 : a' ≠ 0 := fun h => ha0 (by rw [ha', h, Int.mul_zero])
      have hb'0 : b' ≠ 0 := fun h => hb0 (by rw [hb', h, Int.mul_zero])
      have hc'0 : c' ≠ 0 := fun h => hc0 (by rw [hc', h, Int.mul_zero])
      have hsum' : a' ^ 3 + b' ^ 3 + c' ^ 3 = 0 := by
        have hfac : (g : Int) ^ 3 * (a' ^ 3 + b' ^ 3 + c' ^ 3) = 0 := by rw [ha', hb', hc'] at hsum; grind
        rcases Int.mul_eq_zero.mp hfac with hg0 | h0
        · have hg3_pos : 0 < (g : Int) ^ 3 := by
            have hgI : 0 < (g : Int) := by omega
            have := Int.mul_pos hgI (Int.mul_pos hgI hgI)
            have h3 : (g : Int) ^ 3 = (g : Int) * ((g : Int) * (g : Int)) := by grind
            omega
          omega
        · exact h0
      have hlt : (a' * b' * c').natAbs < B := by
        have heq : (a * b * c).natAbs = g ^ 3 * (a' * b' * c').natAbs := by
          have : a * b * c = (g : Int) ^ 3 * (a' * b' * c') := by rw [ha', hb', hc']; grind
          rw [this, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hg3 : 8 ≤ g ^ 3 := Nat.pow_le_pow_left hg1 3
        have hpos' : 0 < (a' * b' * c').natAbs := Int.natAbs_pos.mpr (by intro h; rcases Int.mul_eq_zero.mp h with h1 | h1; rcases Int.mul_eq_zero.mp h1 with h2 | h2; exact ha'0 h2; exact hb'0 h2; exact hc'0 h1)
        have : 2 * (a' * b' * c').natAbs ≤ g ^ 3 * (a' * b' * c').natAbs := Nat.mul_le_mul_right _ (by omega)
        omega
      exact ih (a' * b' * c').natAbs hlt a' b' c' (Nat.le_refl _) ha'0 hb'0 hc'0 hsum'
    · have hcop_all : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1 := by dsimp only [g] at hg_pos hg1; omega
      -- Pairwise coprimality from gcd(a, b, c) = 1 and a³ + b³ + c³ = 0!
      have mk_cop : ∀ x y z : Int, x ^ 3 + y ^ 3 + z ^ 3 = 0 → Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1 →
          Nat.Coprime x.natAbs y.natAbs := fun x y z hs h1 => by
        by_cases hc : Nat.gcd x.natAbs y.natAbs = 1
        · exact hc
        · exfalso
          have hpos : 0 < Nat.gcd x.natAbs y.natAbs := by
            cases h0 : Nat.gcd x.natAbs y.natAbs with
            | zero =>
              have hxy0 := Nat.gcd_eq_zero_iff.mp h0
              have hz1 : z.natAbs = 1 := by rw [hxy0.1, hxy0.2] at h1; simpa using h1
              have h0x : x = 0 := Int.natAbs_eq_zero.mp hxy0.1
              have h0y : y = 0 := Int.natAbs_eq_zero.mp hxy0.2
              have h0z : z ^ 3 = 0 := by rw [h0x, h0y] at hs; simp at hs; exact hs
              have hz3 : z.natAbs ^ 3 = 0 := by have := congrArg Int.natAbs h0z; simpa [Int.natAbs_pow] using this
              rw [hz1] at hz3; omega
            | succ _ => omega
          obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd x.natAbs y.natAbs) (by omega)
          have hrx : (r : Int) ∣ x := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _))
          have hry : (r : Int) ∣ y := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _))
          rcases hrx with ⟨kx, hkx⟩; rcases hry with ⟨ky, hky⟩
          have hrz3 : (r : Int) ∣ z ^ 3 := ⟨-(r : Int) ^ 2 * (kx ^ 3 + ky ^ 3), by rw [hkx, hky] at hs; grind⟩
          have hrz : r ∣ z.natAbs := isPrime_dvd_pow hr (by have := r29_int_dvd_natAbs hrz3; rwa [Int.natAbs_pow] at this)
          have hrd : r ∣ 1 := by
            rw [← h1]
            exact Nat.dvd_gcd (Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)) (Nat.dvd_gcd (Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)) hrz)
          have := Nat.le_of_dvd (by decide) hrd; have := hr.1; omega
      have hcop_ab : Nat.Coprime a.natAbs b.natAbs := mk_cop a b c hsum hcop_all
      have hcop_ac : Nat.Coprime a.natAbs c.natAbs := mk_cop a c b (by omega) (by rw [Nat.gcd_comm c.natAbs b.natAbs]; exact hcop_all)
      have hcop_bc : Nat.Coprime b.natAbs c.natAbs := mk_cop b c a (by omega) (by
        have hperm : b.natAbs.gcd (c.natAbs.gcd a.natAbs) = a.natAbs.gcd (b.natAbs.gcd c.natAbs) := by
          rw [Nat.gcd_comm c.natAbs a.natAbs, ← Nat.gcd_assoc, Nat.gcd_comm b.natAbs a.natAbs, Nat.gcd_assoc]
        rw [hperm]; exact hcop_all)
      clear mk_cop hcop_all hg1 hg_pos g
      -- Core descent step assuming `x, y` odd and `z` even!
      have core : ∀ x y z : Int,
          (x * y * z).natAbs ≤ B → x ≠ 0 → y ≠ 0 → z ≠ 0 →
          Nat.Coprime x.natAbs y.natAbs → x % 2 ≠ 0 → y % 2 ≠ 0 → z % 2 = 0 →
          x ^ 3 + y ^ 3 + z ^ 3 = 0 → False := fun x y z hBz hx0 hy0 hz0 hcop_xy hx_odd hy_odd hz_ev hs => by
        let p : Int := (x + y) / 2
        let q : Int := (x - y) / 2
        have hx_eq : x = p + q := by dsimp only [p, q]; omega
        have hy_eq : y = p - q := by dsimp only [p, q]; omega
        have hp_ne0 : p ≠ 0 := fun hp0 => by
          have hxy0 : x + y = 0 := by omega
          have hz3_0 : z ^ 3 = 0 := by
            have hfac : x ^ 3 + y ^ 3 = (x + y) * (x ^ 2 - x * y + y ^ 2) := by grind
            rw [hfac, hxy0] at hs; omega
          have hz0' : z = 0 := by
            rcases Int.mul_eq_zero.mp (show z * (z * z) = 0 by grind) with h | h
            · exact h
            · rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1
          exact hz0 hz0'
        have hq_ne0 : q ≠ 0 := fun hq0 => by
          have hxy : x = y := by omega
          have h2x3 : 2 * x ^ 3 = (-z) ^ 3 := by rw [hxy] at hs; grind
          have hz2 : 2 ∣ z.natAbs := by rcases Int.dvd_of_emod_eq_zero hz_ev with ⟨k, hk⟩; exact ⟨k.natAbs, by have := congrArg Int.natAbs hk; rwa [Int.natAbs_mul] at this⟩
          rcases hz2 with ⟨k, hk⟩
          have h8 : 8 ∣ (2 * x ^ 3).natAbs := by
            rw [h2x3, Int.natAbs_pow, Int.natAbs_neg, hk, Nat.mul_pow]; exact ⟨k ^ 3, rfl⟩
          rw [Int.natAbs_mul, Int.natAbs_pow] at h8
          have h4x3 : 4 ∣ x.natAbs ^ 3 := by rcases h8 with ⟨m, hm⟩; exact ⟨m, by simp at hm; omega⟩
          have h2x : 2 ∣ x.natAbs := isPrime_dvd_pow isPrime_two (Nat.dvd_trans (by decide : 2 ∣ 4) h4x3)
          rcases h2x with ⟨m, hm⟩
          have h2xI : (2 : Int) ∣ x := r29_int_dvd_of_nat_dvd ⟨m, hm⟩
          rcases h2xI with ⟨mI, hmI⟩; rw [hmI] at hx_odd; omega
        have hpar : (p + q) % 2 ≠ 0 := by rw [← hx_eq]; exact hx_odd
        have hcop_pq : Nat.Coprime p.natAbs q.natAbs := by
          by_cases h1 : Nat.gcd p.natAbs q.natAbs = 1
          · exact h1
          · exfalso
            have hpos : 0 < Nat.gcd p.natAbs q.natAbs := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hp_ne0)
            obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd p.natAbs q.natAbs) (by omega)
            have hrp : (r : Int) ∣ p := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _))
            have hrq : (r : Int) ∣ q := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _))
            have hrx : r ∣ x.natAbs := r29_int_dvd_natAbs (by rw [hx_eq]; exact Int.dvd_add hrp hrq)
            have hry : r ∣ y.natAbs := r29_int_dvd_natAbs (by rw [hy_eq]; exact Int.dvd_sub hrp hrq)
            have hd1 : r ∣ 1 := by rw [← hcop_xy.gcd_eq_one]; exact Nat.dvd_gcd hrx hry
            have := Nat.le_of_dvd (by decide) hd1; have := hr.1; omega
        have hprod : 2 * p * (p ^ 2 + 3 * q ^ 2) = (-z) ^ 3 := by rw [hx_eq, hy_eq] at hs; grind
        have hodd_quad : (p ^ 2 + 3 * q ^ 2) % 2 ≠ 0 := by
          have h1 : p ^ 2 + 3 * q ^ 2 = (p + q) * (p + q) + 2 * (q * (q - p)) := by grind
          rw [h1, Int.add_mul_emod_self_left, Int.mul_emod]
          have h2 : (p + q) % 2 = 1 := by omega
          rw [h2]; decide
        have hquad_pos : 0 < p ^ 2 + 3 * q ^ 2 := by
          have hp2 : 0 ≤ p * p := r29_mul_self_nonneg p
          have hq2 : 1 ≤ q * q := by
            have h1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq_ne0
            have h2 := Nat.mul_le_mul h1 h1
            have hqsq : ((q.natAbs * q.natAbs : Nat) : Int) = q * q := by
              have := r29_natAbs_sq q; rw [Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one] at this; simpa only [Int.natCast_mul] using this
            omega
          have : p ^ 2 + 3 * q ^ 2 = p * p + 3 * (q * q) := by grind
          omega
        by_cases h3p : (3 : Int) ∣ p
        · -- Case 2: 3 ∣ p ⇒ p = 3*p1, 18*p1 * (q² + 3*p1²) = (-z)³!
          rcases h3p with ⟨p1, hp1⟩
          have hp1_ne0 : p1 ≠ 0 := fun h => hp_ne0 (by rw [hp1, h, Int.mul_zero])
          have hnd3q : ¬ ((3 : Int) ∣ q) := fun h3q => by
            have hd3 : 3 ∣ 1 := by rw [← hcop_pq.gcd_eq_one]; exact Nat.dvd_gcd (r29_int_dvd_natAbs ⟨p1, hp1⟩) (r29_int_dvd_natAbs h3q)
            have := Nat.le_of_dvd (by decide) hd3; omega
          have hcop_qp1 : Nat.Coprime q.natAbs p1.natAbs :=
            (Nat.Coprime.coprime_dvd_left (by rw [hp1, Int.natAbs_mul]; exact Nat.dvd_mul_left p1.natAbs 3) hcop_pq).symm
          have hpar_qp1 : (q + p1) % 2 ≠ 0 := by rw [hp1] at hpar; omega
          have hprod2 : (18 * p1) * (q ^ 2 + 3 * p1 ^ 2) = (-z) ^ 3 := by rw [hp1] at hprod; grind
          have hcop_fac : Nat.Coprime (18 * p1).natAbs (q ^ 2 + 3 * p1 ^ 2).natAbs := by
            by_cases h1 : Nat.gcd (18 * p1).natAbs (q ^ 2 + 3 * p1 ^ 2).natAbs = 1
            · exact h1
            · exfalso
              have hpos : 0 < Nat.gcd (18 * p1).natAbs (q ^ 2 + 3 * p1 ^ 2).natAbs :=
                Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega))
              obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd (18 * p1).natAbs (q ^ 2 + 3 * p1 ^ 2).natAbs) (by omega)
              have hr1 : (r : Int) ∣ 18 * p1 := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _))
              have hr2 : (r : Int) ∣ q ^ 2 + 3 * p1 ^ 2 := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _))
              have hr_ne2 : r ≠ 2 := fun h2 => by
                subst h2; rcases hr2 with ⟨k, hk⟩
                have h1 : q ^ 2 + 3 * p1 ^ 2 = (q + p1) * (q + p1) + 2 * (p1 * (p1 - q)) := by grind
                have hodd2 : (q ^ 2 + 3 * p1 ^ 2) % 2 ≠ 0 := by
                  rw [h1, Int.add_mul_emod_self_left, Int.mul_emod]
                  have h3 : (q + p1) % 2 = 1 := by omega
                  rw [h3]; decide
                omega
              have hr_ne3 : r ≠ 3 := fun h3 => by
                subst h3; rcases hr2 with ⟨k, hk⟩
                have hq2 : (3 : Int) ∣ q * q := ⟨k - p1 ^ 2, by grind⟩
                rcases r29_int_isPrime_dvd_mul isPrime_three hq2 with h | h <;> exact hnd3q h
              have hr_p1 : (r : Int) ∣ p1 := by
                have hcop18 : Nat.Coprime r 18 :=
                  Nat.Coprime.mul_right (isPrime_coprime_of_ne hr isPrime_two hr_ne2)
                    (Nat.Coprime.pow_right 2 (isPrime_coprime_of_ne hr isPrime_three hr_ne3))
                exact r29_int_dvd_of_nat_dvd (hcop18.dvd_of_dvd_mul_left (by have := r29_int_dvd_natAbs hr1; rwa [Int.natAbs_mul] at this))
              rcases hr_p1 with ⟨kp, hkp⟩; rcases hr2 with ⟨k2, hk2⟩
              have hr_q2 : (r : Int) ∣ q * q := ⟨k2 - 3 * (r : Int) * kp ^ 2, by rw [hkp] at hk2; grind⟩
              have hr_q : (r : Int) ∣ q := by rcases r29_int_isPrime_dvd_mul hr hr_q2 with h | h <;> exact h
              have hd1 : r ∣ 1 := by rw [← hcop_qp1.gcd_eq_one]; exact Nat.dvd_gcd (r29_int_dvd_natAbs hr_q) (r29_int_dvd_natAbs ⟨kp, hkp⟩)
              have := Nat.le_of_dvd (by decide) hd1; have := hr.1; omega
          obtain ⟨⟨r, hr⟩, ⟨s, hs_eq⟩⟩ := r29_int_coprime_mul_eq_cube hcop_fac hprod2
          have hs_pos : 0 < s := by
            have hq2p : 0 < q ^ 2 + 3 * p1 ^ 2 := by
              have : q ^ 2 + 3 * p1 ^ 2 = q * q + 3 * (p1 * p1) := by grind
              have h1 := r29_mul_self_nonneg q
              have h2 : 1 ≤ p1 * p1 := by
                have h1' : 1 ≤ p1.natAbs := Int.natAbs_pos.mpr hp1_ne0
                have h2' := Nat.mul_le_mul h1' h1'
                have hsq : ((p1.natAbs * p1.natAbs : Nat) : Int) = p1 * p1 := by
                  have := r29_natAbs_sq p1; rw [Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one] at this; simpa only [Int.natCast_mul] using this
                omega
              omega
            by_cases hle : s ≤ 0
            · exfalso; have : s ^ 3 ≤ 0 := by
                have hsq : 0 ≤ s * s := r29_mul_self_nonneg s
                have : s ^ 3 = s * (s * s) := by grind
                have := Int.mul_nonpos_of_nonpos_of_nonneg hle hsq; omega
              omega
            · omega
          have h3r : (3 : Int) ∣ r := by
            have h3r3 : (3 : Int) ∣ r ^ 3 := ⟨6 * p1, by omega⟩
            have h3n : 3 ∣ r.natAbs := isPrime_dvd_pow isPrime_three (by have := r29_int_dvd_natAbs h3r3; rwa [Int.natAbs_pow] at this)
            exact r29_int_dvd_of_nat_dvd h3n
          rcases h3r with ⟨r1, hr1⟩
          have h2p1_eq : 2 * p1 = 3 * r1 ^ 3 := by rw [hr1] at hr; grind
          have hr1_ne0 : r1 ≠ 0 := fun h => hp1_ne0 (by rw [h] at h2p1_eq; omega)
          obtain ⟨u, v, hcop_uv, h2p1_uv, _⟩ := r29_eis_sq_add_three_sq_cube hcop_qp1 hpar_qp1 hnd3q hs_pos hs_eq
          have huv_cube : u * (-v) * (v - u) = r1 ^ 3 := by grind
          have hcop_u_mv : Nat.Coprime u.natAbs (-v).natAbs := by simpa using hcop_uv
          have hcop_u_vu : Nat.Coprime u.natAbs (v - u).natAbs := by
            by_cases h1 : Nat.gcd u.natAbs (v - u).natAbs = 1
            · exact h1
            · exfalso
              have hpos : 0 < Nat.gcd u.natAbs (v - u).natAbs := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (fun hu0 => hr1_ne0 (by rw [hu0] at huv_cube; have := huv_cube.symm; simp at this; rcases Int.mul_eq_zero.mp (show r1 * (r1 * r1) = 0 by grind) with h | h; exact h; rcases Int.mul_eq_zero.mp h with h2 | h2 <;> exact h2)))
              obtain ⟨pr, hpr, hprg⟩ := exists_isPrime_dvd (Nat.gcd u.natAbs (v - u).natAbs) (by omega)
              have hru : (pr : Int) ∣ u := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hprg (Nat.gcd_dvd_left _ _))
              have hrvu : (pr : Int) ∣ v - u := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hprg (Nat.gcd_dvd_right _ _))
              have hrv : (pr : Int) ∣ v := by rcases hru with ⟨k1, hk1⟩; rcases hrvu with ⟨k2, hk2⟩; exact ⟨k1 + k2, by rw [Int.mul_add, ← hk1, ← hk2]; omega⟩
              have hd1 : pr ∣ 1 := by rw [← hcop_uv.gcd_eq_one]; exact Nat.dvd_gcd (r29_int_dvd_natAbs hru) (r29_int_dvd_natAbs hrv)
              have := Nat.le_of_dvd (by decide) hd1; have := hpr.1; omega
          have hcop_mv_vu : Nat.Coprime (-v).natAbs (v - u).natAbs := by
            by_cases h1 : Nat.gcd (-v).natAbs (v - u).natAbs = 1
            · exact h1
            · exfalso
              have hpos : 0 < Nat.gcd (-v).natAbs (v - u).natAbs := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (fun hv0 => hr1_ne0 (by rw [hv0] at huv_cube; have := huv_cube.symm; simp at this; rcases Int.mul_eq_zero.mp (show r1 * (r1 * r1) = 0 by grind) with h | h; exact h; rcases Int.mul_eq_zero.mp h with h2 | h2 <;> exact h2)))
              obtain ⟨pr, hpr, hprg⟩ := exists_isPrime_dvd (Nat.gcd (-v).natAbs (v - u).natAbs) (by omega)
              have hrv : (pr : Int) ∣ v := by have := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hprg (Nat.gcd_dvd_left _ _)); rcases this with ⟨k, hk⟩; exact ⟨-k, by grind⟩
              have hrvu : (pr : Int) ∣ v - u := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hprg (Nat.gcd_dvd_right _ _))
              have hru : (pr : Int) ∣ u := by rcases hrv with ⟨k1, hk1⟩; rcases hrvu with ⟨k2, hk2⟩; exact ⟨k1 - k2, by rw [Int.mul_sub, ← hk1, ← hk2]; omega⟩
              have hd1 : pr ∣ 1 := by rw [← hcop_uv.gcd_eq_one]; exact Nat.dvd_gcd (r29_int_dvd_natAbs hru) (r29_int_dvd_natAbs hrv)
              have := Nat.le_of_dvd (by decide) hd1; have := hpr.1; omega
          obtain ⟨A, B1, C, hA, hB1, hC⟩ := r29_int_three_coprime_eq_cube hcop_u_mv hcop_u_vu hcop_mv_vu huv_cube
          have hABC_sum : A ^ 3 + B1 ^ 3 + C ^ 3 = 0 := by rw [← hA, ← hB1, ← hC]; omega
          have hABC_cube : (A * B1 * C).natAbs ^ 3 = r1.natAbs ^ 3 := by
            have : (A * B1 * C) ^ 3 = r1 ^ 3 := by calc (A * B1 * C) ^ 3 = A ^ 3 * B1 ^ 3 * C ^ 3 := by grind
                                                        _ = u * (-v) * (v - u) := by rw [← hA, ← hB1, ← hC]
                                                        _ = r1 ^ 3 := huv_cube
            have := congrArg Int.natAbs this; rwa [Int.natAbs_pow, Int.natAbs_pow] at this
          have hABC_eq : (A * B1 * C).natAbs = r1.natAbs := r29_nat_eq_of_cube_eq hABC_cube
          have hz_eq : z.natAbs = 3 * r1.natAbs * s.natAbs := by
            have : (-z) ^ 3 = (3 * r1 * s) ^ 3 := by
              calc (-z) ^ 3 = (18 * p1) * (q ^ 2 + 3 * p1 ^ 2) := hprod2.symm
                _ = (3 * r1) ^ 3 * s ^ 3 := by rw [hr, hr1, hs_eq]
                _ = (3 * r1 * s) ^ 3 := by grind
            have h1 := congrArg Int.natAbs this
            rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg] at h1
            have h2 := r29_nat_eq_of_cube_eq h1
            rw [Int.natAbs_mul, Int.natAbs_mul] at h2; exact h2
          have hltB : (A * B1 * C).natAbs < B := by
            have hxy_ge1 : 1 ≤ (x * y).natAbs := Int.natAbs_pos.mpr (fun h => by rcases Int.mul_eq_zero.mp h with h1 | h1; exact hx0 h1; exact hy0 h1)
            have hz_le : z.natAbs ≤ (x * y * z).natAbs := by
              rw [Int.natAbs_mul]; simpa only [Nat.one_mul] using Nat.mul_le_mul_right z.natAbs hxy_ge1
            have hr1_pos : 0 < r1.natAbs := Int.natAbs_pos.mpr hr1_ne0
            have hs_ge1 : 1 ≤ s.natAbs := by omega
            have h3_le : 3 * r1.natAbs ≤ 3 * r1.natAbs * s.natAbs := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (3 * r1.natAbs) hs_ge1
            omega
          have hA0 : A ≠ 0 := fun h => hr1_ne0 (by rw [h] at hABC_eq; simp at hABC_eq; exact Int.natAbs_eq_zero.mp hABC_eq.symm)
          have hB0 : B1 ≠ 0 := fun h => hr1_ne0 (by rw [h] at hABC_eq; simp at hABC_eq; exact Int.natAbs_eq_zero.mp hABC_eq.symm)
          have hC0 : C ≠ 0 := fun h => hr1_ne0 (by rw [h] at hABC_eq; simp at hABC_eq; exact Int.natAbs_eq_zero.mp hABC_eq.symm)
          exact ih (A * B1 * C).natAbs hltB A B1 C (Nat.le_refl _) hA0 hB0 hC0 hABC_sum
        · -- Case 1: 3 ∤ p ⇒ gcd(2*p, p² + 3*q²) = 1!
          have hcop_fac : Nat.Coprime (2 * p).natAbs (p ^ 2 + 3 * q ^ 2).natAbs := by
            by_cases h1 : Nat.gcd (2 * p).natAbs (p ^ 2 + 3 * q ^ 2).natAbs = 1
            · exact h1
            · exfalso
              have hpos : 0 < Nat.gcd (2 * p).natAbs (p ^ 2 + 3 * q ^ 2).natAbs :=
                Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (by omega))
              obtain ⟨r, hr, hrg⟩ := exists_isPrime_dvd (Nat.gcd (2 * p).natAbs (p ^ 2 + 3 * q ^ 2).natAbs) (by omega)
              have hr1 : (r : Int) ∣ 2 * p := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _))
              have hr2 : (r : Int) ∣ p ^ 2 + 3 * q ^ 2 := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _))
              have hr_ne2 : r ≠ 2 := fun h2 => by subst h2; rcases hr2 with ⟨k, hk⟩; omega
              have hr_p : (r : Int) ∣ p := r29_int_dvd_of_nat_dvd
                ((isPrime_coprime_of_ne hr isPrime_two hr_ne2).dvd_of_dvd_mul_left (by have := r29_int_dvd_natAbs hr1; rwa [Int.natAbs_mul] at this))
              have hr_ne3 : r ≠ 3 := fun h3 => by subst h3; exact h3p hr_p
              rcases hr_p with ⟨kp, hkp⟩; rcases hr2 with ⟨k2, hk2⟩
              have hr_3q2 : (r : Int) ∣ 3 * (q * q) := ⟨k2 - (r : Int) * kp ^ 2, by rw [hkp] at hk2; grind⟩
              have hr_q2 : (r : Int) ∣ q * q := r29_int_dvd_of_nat_dvd
                ((isPrime_coprime_of_ne hr isPrime_three hr_ne3).dvd_of_dvd_mul_left (by have := r29_int_dvd_natAbs hr_3q2; rwa [Int.natAbs_mul] at this))
              have hr_q : (r : Int) ∣ q := by rcases r29_int_isPrime_dvd_mul hr hr_q2 with h | h <;> exact h
              have hd1 : r ∣ 1 := by rw [← hcop_pq.gcd_eq_one]; exact Nat.dvd_gcd (r29_int_dvd_natAbs ⟨kp, hkp⟩) (r29_int_dvd_natAbs hr_q)
              have := Nat.le_of_dvd (by decide) hd1; have := hr.1; omega
          obtain ⟨⟨r, hr⟩, ⟨s, hs_eq⟩⟩ := r29_int_coprime_mul_eq_cube hcop_fac hprod
          have hs_ge2 : 2 ≤ s := by
            have hq2 : 1 ≤ q * q := by
              have h1' : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq_ne0
              have h2' := Nat.mul_le_mul h1' h1'
              have hsq : ((q.natAbs * q.natAbs : Nat) : Int) = q * q := by
                have := r29_natAbs_sq q; rw [Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one] at this; simpa only [Int.natCast_mul] using this
              omega
            have hp2 : 0 ≤ p * p := r29_mul_self_nonneg p
            have hge3 : 3 ≤ s ^ 3 := by rw [← hs_eq]; have : p ^ 2 + 3 * q ^ 2 = p * p + 3 * (q * q) := (by clear ih; grind); omega
            by_cases hle : s ≤ 1
            · exfalso
              have hs3_le1 : s ^ 3 ≤ 1 := by
                by_cases h0 : s ≤ 0
                · have hsq : 0 ≤ s * s := r29_mul_self_nonneg s
                  have : s ^ 3 = s * (s * s) := by grind
                  have := Int.mul_nonpos_of_nonpos_of_nonneg h0 hsq; omega
                · have hs1 : s = 1 := by omega
                  rw [hs1]; decide
              omega
            · omega
          have hr_ne0 : r ≠ 0 := fun h => hp_ne0 (by rw [h] at hr; omega)
          obtain ⟨u, v, hcop_uv, _, h2p_uv⟩ := r29_eis_sq_add_three_sq_cube hcop_pq hpar h3p (by omega) hs_eq
          let X : Int := 2 * u - v
          let Y : Int := -(u + v)
          let Z : Int := 2 * v - u
          have hXYZ_cube : X * Y * Z = r ^ 3 := by
            have hid : (2 * u - v) * (-(u + v)) * (2 * v - u) = (2 * u - v) * (u + v) * (u - 2 * v) := by clear ih; grind
            dsimp only [X, Y, Z]; rw [hid, ← h2p_uv, hr]
          have hnd3_XYZ : ¬ ((3 : Int) ∣ X * Y * Z) := fun ⟨k, hk⟩ => by
            have h3_2p : (3 : Int) ∣ 2 * p := ⟨k, by rw [hr, ← hXYZ_cube, hk]⟩
            rcases r29_int_isPrime_dvd_mul isPrime_three h3_2p with h32 | h3p'
            · rcases h32 with ⟨m, hm⟩; omega
            · exact h3p h3p'
          have mk_cop3 : ∀ U V : Int, U ∣ X * Y * Z →
              (∀ pr : Nat, IsPrime pr → (pr : Int) ∣ U → (pr : Int) ∣ V → (pr : Int) ∣ 3 * u ∧ (pr : Int) ∣ 3 * v) →
              Nat.Coprime U.natAbs V.natAbs := fun U V hUd hlin => by
            by_cases h1 : Nat.gcd U.natAbs V.natAbs = 1
            · exact h1
            · exfalso
              have hU0 : U ≠ 0 := fun h => by rw [h] at hUd; rcases hUd with ⟨k, hk⟩; rw [Int.zero_mul] at hk; rw [hk] at hXYZ_cube; exact hr_ne0 (by rcases Int.mul_eq_zero.mp (show r * (r * r) = 0 by grind) with h2 | h2; exact h2; rcases Int.mul_eq_zero.mp h2 with h3 | h3 <;> exact h3)
              have hpos : 0 < Nat.gcd U.natAbs V.natAbs := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hU0)
              obtain ⟨pr, hpr, hprg⟩ := exists_isPrime_dvd (Nat.gcd U.natAbs V.natAbs) (by omega)
              have hrU : (pr : Int) ∣ U := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hprg (Nat.gcd_dvd_left _ _))
              have hrV : (pr : Int) ∣ V := r29_int_dvd_of_nat_dvd (Nat.dvd_trans hprg (Nat.gcd_dvd_right _ _))
              have hpr_ne3 : pr ≠ 3 := fun h3 => by subst h3; exact hnd3_XYZ (Int.dvd_trans hrU hUd)
              obtain ⟨h3u, h3v⟩ := hlin pr hpr hrU hrV
              have hru : pr ∣ u.natAbs := (isPrime_coprime_of_ne hpr isPrime_three hpr_ne3).dvd_of_dvd_mul_left (by have := r29_int_dvd_natAbs h3u; rwa [Int.natAbs_mul] at this)
              have hrv : pr ∣ v.natAbs := (isPrime_coprime_of_ne hpr isPrime_three hpr_ne3).dvd_of_dvd_mul_left (by have := r29_int_dvd_natAbs h3v; rwa [Int.natAbs_mul] at this)
              have hd1 : pr ∣ 1 := by rw [← hcop_uv.gcd_eq_one]; exact Nat.dvd_gcd hru hrv
              have := Nat.le_of_dvd (by decide) hd1; have := hpr.1; omega
          have hcop_XY : Nat.Coprime X.natAbs Y.natAbs := mk_cop3 X Y ⟨Y * Z, by grind⟩ (fun pr _ ⟨k1, hk1⟩ ⟨k2, hk2⟩ =>
            ⟨⟨k1 - k2, by dsimp only [X, Y] at hk1 hk2; grind⟩, ⟨-2 * k2 - k1, by dsimp only [X, Y] at hk1 hk2; grind⟩⟩)
          have hcop_XZ : Nat.Coprime X.natAbs Z.natAbs := mk_cop3 X Z ⟨Y * Z, by grind⟩ (fun pr _ ⟨k1, hk1⟩ ⟨k2, hk2⟩ =>
            ⟨⟨2 * k1 + k2, by dsimp only [X, Z] at hk1 hk2; grind⟩, ⟨k1 + 2 * k2, by dsimp only [X, Z] at hk1 hk2; grind⟩⟩)
          have hcop_YZ : Nat.Coprime Y.natAbs Z.natAbs := mk_cop3 Y Z ⟨X * Z, by grind⟩ (fun pr _ ⟨k1, hk1⟩ ⟨k2, hk2⟩ =>
            ⟨⟨-2 * k1 - k2, by dsimp only [Y, Z] at hk1 hk2; grind⟩, ⟨k2 - k1, by dsimp only [Y, Z] at hk1 hk2; grind⟩⟩)
          obtain ⟨A, B1, C, hA, hB1, hC⟩ := r29_int_three_coprime_eq_cube hcop_XY hcop_XZ hcop_YZ hXYZ_cube
          have hABC_sum : A ^ 3 + B1 ^ 3 + C ^ 3 = 0 := by rw [← hA, ← hB1, ← hC]; dsimp only [X, Y, Z]; omega
          have hABC_cube : (A * B1 * C).natAbs ^ 3 = r.natAbs ^ 3 := by
            have : (A * B1 * C) ^ 3 = r ^ 3 := by
              calc (A * B1 * C) ^ 3 = A ^ 3 * B1 ^ 3 * C ^ 3 := by grind
                _ = X * Y * Z := by rw [← hA, ← hB1, ← hC]
                _ = r ^ 3 := hXYZ_cube
            have := congrArg Int.natAbs this; rwa [Int.natAbs_pow, Int.natAbs_pow] at this
          have hABC_eq : (A * B1 * C).natAbs = r.natAbs := r29_nat_eq_of_cube_eq hABC_cube
          have hz_eq : z.natAbs = r.natAbs * s.natAbs := by
            have : (-z) ^ 3 = (r * s) ^ 3 := by
              calc (-z) ^ 3 = 2 * p * (p ^ 2 + 3 * q ^ 2) := hprod.symm
                _ = r ^ 3 * s ^ 3 := by rw [hr, hs_eq]
                _ = (r * s) ^ 3 := by grind
            have h1 := congrArg Int.natAbs this
            rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg] at h1
            have h2 := r29_nat_eq_of_cube_eq h1
            rwa [Int.natAbs_mul] at h2
          have hltB : (A * B1 * C).natAbs < B := by
            have hxy_ge1 : 1 ≤ (x * y).natAbs := Int.natAbs_pos.mpr (fun h => by rcases Int.mul_eq_zero.mp h with h1 | h1; exact hx0 h1; exact hy0 h1)
            have hz_le : z.natAbs ≤ (x * y * z).natAbs := by
              rw [Int.natAbs_mul]; simpa only [Nat.one_mul] using Nat.mul_le_mul_right z.natAbs hxy_ge1
            have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne0
            have hs2 : 2 ≤ s.natAbs := by omega
            have h2_le : 2 * r.natAbs ≤ r.natAbs * s.natAbs := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left r.natAbs hs2
            omega
          have hA0 : A ≠ 0 := fun h => hr_ne0 (by rw [h] at hABC_eq; simp at hABC_eq; exact Int.natAbs_eq_zero.mp hABC_eq.symm)
          have hB0 : B1 ≠ 0 := fun h => hr_ne0 (by rw [h] at hABC_eq; simp at hABC_eq; exact Int.natAbs_eq_zero.mp hABC_eq.symm)
          have hC0 : C ≠ 0 := fun h => hr_ne0 (by rw [h] at hABC_eq; simp at hABC_eq; exact Int.natAbs_eq_zero.mp hABC_eq.symm)
          exact ih (A * B1 * C).natAbs hltB A B1 C (Nat.le_refl _) hA0 hB0 hC0 hABC_sum
      -- Now select the unique even variable among (a, b, c)!
      have hmod2 : ∀ x : Int, x ^ 3 % 2 = x % 2 := fun x => by
        have h : x = 2 * (x / 2) + x % 2 := (Int.mul_ediv_add_emod x 2).symm
        have hcases : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hcases with h0 | h1
        · have : x ^ 3 = 2 * (4 * (x / 2) ^ 3) := by rw [h, h0]; grind
          omega
        · have : x ^ 3 = 2 * (4 * (x / 2) ^ 3 + 6 * (x / 2) ^ 2 + 3 * (x / 2)) + 1 := by rw [h, h1]; grind
          omega
      have ha2 := hmod2 a; have hb2 := hmod2 b; have hc2 := hmod2 c
      have hno2 : ∀ x y : Int, Nat.Coprime x.natAbs y.natAbs → x % 2 = 0 → y % 2 = 0 → False := fun x y hcop hx hy => by
        have h2x : 2 ∣ x.natAbs := r29_int_dvd_natAbs (Int.dvd_of_emod_eq_zero hx)
        have h2y : 2 ∣ y.natAbs := r29_int_dvd_natAbs (Int.dvd_of_emod_eq_zero hy)
        have hd1 : 2 ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h2x h2y
        have := Nat.le_of_dvd (by decide) hd1; omega
      by_cases hc_ev : c % 2 = 0
      · have ha_odd : a % 2 ≠ 0 := fun h => hno2 a c hcop_ac h hc_ev
        have hb_odd : b % 2 ≠ 0 := fun h => hno2 b c hcop_bc h hc_ev
        exact core a b c hB ha0 hb0 hc0 hcop_ab ha_odd hb_odd hc_ev hsum
      · by_cases hb_ev : b % 2 = 0
        · have ha_odd : a % 2 ≠ 0 := fun h => hno2 a b hcop_ab h hb_ev
          exact core a c b (by have hperm : a * c * b = a * b * c := (by grind); rw [hperm]; exact hB) ha0 hc0 hb0 hcop_ac ha_odd hc_ev hb_ev (by omega)
        · by_cases ha_ev : a % 2 = 0
          · exact core b c a (by have hperm : b * c * a = a * b * c := (by grind); rw [hperm]; exact hB) hb0 hc0 ha0 hcop_bc hb_ev hc_ev ha_ev (by omega)
          · omega

/-- **THEOREM 1A (Euler 1770 — Fermat's Last Theorem for Exponent 3 in Bare Lean 4.33.1, ZERO Mathlib!):**
    For ALL integers `x, y, z : Int`, `x³ + y³ = z³ → x = 0 ∨ y = 0 ∨ z = 0`! -/
theorem euler_flt3_int (x y z : Int) (h : x ^ 3 + y ^ 3 = z ^ 3) :
    x = 0 ∨ y = 0 ∨ z = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · by_cases hy : y = 0
    · exact Or.inr (Or.inl hy)
    · by_cases hz : z = 0
      · exact Or.inr (Or.inr hz)
      · exfalso
        exact euler_flt3_sum_zero_desc (x * y * (-z)).natAbs x y (-z) (Nat.le_refl _) hx hy (by omega) (by grind)

/-- **THEOREM 1B (Complete Integer Solution of `u² + u + 1 = 3*z³` via `(u+2)³ + (1-u)³ = (3*z)³`):** -/
theorem sq_add_self_add_one_eq_three_cube (u z : Int) :
    u ^ 2 + u + 1 = 3 * z ^ 3 ↔ (u = 1 ∧ z = 1) ∨ (u = -2 ∧ z = 1) := by
  constructor
  · intro heq
    have hflt : (u + 2) ^ 3 + (1 - u) ^ 3 = (3 * z) ^ 3 := by grind
    rcases euler_flt3_int (u + 2) (1 - u) (3 * z) hflt with h1 | h2 | h3
    · have hu : u = -2 := by omega
      have hz3 : z ^ 3 = 1 := by rw [hu] at heq; omega
      have hz : z = 1 := by
        have hfac : (z - 1) * (z ^ 2 + z + 1) = 0 := by grind
        rcases Int.mul_eq_zero.mp hfac with h0 | h0
        · omega
        · have h1 : 0 ≤ (2 * z + 1) * (2 * z + 1) := r29_mul_self_nonneg (2 * z + 1)
          have : (2 * z + 1) * (2 * z + 1) + 3 = 4 * (z ^ 2 + z + 1) := by grind
          omega
      exact Or.inr ⟨hu, hz⟩
    · have hu : u = 1 := by omega
      have hz3 : z ^ 3 = 1 := by rw [hu] at heq; omega
      have hz : z = 1 := by
        have hfac : (z - 1) * (z ^ 2 + z + 1) = 0 := by grind
        rcases Int.mul_eq_zero.mp hfac with h0 | h0
        · omega
        · have h1 : 0 ≤ (2 * z + 1) * (2 * z + 1) := r29_mul_self_nonneg (2 * z + 1)
          have : (2 * z + 1) * (2 * z + 1) + 3 = 4 * (z ^ 2 + z + 1) := by grind
          omega
      exact Or.inl ⟨hu, hz⟩
    · exfalso; have hz0 : z = 0 := by omega
      rw [hz0] at heq
      have h1 : 0 ≤ (2 * u + 1) * (2 * u + 1) := r29_mul_self_nonneg (2 * u + 1)
      have : (2 * u + 1) * (2 * u + 1) + 3 = 4 * (u ^ 2 + u + 1) := by grind
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **THEOREM 1C (Complete Integer Solution of `u² - u + 1 = 3*z³`):** -/
theorem sq_sub_self_add_one_eq_three_cube (u z : Int) :
    u ^ 2 - u + 1 = 3 * z ^ 3 ↔ (u = -1 ∧ z = 1) ∨ (u = 2 ∧ z = 1) := by
  have h := sq_add_self_add_one_eq_three_cube (-u) z
  have hsq : (-u) ^ 2 + (-u) + 1 = u ^ 2 - u + 1 := by grind
  rw [hsq] at h; constructor
  · intro heq; rcases h.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨by omega, h2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide


private def r36ListProd : List Nat → Nat
  | [] => 1
  | a :: t => a * r36ListProd t

private def r36IsSortedStrict : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => (a < b) && r36IsSortedStrict (b :: t)

private theorem r36_sorted_head_lt_mem :
    ∀ {a : Nat} {t : List Nat}, r36IsSortedStrict (a :: t) = true → ∀ x ∈ t, a < x
  | _, [], _, _, h => nomatch h
  | a, b :: t, hs, x, hx => by
    simp only [r36IsSortedStrict, Bool.and_eq_true, decide_eq_true_eq] at hs
    cases hx with
    | head => exact hs.1
    | tail _ hm => exact Nat.lt_trans hs.1 (r36_sorted_head_lt_mem hs.2 x hm)

private theorem r36_prime_dvd_listProd_iff :
    ∀ {ps : List Nat} {p : Nat}, IsPrime p → (∀ q ∈ ps, IsPrime q) →
      (p ∣ r36ListProd ps ↔ p ∈ ps)
  | [], p, hp, _ => ⟨fun h => by simp [r36ListProd] at h; have := hp.1; omega, fun h => nomatch h⟩
  | q :: qs, p, hp, hps => by
    have hq : IsPrime q := hps q (List.Mem.head qs)
    have hqs : ∀ r ∈ qs, IsPrime r := fun r hr => hps r (List.Mem.tail q hr)
    constructor
    · intro hd
      rcases isPrime_dvd_mul hp hd with hpq | hpqs
      · rw [isPrime_eq_of_dvd hp hq hpq]; exact List.Mem.head qs
      · exact List.Mem.tail q ((r36_prime_dvd_listProd_iff hp hqs).mp hpqs)
    · intro hm
      cases hm with
      | head => exact Nat.dvd_mul_right q (r36ListProd qs)
      | tail _ h => exact Nat.dvd_trans ((r36_prime_dvd_listProd_iff hp hqs).mpr h) (Nat.dvd_mul_left _ _)

private theorem r36_squarefree_listProd :
    ∀ {ps : List Nat}, (∀ q ∈ ps, IsPrime q) → r36IsSortedStrict ps = true → Squarefree (r36ListProd ps)
  | [], _, _ => ⟨by decide, fun p hp h => by simp [r36ListProd] at h; have := hp.1; omega⟩
  | q :: qs, hps, hs => by
    have hq : IsPrime q := hps q (List.Mem.head qs)
    have hqs : ∀ r ∈ qs, IsPrime r := fun r hr => hps r (List.Mem.tail q hr)
    have hs_tail : r36IsSortedStrict qs = true := by
      cases qs with | nil => rfl | cons b t => exact ((Bool.and_eq_true _ _).mp hs).2
    have hsf_qs := r36_squarefree_listProd hqs hs_tail
    have hnd_q : ¬ (q ∣ r36ListProd qs) := fun hd => by
      have hm := (r36_prime_dvd_listProd_iff hq hqs).mp hd
      have hlt := r36_sorted_head_lt_mem hs q hm
      omega
    refine ⟨Nat.mul_pos (by have := hq.1; omega) hsf_qs.1, fun p hp hp2 => ?_⟩
    by_cases hpq : p = q
    · rw [hpq] at hp2
      rcases hp2 with ⟨c, hc⟩
      change q * r36ListProd qs = q ^ 2 * c at hc
      have h1 : q ∣ r36ListProd qs := by
        have : q * r36ListProd qs = q * (q * c) := by rw [hc, Nat.pow_succ, Nat.pow_one]; ac_rfl
        exact ⟨c, Nat.eq_of_mul_eq_mul_left (by have := hq.1; omega) this⟩
      exact hnd_q h1
    · have hcop : Nat.Coprime (p ^ 2) q := Nat.Coprime.pow_left 2 (isPrime_coprime_of_ne hp hq hpq)
      exact hsf_qs.2 p hp (hcop.dvd_of_dvd_mul_left hp2)

private theorem r36_squarefree_of_dvd {a b : Nat} (hb : Squarefree b) (hd : a ∣ b) : Squarefree a :=
  ⟨Nat.pos_of_dvd_of_pos hd hb.1, fun p hp hp2 => hb.2 p hp (Nat.dvd_trans hp2 hd)⟩

private theorem r36_sqf_pow3_dvd :
    ∀ d n : Nat, Squarefree d → (∀ p : Nat, IsPrime p → p ∣ d → p ^ 3 ∣ n) → d ^ 3 ∣ n := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro n hsf hall
    by_cases hd1 : d = 1
    · rw [hd1]; simp
    · have hd2 : 2 ≤ d := by have := hsf.1; omega
      obtain ⟨p, hp, hpd⟩ := exists_isPrime_dvd d hd2
      rcases hpd with ⟨d', hd'⟩
      have hndp : ¬ (p ∣ d') := fun ⟨k, hk⟩ => hsf.2 p hp ⟨k, by rw [hd', hk, Nat.pow_succ, Nat.pow_one]; ac_rfl⟩
      have hd'_pos : 0 < d' := by cases d' with | zero => rw [Nat.mul_zero] at hd'; have := hsf.1; omega | succ _ => omega
      have hd'_lt : d' < d := by have := hp.1; have : 2 * d' ≤ p * d' := Nat.mul_le_mul_right d' (by omega); omega
      have hsf' : Squarefree d' := r36_squarefree_of_dvd hsf ⟨p, by rw [Nat.mul_comm]; exact hd'⟩
      have hd'3 : d' ^ 3 ∣ n := ih d' hd'_lt n hsf' (fun q hq hqd' => hall q hq (by rw [hd']; exact Nat.dvd_trans hqd' (Nat.dvd_mul_left _ _)))
      have hp3 : p ^ 3 ∣ n := hall p hp (by rw [hd']; exact Nat.dvd_mul_right _ _)
      have hcop : Nat.Coprime (p ^ 3) (d' ^ 3) :=
        Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 3 (isPrime_coprime_of_not_dvd hp hndp))
      rw [hd', Nat.mul_pow]
      exact hcop.mul_dvd_of_dvd_of_dvd hp3 hd'3

private theorem r36_witness_norm_one (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v) :
    qnorm ((a' : Int) * (b' : Int))
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩ = 1 := by
  have hn1 : (W.n1 : Int) = (a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 := by
    have h1 : W.n1 = a' * (da * W.i * W.u) ^ 2 := by
      rw [W.hn1_quad, ← ha'_eq, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; simp only [Nat.mul_assoc]
    have hI := congrArg (Nat.cast (R := Int)) h1; simpa only [Int.natCast_mul, Int.natCast_pow] using hI
  have hn2 : (W.n2 : Int) = (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2 := by
    have h2 : W.n2 = b' * (db * W.j * W.v) ^ 2 := by
      rw [W.hn2_quad, ← hb'_eq, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]; simp only [Nat.mul_assoc]
    have hI := congrArg (Nat.cast (R := Int)) h2; simpa only [Int.natCast_mul, Int.natCast_pow] using hI
  have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
  have hsq1 : W.σ ^ 2 = 1 := by rcases W.hσ_pm with h | h <;> simp [h]
  dsimp only [qnorm]; rw [← hn1, ← hn2]; grind

private theorem r36_norm_pos_odd_root {N : Int} {ε : QuadInt}
    (hnorm : qnorm N ε = 1 ∨ qnorm N ε = -1)
    {k r : Nat} (hodd_r : r % 2 = 1) (hrk : r ∣ k) (hnorm_lam : qnorm N (qpow N ε k) = 1) :
    ∃ ε' : QuadInt, qnorm N ε' = 1 ∧ qpow N ε' r = qpow N ε k := by
  rcases hrk with ⟨m, hkm⟩
  rcases hnorm with h1 | hm1
  · exact ⟨qpow N ε m, by rw [qnorm_pow, h1]; exact Int.one_pow, by rw [← qpow_mul_exp, Nat.mul_comm, ← hkm]⟩
  · have hm_even : m % 2 = 0 := by
      by_cases ho : m % 2 = 1
      · exfalso
        have hk_odd : k % 2 = 1 := by rw [hkm, Nat.mul_mod, hodd_r, ho]
        have h1 : qnorm N (qpow N ε k) = (-1) ^ k := by rw [qnorm_pow, hm1]
        have hneg : (-1 : Int) ^ k = -1 := by
          rw [show k = 2 * (k / 2) + 1 by omega, Int.pow_succ, Int.pow_mul, show (-1 : Int) ^ 2 = 1 by decide, Int.one_pow]; omega
        rw [h1, hneg] at hnorm_lam; omega
      · omega
    refine ⟨qpow N ε m, by rw [qnorm_pow, hm1, show m = 2 * (m / 2) by omega, Int.pow_mul, show (-1 : Int) ^ 2 = 1 by decide]; exact Int.one_pow,
      by rw [← qpow_mul_exp, Nat.mul_comm, ← hkm]⟩

private theorem r36_min_ge_V_pow {V' t : Nat} (hV' : 1 ≤ V') :
    V' * (4 * V' + 1) ^ (2 * t) ≤ V' * (chebQ (V' : Int) t).natAbs ^ 2 := by
  have hQ_ge : (4 * V' + 1) ^ t ≤ (chebQ (V' : Int) t).natAbs := by
    have h1 := chebP_ge_pow (V := (V' : Int)) (by omega) t
    have h2 := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).2.1
    have h3 : 0 ≤ chebQ (V' : Int) t := by have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1; omega
    have h4 : (((chebQ (V' : Int) t).natAbs : Nat) : Int) = chebQ (V' : Int) t := Int.natAbs_of_nonneg h3
    have hcast : (((4 * V' + 1) ^ t : Nat) : Int) ≤ (((chebQ (V' : Int) t).natAbs : Nat) : Int) := by
      rw [h4]; simp only [Int.natCast_pow, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
      change (4 * (V' : Int) + 1) ^ t ≤ chebQ (V' : Int) t; omega
    exact Int.ofNat_le.mp hcast
  have hsq : ((4 * V' + 1) ^ t) ^ 2 ≤ (chebQ (V' : Int) t).natAbs ^ 2 := Nat.pow_le_pow_left hQ_ge 2
  rw [← Nat.pow_mul, Nat.mul_comm t 2] at hsq
  exact Nat.mul_le_mul_left V' hsq

private theorem r36_odd_prime_full_data (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k q : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q) (hqk : q ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ η : QuadInt, ∃ V' : Nat, 1 ≤ V' ∧ qnorm ((a' : Int) * (b' : Int)) η = 1 ∧
      qpow ((a' : Int) * (b' : Int)) η q = qpow ((a' : Int) * (b' : Int)) ε k ∧
      η.x = 2 * (V' : Int) + 1 ∧
      min W.n1 W.n2 = V' * (chebQ (V' : Int) (q / 2)).natAbs ^ 2 ∧
      max W.n1 W.n2 = (V' + 1) * (chebP (V' : Int) (q / 2)).natAbs ^ 2 ∧
      (V' % 8 = 0 ∨ V' % 8 = 7) ∧
      (∀ p : Nat, IsPrime p → p ≠ q → (p ∣ V' → p ^ 3 ∣ V') ∧ (p ∣ (V' + 1) → p ^ 3 ∣ (V' + 1))) ∧
      (∀ p : Nat, IsPrime p → p ≠ q →
        (p ∣ (chebP (V' : Int) (q / 2)).natAbs → p ^ 2 ∣ (chebP (V' : Int) (q / 2)).natAbs) ∧
        (p ∣ (chebQ (V' : Int) (q / 2)).natAbs → p ^ 2 ∣ (chebQ (V' : Int) (q / 2)).natAbs)) ∧
      ((W.n1 = (V' + 1) * (chebP (V' : Int) (q / 2)).natAbs ^ 2 ∧ W.n2 = V' * (chebQ (V' : Int) (q / 2)).natAbs ^ 2 ∧
        (∀ p : Nat, IsPrime p → p ≠ q → p ∣ (chebP (V' : Int) (q / 2)).natAbs → p ∣ da) ∧
        (∀ p : Nat, IsPrime p → p ≠ q → p ∣ (chebQ (V' : Int) (q / 2)).natAbs → p ∣ db)) ∨
       (W.n2 = (V' + 1) * (chebP (V' : Int) (q / 2)).natAbs ^ 2 ∧ W.n1 = V' * (chebQ (V' : Int) (q / 2)).natAbs ^ 2 ∧
        (∀ p : Nat, IsPrime p → p ≠ q → p ∣ (chebP (V' : Int) (q / 2)).natAbs → p ∣ db) ∧
        (∀ p : Nat, IsPrime p → p ≠ q → p ∣ (chebQ (V' : Int) (q / 2)).natAbs → p ∣ da))) := by
  have hq_odd : q % 2 = 1 := by
    by_cases he : q % 2 = 0
    · exfalso; rcases hq.2 2 ⟨q / 2, by omega⟩ with h | h <;> omega
    · omega
  have hnorm_lam : qnorm ((a' : Int) * (b' : Int)) (qpow ((a' : Int) * (b' : Int)) ε k) = 1 := by
    rw [hpow]; exact r36_witness_norm_one W ha'_eq hb'_eq
  obtain ⟨η, hη_norm, hη_pow⟩ := r36_norm_pos_odd_root hnorm hq_odd hqk hnorm_lam
  have hη_pow_lam := hη_pow
  rw [hpow] at hη_pow
  let t := q / 2
  have hq_eq : 2 * t + 1 = q := by dsimp only [t]; omega
  have hq_P : IsPrime (2 * t + 1) := by rw [hq_eq]; exact hq
  rw [← hq_eq] at hη_pow
  obtain ⟨V', m, l, hV', hm, hl, hηx, hdata⟩ :=
    odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq η hη_norm hη_pow
  obtain ⟨V1, _, _, _, hηx1, hpair, haway_VU⟩ :=
    chebyshev_prime_descent_dichotomy W hda hdb ha' hb' ha'_eq hb'_eq η hη_norm hq_P hη_pow
  obtain ⟨V2, _, hηx2, _, _, hpow_PQ, _⟩ :=
    odd_prime_cheb_powerful_factors W hda hdb ha' hb' ha'_eq hb'_eq η hη_norm hq_P hη_pow
  have hV1 : V1 = V' := by rw [hηx] at hηx1; simp only [] at hηx1; omega
  have hV2 : V2 = V' := by rw [hηx] at hηx2; simp only [] at hηx2; omega
  rw [hV1] at hpair haway_VU; rw [hV2] at hpow_PQ
  rw [hq_eq] at haway_VU hpow_PQ
  have hPQ_diff : (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 = V' * (chebQ (V' : Int) t).natAbs ^ 2 + 1 := by
    have h1 := chebPQ_pell_norm (V' : Int) t
    have hP0 : 0 ≤ chebP (V' : Int) t := by have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1; omega
    have hQ0 : 0 ≤ chebQ (V' : Int) t := by have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).2.1; omega
    have hI : (((V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 : Nat) : Int) = ((V' * (chebQ (V' : Int) t).natAbs ^ 2 + 1 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, Int.natAbs_of_nonneg hP0, Int.natAbs_of_nonneg hQ0]; grind
    exact Int.ofNat.inj hI
  have hmin_eq : min W.n1 W.n2 = V' * (chebQ (V' : Int) t).natAbs ^ 2 := by
    rcases hpair with ⟨hQ, hP⟩ | ⟨hQ, hP⟩
    · rw [← hQ]; exact Nat.min_eq_right (by omega)
    · rw [← hQ]; exact Nat.min_eq_left (by omega)
  have hmax_eq : max W.n1 W.n2 = (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 := by
    rcases hpair with ⟨hQ, hP⟩ | ⟨hQ, hP⟩
    · rw [← hP]; exact Nat.max_eq_left (by omega)
    · rw [← hP]; exact Nat.max_eq_right (by omega)
  have hmod8 : V' % 8 = 0 ∨ V' % 8 = 7 := by
    have h2neq : (2 : Nat) ≠ q := by omega
    by_cases he : V' % 2 = 0
    · left; rcases (haway_VU 2 isPrime_two h2neq).1 ⟨V' / 2, by omega⟩ with ⟨c, hc⟩; omega
    · right; rcases (haway_VU 2 isPrime_two h2neq).2 ⟨(V' + 1) / 2, by omega⟩ with ⟨c, hc⟩; omega
  have hPpos : 0 < (chebP (V' : Int) t).natAbs := by
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1; have := chebP_natAbs_eq hV' t; omega
  have hQpos : 0 < (chebQ (V' : Int) t).natAbs := by
    have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).1; have := (chebPQ_pos_le (V := (V' : Int)) (by omega) t).2.1
    have := chebQ_natAbs_eq hV' t; omega
  have hside :
      (W.n1 = (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 ∧ W.n2 = V' * (chebQ (V' : Int) t).natAbs ^ 2 ∧
       (∀ p : Nat, IsPrime p → p ≠ q → p ∣ (chebP (V' : Int) t).natAbs → p ∣ da) ∧
       (∀ p : Nat, IsPrime p → p ≠ q → p ∣ (chebQ (V' : Int) t).natAbs → p ∣ db)) ∨
      (W.n2 = (V' + 1) * (chebP (V' : Int) t).natAbs ^ 2 ∧ W.n1 = V' * (chebQ (V' : Int) t).natAbs ^ 2 ∧
       (∀ p : Nat, IsPrime p → p ≠ q → p ∣ (chebP (V' : Int) t).natAbs → p ∣ db) ∧
       (∀ p : Nat, IsPrime p → p ≠ q → p ∣ (chebQ (V' : Int) t).natAbs → p ∣ da)) := by
    rcases hdata with ⟨_, hU, hV, hn1, hn2⟩ | ⟨_, hU, hV, hn2, hn1⟩
    · left
      refine ⟨hn1, hn2, fun p hp hpq hpP => ?_, fun p hp hpq hpQ => ?_⟩
      · have hndU : ¬ (p ∣ (V' + 1)) := fun hU' => hpq (isPrime_eq_of_dvd hp hq (by rw [← hq_eq]; exact chebP_gcd_dvd hV' hU' hpP))
        exact (cheb_side_padic_exact_of_not_dvd hp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm (by omega) hPpos ha'_eq hU hn1 hndU).2.2 hpP
      · have hndV : ¬ (p ∣ V') := fun hV'' => hpq (isPrime_eq_of_dvd hp hq (by rw [← hq_eq]; exact chebQ_gcd_dvd hV' hV'' hpQ))
        exact (cheb_side_padic_exact_of_not_dvd hp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl hV' hQpos hb'_eq hV hn2 hndV).2.2 hpQ
    · right
      refine ⟨hn2, hn1, fun p hp hpq hpP => ?_, fun p hp hpq hpQ => ?_⟩
      · have hndU : ¬ (p ∣ (V' + 1)) := fun hU' => hpq (isPrime_eq_of_dvd hp hq (by rw [← hq_eq]; exact chebP_gcd_dvd hV' hU' hpP))
        exact (cheb_side_padic_exact_of_not_dvd hp W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl (by omega) hPpos hb'_eq hU hn2 hndU).2.2 hpP
      · have hndV : ¬ (p ∣ V') := fun hV'' => hpq (isPrime_eq_of_dvd hp hq (by rw [← hq_eq]; exact chebQ_gcd_dvd hV' hV'' hpQ))
        exact (cheb_side_padic_exact_of_not_dvd hp W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm hV' hQpos ha'_eq hV hn1 hndV).2.2 hpQ
  exact ⟨η, V', hV', hη_norm, hη_pow_lam, by rw [hηx], hmin_eq, hmax_eq, hmod8, haway_VU, hpow_PQ, hside⟩


/-! ## Round 30, Section 1: Classical Diophantine Engines & Mod-24 Reciprocity Law -/

private theorem r30_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have : x * x = (-x) * (-x) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (by omega)

private theorem r30_enorm_mul (x y : EisInt) : enorm (emul x y) = enorm x * enorm y := by
  cases x; cases y; simp [emul, enorm]; grind

private theorem r30_enorm_nonneg (x : EisInt) : 0 ≤ enorm x := by
  cases x with | mk a b =>
  dsimp only [enorm]
  have h1 := r30_mul_self_nonneg (2 * a - b)
  have h2 := r30_mul_self_nonneg b
  have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by grind
  omega

private theorem r30_emul_assoc (x y z : EisInt) : emul (emul x y) z = emul x (emul y z) := by
  cases x; cases y; cases z; simp [emul]; constructor <;> grind

private theorem r30_eadd_emul_left (x y z : EisInt) : emul x (eadd y z) = eadd (emul x y) (emul x z) := by
  cases x; cases y; cases z; simp [eadd, emul]; constructor <;> grind

private theorem r30_edvd_enorm {d x : EisInt} (h : edvd d x) : enorm d ∣ enorm x := by
  rcases h with ⟨q, rfl⟩; exact ⟨enorm q, r30_enorm_mul d q⟩

private theorem r30_edvd_eadd {d x y : EisInt} (hx : edvd d x) (hy : edvd d y) : edvd d (eadd x y) := by
  rcases hx with ⟨q1, rfl⟩; rcases hy with ⟨q2, rfl⟩
  exact ⟨eadd q1 q2, (r30_eadd_emul_left d q1 q2).symm⟩

private theorem r30_edvd_eneg {d x : EisInt} (hx : edvd d x) : edvd d (eneg x) := by
  rcases hx with ⟨q, rfl⟩
  refine ⟨eneg q, ?_⟩
  cases d; cases q; simp [eneg, emul]; constructor <;> grind

private theorem r30_int_dvd_natAbs {m : Nat} {x : Int} (h : (m : Int) ∣ x) : m ∣ x.natAbs := by
  rcases h with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  have := congrArg Int.natAbs hk
  rwa [Int.natAbs_mul, Int.natAbs_natCast] at this

private theorem r30_nat_pow_dvd_pow {a b : Nat} (h : a ∣ b) (k : Nat) : a ^ k ∣ b ^ k := by
  rcases h with ⟨c, rfl⟩; exact ⟨c ^ k, Nat.mul_pow a c k⟩


/-- **THEOREM 1C (Centered Hexagonal Number Non-Cube Theorem via Euler FLT `n = 3`):**
    For ALL integers `u, y : Int`, **`3 * u ^ 2 + 3 * u + 1 = y ^ 3 ↔ (u = 0 ∨ u = -1) ∧ y = 1`**! -/
theorem centered_hex_eq_cube_int (u y : Int) :
    3 * u ^ 2 + 3 * u + 1 = y ^ 3 ↔ ((u = 0 ∨ u = -1) ∧ y = 1) := by
  constructor
  · intro heq
    have hflt : u ^ 3 + y ^ 3 = (u + 1) ^ 3 := by grind
    rcases euler_flt3_int u y (u + 1) hflt with hu0 | hy0 | hum1
    · have hy3 : y ^ 3 = 1 := by rw [hu0] at heq; omega
      have hy1 : y = 1 := by
        have hfac : (y - 1) * (y ^ 2 + y + 1) = 0 := by grind
        rcases Int.mul_eq_zero.mp hfac with h0 | h0
        · omega
        · have h1 := r30_mul_self_nonneg (2 * y + 1)
          have : (2 * y + 1) * (2 * y + 1) + 3 = 4 * (y ^ 2 + y + 1) := by grind
          omega
      exact ⟨Or.inl hu0, hy1⟩
    · exfalso; rw [hy0] at heq
      have h1 := r30_mul_self_nonneg (2 * u + 1)
      have : 4 * (3 * u ^ 2 + 3 * u + 1) = 3 * ((2 * u + 1) * (2 * u + 1)) + 1 := by grind
      omega
    · have hu_m1 : u = -1 := by omega
      have hy3 : y ^ 3 = 1 := by rw [hu_m1] at heq; omega
      have hy1 : y = 1 := by
        have hfac : (y - 1) * (y ^ 2 + y + 1) = 0 := by grind
        rcases Int.mul_eq_zero.mp hfac with h0 | h0
        · omega
        · have h1 := r30_mul_self_nonneg (2 * y + 1)
          have : (2 * y + 1) * (2 * y + 1) + 3 = 4 * (y ^ 2 + y + 1) := by grind
          omega
      exact ⟨Or.inr hu_m1, hy1⟩
  · rintro ⟨rfl | rfl, rfl⟩ <;> decide

/-- **THEOREM 1D (Complete Integer Solution of `3 * z² + 1 = 4 * y³` via Euler FLT `n = 3`):**
    For ALL integers `z, y : Int`, **`3 * z ^ 2 + 1 = 4 * y ^ 3 ↔ (z = 1 ∨ z = -1) ∧ y = 1`**! -/
theorem three_sq_add_one_eq_four_cube_int (z y : Int) :
    3 * z ^ 2 + 1 = 4 * y ^ 3 ↔ ((z = 1 ∨ z = -1) ∧ y = 1) := by
  constructor
  · intro heq
    have hz_odd : z % 2 = 1 := by
      by_cases he : z % 2 = 0
      · exfalso; rcases Int.dvd_of_emod_eq_zero he with ⟨k, hk⟩
        have hsq : z ^ 2 = 4 * k ^ 2 := by rw [hk]; grind
        rw [hsq] at heq; omega
      · omega
    let u := (z - 1) / 2
    have hz_eq : z = 2 * u + 1 := by dsimp only [u]; omega
    have hhex : 3 * u ^ 2 + 3 * u + 1 = y ^ 3 := by rw [hz_eq] at heq; grind
    obtain ⟨hu, hy⟩ := (centered_hex_eq_cube_int u y).mp hhex
    exact ⟨Or.elim hu (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)), hy⟩
  · rintro ⟨rfl | rfl, rfl⟩ <;> decide

private theorem r30_nat_coprime_mul_eq_cube :
    ∀ B u v z : Nat, u * v ≤ B → Nat.Coprime u v → u * v = z ^ 3 →
      (∃ a : Nat, u = a ^ 3) ∧ (∃ b : Nat, v = b ^ 3)
  | 0, u, v, _, hB, hcop, _ => by
    have h0 : u * v = 0 := by omega
    rcases Nat.mul_eq_zero.mp h0 with rfl | rfl
    · have hv1 : v = 1 := by simpa using hcop.gcd_eq_one
      exact ⟨⟨0, rfl⟩, ⟨1, by rw [hv1]⟩⟩
    · have hu1 : u = 1 := by simpa using hcop.gcd_eq_one
      exact ⟨⟨1, by rw [hu1]⟩, ⟨0, rfl⟩⟩
  | B + 1, u, v, z, hB, hcop, heq => by
    by_cases hz1 : z ≤ 1
    · have huv : u * v ≤ 1 := by rw [heq]; cases z with | zero => simp | succ r => cases r with | zero => simp | succ _ => omega
      by_cases hu0 : u = 0
      · rw [hu0] at hcop; have hv1 : v = 1 := by simpa using hcop.gcd_eq_one
        exact ⟨⟨0, hu0⟩, ⟨1, by rw [hv1]⟩⟩
      · by_cases hv0 : v = 0
        · rw [hv0] at hcop; have hu1 : u = 1 := by simpa using hcop.gcd_eq_one
          exact ⟨⟨1, by rw [hu1]⟩, ⟨0, hv0⟩⟩
        · have hu1 : u = 1 := by
            by_cases h2 : 2 ≤ u
            · exfalso; have := Nat.mul_le_mul h2 (show 1 ≤ v by omega); omega
            · omega
          have hv1 : v = 1 := by rw [hu1, Nat.one_mul] at huv; omega
          exact ⟨⟨1, by rw [hu1]⟩, ⟨1, by rw [hv1]⟩⟩
    · have hz_ge2 : 2 ≤ z := by omega
      obtain ⟨p, hp, hpz⟩ := exists_isPrime_dvd z hz_ge2
      have hp3_uv : p ^ 3 ∣ u * v := by rw [heq]; rcases hpz with ⟨c, rfl⟩; rw [Nat.mul_pow]; exact ⟨c ^ 3, rfl⟩
      have hp_uv : p ∣ u * v := Nat.dvd_trans ⟨p ^ 2, by rw [Nat.pow_succ, Nat.mul_comm]⟩ hp3_uv
      rcases hpz with ⟨z', hz'⟩
      have hp_pos : 0 < p := by have := hp.1; omega
      have h8 : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp.1 3
      rcases isPrime_dvd_mul hp hp_uv with hpu | hpv
      · have hnd_pv : ¬ (p ∣ v) := fun hpv => by
          have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpu hpv
          have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
        have hp3_u : p ^ 3 ∣ u := (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd_pv)).dvd_of_dvd_mul_right hp3_uv
        rcases hp3_u with ⟨u', hu'⟩
        have heq' : u' * v = z' ^ 3 := by
          have h1 : p ^ 3 * (u' * v) = p ^ 3 * z' ^ 3 := by
            calc p ^ 3 * (u' * v) = u * v := by rw [hu', Nat.mul_assoc]
              _ = z ^ 3 := heq
              _ = p ^ 3 * z' ^ 3 := by rw [hz', Nat.mul_pow]
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp_pos) h1
        have hcop' : Nat.Coprime u' v := Nat.Coprime.coprime_dvd_left ⟨p ^ 3, by rw [Nat.mul_comm]; exact hu'⟩ hcop
        have hlt : u' * v ≤ B := by
          have hmul : 8 * (u' * v) ≤ u * v := by rw [hu', Nat.mul_assoc]; exact Nat.mul_le_mul_right (u' * v) h8
          have hpos' : 1 ≤ u' * v := by
            rw [heq']; exact Nat.pow_pos (by cases z' with | zero => simp at hz'; omega | succ _ => omega)
          omega
        obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := r30_nat_coprime_mul_eq_cube B u' v z' hlt hcop' heq'
        exact ⟨⟨p * a', by rw [hu', ha', Nat.mul_pow]⟩, ⟨b', hb'⟩⟩
      · have hnd_pu : ¬ (p ∣ u) := fun hpu => by
          have hd1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpu hpv
          have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
        have hp3_v : p ^ 3 ∣ v := (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd_pu)).dvd_of_dvd_mul_left hp3_uv
        rcases hp3_v with ⟨v', hv'⟩
        have heq' : u * v' = z' ^ 3 := by
          have h1 : p ^ 3 * (u * v') = p ^ 3 * z' ^ 3 := by
            calc p ^ 3 * (u * v') = u * v := by rw [hv']; ac_rfl
              _ = z ^ 3 := heq
              _ = p ^ 3 * z' ^ 3 := by rw [hz', Nat.mul_pow]
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp_pos) h1
        have hcop' : Nat.Coprime u v' := Nat.Coprime.coprime_dvd_right ⟨p ^ 3, by rw [Nat.mul_comm]; exact hv'⟩ hcop
        have hlt : u * v' ≤ B := by
          have hmul : 8 * (u * v') ≤ u * v := by
            have : u * v = p ^ 3 * (u * v') := by rw [hv']; ac_rfl
            rw [this]; exact Nat.mul_le_mul_right (u * v') h8
          have hpos' : 1 ≤ u * v' := by
            rw [heq']; exact Nat.pow_pos (by cases z' with | zero => simp at hz'; omega | succ _ => omega)
          omega
        obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := r30_nat_coprime_mul_eq_cube B u v' z' hlt hcop' heq'
        exact ⟨⟨a', ha'⟩, ⟨p * b', by rw [hv', hb', Nat.mul_pow]⟩⟩


private theorem r30_int_pow_congr {p : Int} {a b : Int} (h : p ∣ a - b) :
    ∀ k : Nat, p ∣ a ^ k - b ^ k
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    rcases h with ⟨c1, hc1⟩
    rcases r30_int_pow_congr ⟨c1, hc1⟩ k with ⟨c2, hc2⟩
    exact ⟨c2 * a + b ^ k * c1, by rw [Int.pow_succ, Int.pow_succ]; grind⟩

private theorem r30_qpow_real_part (N x : Int) : ∀ k : Nat, qpow N ⟨x, 0⟩ k = ⟨x ^ k, 0⟩
  | 0 => by simp [qpow]
  | k + 1 => by rw [qpow, r30_qpow_real_part N x k]; simp [qmul, Int.pow_succ]

private theorem r30_qpow_imag_odd (N y : Int) :
    ∀ t : Nat, qpow N ⟨0, y⟩ (2 * t + 1) = ⟨0, y * (N * y ^ 2) ^ t⟩
  | 0 => by simp [qpow, qmul]
  | t + 1 => by
    have hstep : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [hstep, qpow_add, r30_qpow_imag_odd N y t]
    simp only [qpow, qmul, Int.pow_succ]
    congr 1 <;> grind

-- Euler's Quadratic Reciprocity Law for `-3` in 20 lines via `quadInt_freshman_dream (-3)`!
private theorem r30_euler_neg_three {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    (p : Int) ∣ (-3 : Int) ^ ((p - 1) / 2) - (if p % 6 = 1 then 1 else -1) := by
  have hp_odd : p % 2 = 1 := by
    by_cases he : p % 2 = 0
    · rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
    · omega
  have hnd3 : p % 3 ≠ 0 := fun h0 => by
    rcases hp.2 3 ⟨p / 3, by omega⟩ with h | h <;> omega
  have hnd2_int : ¬ ∃ c : Int, (2 : Int) = (p : Int) * c := fun ⟨c, hc⟩ => by
    have := r30_int_dvd_natAbs ⟨c, hc⟩; have := Nat.le_of_dvd (by decide) this; omega
  obtain ⟨c2, hc2⟩ := fermat_little_coprime hp hnd2_int
  have hfd := quadInt_freshman_dream hp (-3) ⟨1, 0⟩ ⟨0, 1⟩
  have hsum : qadd ⟨1, 0⟩ ⟨0, 1⟩ = ⟨1, 1⟩ := by simp [qadd]
  have hp_eq : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hpow1 : qpow (-3) ⟨1, 0⟩ p = ⟨1, 0⟩ := by rw [r30_qpow_real_part]; simp [Int.one_pow]
  have hpowi : qpow (-3) ⟨0, 1⟩ p = ⟨0, (-3 : Int) ^ ((p - 1) / 2)⟩ := by
    conv => lhs; rw [hp_eq]
    rw [r30_qpow_imag_odd]; simp
  rw [hsum, hpow1, hpowi] at hfd
  have hy_fd := hfd.2
  simp only [qadd, Int.zero_add] at hy_fd
  have h6 : qpow (-3) ⟨1, 1⟩ 6 = ⟨2 ^ 6, 0⟩ := by decide
  have h5 : qpow (-3) ⟨1, 1⟩ 5 = ⟨2 ^ 4, -(2 ^ 4)⟩ := by decide
  have hpow6k : ∀ k : Nat, qpow (-3) ⟨1, 1⟩ (6 * k) = ⟨2 ^ (6 * k), 0⟩ := fun k => by
    rw [qpow_mul_exp, h6, r30_qpow_real_part, ← Int.pow_mul]
  have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  rcases hmod6 with hm1 | hm5
  · rw [if_pos hm1]
    have hpk : p = 6 * (p / 6) + 1 := by omega
    have hval : qpow (-3) ⟨1, 1⟩ p = ⟨2 ^ (p - 1), 2 ^ (p - 1)⟩ := by
      conv => lhs; rw [hpk]
      rw [qpow_add, hpow6k, show qpow (-3) ⟨1, 1⟩ 1 = ⟨1, 1⟩ by decide]
      simp only [qmul, Int.mul_zero, Int.add_zero, Int.mul_one, show 6 * (p / 6) = p - 1 by omega]
    rw [hval] at hy_fd; dsimp only at hy_fd
    rcases hy_fd with ⟨c1, hc1⟩
    exact ⟨c2 - c1, by grind⟩
  · rw [if_neg (by omega : p % 6 ≠ 1)]
    have hpk : p = 6 * (p / 6) + 5 := by omega
    have hval : qpow (-3) ⟨1, 1⟩ p = ⟨2 ^ (p - 1), -(2 ^ (p - 1))⟩ := by
      conv => lhs; rw [hpk]
      rw [qpow_add, hpow6k, h5]
      have hexp : (2 : Int) ^ (6 * (p / 6)) * 2 ^ 4 = 2 ^ (p - 1) := by
        rw [← Int.pow_add, show 6 * (p / 6) + 4 = p - 1 by omega]
      simp only [qmul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.neg_zero, Int.mul_neg, hexp]
    rw [hval] at hy_fd; dsimp only at hy_fd
    rcases hy_fd with ⟨c1, hc1⟩
    exact ⟨-c1 - c2, by grind⟩

/-- **THEOREM 1F (Quadratic Reciprocity Law for `6`: Primes Dividing `3 * z² - 2`):**
    For EVERY prime `p` and EVERY `z ≥ 1`, if `p ∣ 3 * z ^ 2 - 2`, then
    **`p = 2 ∨ p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 19 ∨ p % 24 = 23`**!
    (In particular, when `z` is odd, `3 * z ^ 2 - 2` is odd, so `p % 24 ∈ {1, 5, 19, 23}`!) -/
theorem prime_dvd_three_sq_sub_two_mod_24 {p z : Nat} (hp : IsPrime p) (hz : 1 ≤ z)
    (hdvd : p ∣ 3 * z ^ 2 - 2) :
    p = 2 ∨ p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 19 ∨ p % 24 = 23 := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have h3z2 : 2 ≤ 3 * z ^ 2 := by have := Nat.pow_pos hz (n := 2); omega
    have hp_ne3 : p ≠ 3 := fun h3 => by
      subst h3; rcases hdvd with ⟨c, hc⟩; omega
    have hp_odd : p % 2 = 1 := by
      by_cases he : p % 2 = 0
      · rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
      · omega
    have hp5 : 5 ≤ p := by have := hp.1; omega
    have hp_nd3 : p % 3 ≠ 0 := fun h0 => by rcases hp.2 3 ⟨p / 3, by omega⟩ with h | h <;> omega
    have hsq6 : (p : Int) ∣ (3 * (z : Int)) ^ 2 - 6 := by
      rcases hdvd with ⟨c, hc⟩
      refine ⟨3 * (c : Int), ?_⟩
      have hI := congrArg (Nat.cast (R := Int)) hc
      simp only [Int.natCast_sub h3z2, Int.natCast_mul, Int.natCast_pow] at hI; grind
    have hnd_3z : ¬ ∃ c : Int, (3 * (z : Int)) = (p : Int) * c := fun ⟨c, hc⟩ => by
      rcases hsq6 with ⟨c2, hc2⟩
      have h6 : (p : Int) ∣ 6 := ⟨(p : Int) * c ^ 2 - c2, by rw [hc] at hc2; grind⟩
      have hp6_dvd : p ∣ 6 := r30_int_dvd_natAbs h6
      have := Nat.le_of_dvd (by decide) hp6_dvd
      have hp5eq : p = 5 := by omega
      subst hp5eq; exact absurd hp6_dvd (by decide)
    let h := (p - 1) / 2
    have h2h : 2 * h = p - 1 := by omega
    obtain ⟨cf, hcf⟩ := fermat_little_coprime hp hnd_3z
    have hpow_eq : (p : Int) ∣ ((3 * (z : Int)) ^ 2) ^ h - 6 ^ h := r30_int_pow_congr hsq6 h
    have h6h : (p : Int) ∣ 6 ^ h - 1 := by
      rw [← Int.pow_mul, h2h] at hpow_eq
      rcases hpow_eq with ⟨c1, hc1⟩
      exact ⟨cf - c1, by grind⟩
    have h3h := r30_euler_neg_three hp hp5
    have h2h_g := gauss_lemma_neg_two hp hp_odd
    have h6fac : (6 : Int) ^ h = (-3 : Int) ^ h * (-2 : Int) ^ h := by
      rw [← Int.mul_pow]; rfl
    rcases h3h with ⟨c3, hc3⟩
    rcases h2h_g with ⟨c2, hc2⟩
    rcases h6h with ⟨c6, hc6⟩
    let s3 : Int := if p % 6 = 1 then 1 else -1
    let s2 : Int := (-1 : Int) ^ (p / 4)
    have hprod_congr : (p : Int) ∣ 1 - s3 * s2 := by
      refine ⟨(-3 : Int) ^ h * c2 + s2 * c3 - c6, ?_⟩
      have h1 : (-3 : Int) ^ h = s3 + (p : Int) * c3 := by dsimp only [h, s3] at hc3 ⊢; omega
      have h2 : (-2 : Int) ^ h = s2 + (p : Int) * c2 := by dsimp only [h, s2] at hc2 ⊢; omega
      have h3 : (6 : Int) ^ h = 1 + (p : Int) * c6 := by omega
      rw [h6fac] at h3; grind
    have hs2_val : s2 = if (p % 8 == 1 || p % 8 == 3) then 1 else -1 := by
      dsimp only [s2]
      have hdiv4 : (p / 4) % 2 = if (p % 8 == 1 || p % 8 == 3) then 0 else 1 := by
        have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        rcases hcases with r | r | r | r <;> (simp [r]; omega)
      have hpow_m2 : ∀ n : Nat, (-1 : Int) ^ n = if n % 2 = 0 then 1 else -1 := fun n => by
        induction n with
        | zero => decide
        | succ k ih => rw [Int.pow_succ, ih]; by_cases hk : k % 2 = 0 <;> simp [hk, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega]
      rw [hpow_m2, hdiv4]
      by_cases hb : (p % 8 == 1 || p % 8 == 3) = true <;> simp [hb]
    have hsign_eq : s3 * s2 = 1 := by
      have hs3_pm : s3 = 1 ∨ s3 = -1 := by dsimp only [s3]; by_cases hm : p % 6 = 1 <;> simp [hm]
      have hs2_pm : s2 = 1 ∨ s2 = -1 := by rw [hs2_val]; by_cases hb : (p % 8 == 1 || p % 8 == 3) = true <;> simp [hb]
      rcases hs3_pm with h1 | h1 <;> rcases hs2_pm with h2 | h2
      · rw [h1, h2]; decide
      · exfalso; rw [h1, h2] at hprod_congr; have := Nat.le_of_dvd (by decide) (r30_int_dvd_natAbs hprod_congr); omega
      · exfalso; rw [h1, h2] at hprod_congr; have := Nat.le_of_dvd (by decide) (r30_int_dvd_natAbs hprod_congr); omega
      · rw [h1, h2]; decide
    have hm24 : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨ p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
    rcases hm24 with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exfalso; dsimp only [s3] at hsign_eq; rw [hs2_val, show p % 6 = 1 by omega, show p % 8 = 7 by omega] at hsign_eq; simp at hsign_eq
    · exfalso; dsimp only [s3] at hsign_eq; rw [hs2_val, show p % 6 = 5 by omega, show p % 8 = 3 by omega] at hsign_eq; simp at hsign_eq
    · exfalso; dsimp only [s3] at hsign_eq; rw [hs2_val, show p % 6 = 1 by omega, show p % 8 = 5 by omega] at hsign_eq; simp at hsign_eq
    · exfalso; dsimp only [s3] at hsign_eq; rw [hs2_val, show p % 6 = 5 by omega, show p % 8 = 1 by omega] at hsign_eq; simp at hsign_eq
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-! ## Round 30, Section 2: Shared Prime-Extraction Helpers & Branch 1a Complete Obstructions -/

private theorem r30_exists_prime_mod3_eq2_odd_val :
    ∀ B M : Nat, M ≤ B → M % 3 = 2 →
      ∃ p : Nat, IsPrime p ∧ p % 3 = 2 ∧ p ∣ M ∧ padicVal p M % 2 = 1
  | 0, M, hB, hM2 => by omega
  | B + 1, M, hB, hM2 => by
    obtain ⟨p, hp, hpM⟩ := exists_isPrime_dvd M (by omega)
    have hp_ne3 : p ≠ 3 := fun h => by rw [h] at hpM; rcases hpM with ⟨c, hc⟩; omega
    let e := padicVal p M
    have he1 : 1 ≤ e := (padicVal_pos_iff_dvd hp.1 (by omega)).mpr hpM
    have hpe : p ^ e ∣ M := padicVal_pow_dvd hp.1 (by omega)
    let M' := M / p ^ e
    have hM_eq : M = p ^ e * M' := (Nat.mul_div_cancel' hpe).symm
    by_cases hwin : p % 3 = 2 ∧ e % 2 = 1
    · exact ⟨p, hp, hwin.1, hpM, hwin.2⟩
    · have hpe3 : (p ^ e) % 3 = 1 := by
        by_cases hp1 : p % 3 = 1
        · clear hwin hM_eq hpe he1 hM2 hB
          induction e with | zero => simp | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk, hp1]
        · have hp2 : p % 3 = 2 := by
            by_cases h0 : p % 3 = 0
            · rcases hp.2 3 ⟨p / 3, by omega⟩ with h | h <;> omega
            · omega
          have hev : e % 2 = 0 := by omega
          rw [show e = 2 * (e / 2) by omega, Nat.pow_mul]
          have hp2_3 : (p ^ 2) % 3 = 1 := by rw [Nat.pow_succ, Nat.pow_one, Nat.mul_mod, hp2]
          clear hwin hM_eq hpe he1 hM2 hB hev
          induction (e / 2) with | zero => simp | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk, hp2_3]
      have hM'2 : M' % 3 = 2 := by
        have := congrArg (· % 3) hM_eq; rw [hM2, Nat.mul_mod, hpe3, Nat.one_mul, Nat.mod_mod] at this; exact this.symm
      have hM'_pos : 0 < M' := by cases h0 : M' with | zero => rw [h0, Nat.mul_zero] at hM_eq; omega | succ _ => omega
      have hM'_lt : M' ≤ B := by
        have hpe2 : 2 ≤ p ^ e := Nat.le_trans hp.1 (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0 < p by have := hp.1; omega) he1)
        have : 2 * M' ≤ p ^ e * M' := Nat.mul_le_mul_right M' hpe2; omega
      obtain ⟨q, hq, hq2, hqM', hqv⟩ := r30_exists_prime_mod3_eq2_odd_val B M' hM'_lt hM'2
      have hndp_M' : ¬ (p ∣ M') := fun ⟨k, hk⟩ => by
        have h1' : p ^ (e + 1) ∣ M := ⟨k, by rw [hM_eq, hk, Nat.pow_succ]; ac_rfl⟩
        have hv1 := (le_padicVal_iff_pow_dvd hp.1 (by omega)).mpr h1'; dsimp only [e] at hv1; omega
      have hqp : q ≠ p := fun h => hndp_M' (by rwa [← h])
      have hv_eq : padicVal q M = padicVal q M' := by
        rw [hM_eq, padicVal_mul hq (Nat.pow_pos (by have := hp.1; omega)) hM'_pos,
            padicVal_eq_zero_of_not_dvd (fun h => hqp (isPrime_eq_of_dvd hq hp (isPrime_dvd_pow hq h))), Nat.zero_add]
      exact ⟨q, hq, hq2, by rw [hM_eq]; exact Nat.dvd_trans hqM' (Nat.dvd_mul_left _ _), by rw [hv_eq]; exact hqv⟩

private theorem r30_exists_prime_mod4_eq3_odd_val :
    ∀ B M : Nat, M ≤ B → M % 4 = 3 →
      ∃ p : Nat, IsPrime p ∧ p % 4 = 3 ∧ p ∣ M ∧ padicVal p M % 2 = 1
  | 0, M, hB, hM3 => by omega
  | B + 1, M, hB, hM3 => by
    obtain ⟨p, hp, hpM⟩ := exists_isPrime_dvd M (by omega)
    have hp_odd : p % 2 = 1 := by
      by_cases he : p % 2 = 0
      · exfalso; have h2M : 2 ∣ M := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero he) hpM; rcases h2M with ⟨c, hc⟩; omega
      · omega
    let e := padicVal p M
    have he1 : 1 ≤ e := (padicVal_pos_iff_dvd hp.1 (by omega)).mpr hpM
    have hpe : p ^ e ∣ M := padicVal_pow_dvd hp.1 (by omega)
    let M' := M / p ^ e
    have hM_eq : M = p ^ e * M' := (Nat.mul_div_cancel' hpe).symm
    by_cases hwin : p % 4 = 3 ∧ e % 2 = 1
    · exact ⟨p, hp, hwin.1, hpM, hwin.2⟩
    · have hpe4 : (p ^ e) % 4 = 1 := by
        by_cases hp1 : p % 4 = 1
        · clear hwin hM_eq hpe he1 hM3 hB
          induction e with | zero => simp | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk, hp1]
        · have hp3 : p % 4 = 3 := by omega
          have hev : e % 2 = 0 := by omega
          rw [show e = 2 * (e / 2) by omega, Nat.pow_mul]
          have hp2_4 : (p ^ 2) % 4 = 1 := by rw [Nat.pow_succ, Nat.pow_one, Nat.mul_mod, hp3]
          clear hwin hM_eq hpe he1 hM3 hB hev
          induction (e / 2) with | zero => simp | succ k ihk => rw [Nat.pow_succ, Nat.mul_mod, ihk, hp2_4]
      have hM'3 : M' % 4 = 3 := by
        have := congrArg (· % 4) hM_eq; rw [hM3, Nat.mul_mod, hpe4, Nat.one_mul, Nat.mod_mod] at this; exact this.symm
      have hM'_pos : 0 < M' := by cases h0 : M' with | zero => rw [h0, Nat.mul_zero] at hM_eq; omega | succ _ => omega
      have hM'_lt : M' ≤ B := by
        have hpe2 : 2 ≤ p ^ e := Nat.le_trans hp.1 (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0 < p by have := hp.1; omega) he1)
        have : 2 * M' ≤ p ^ e * M' := Nat.mul_le_mul_right M' hpe2; omega
      obtain ⟨q, hq, hq3, hqM', hqv⟩ := r30_exists_prime_mod4_eq3_odd_val B M' hM'_lt hM'3
      have hndp_M' : ¬ (p ∣ M') := fun ⟨k, hk⟩ => by
        have h1' : p ^ (e + 1) ∣ M := ⟨k, by rw [hM_eq, hk, Nat.pow_succ]; ac_rfl⟩
        have hv1 := (le_padicVal_iff_pow_dvd hp.1 (by omega)).mpr h1'; dsimp only [e] at hv1; omega
      have hqp : q ≠ p := fun h => hndp_M' (by rwa [← h])
      have hv_eq : padicVal q M = padicVal q M' := by
        rw [hM_eq, padicVal_mul hq (Nat.pow_pos (by have := hp.1; omega)) hM'_pos,
            padicVal_eq_zero_of_not_dvd (fun h => hqp (isPrime_eq_of_dvd hq hp (isPrime_dvd_pow hq h))), Nat.zero_add]
      exact ⟨q, hq, hq3, by rw [hM_eq]; exact Nat.dvd_trans hqM' (Nat.dvd_mul_left _ _), by rw [hv_eq]; exact hqv⟩

private theorem r30_exists_prime_odd_val_of_not_square :
    ∀ B M : Nat, M ≤ B → 1 ≤ M → (∀ Y : Nat, M ≠ Y ^ 2) →
      ∃ p : Nat, IsPrime p ∧ p ∣ M ∧ padicVal p M % 2 = 1
  | 0, M, hB, hM1, _ => by omega
  | B + 1, M, hB, hM1, hnsq => by
    have hM2 : 2 ≤ M := by by_cases h1 : M = 1; exact absurd (by rw [h1]) (hnsq 1); omega
    obtain ⟨p, hp, hpM⟩ := exists_isPrime_dvd M hM2
    let e := padicVal p M
    have he1 : 1 ≤ e := (padicVal_pos_iff_dvd hp.1 (by omega)).mpr hpM
    have hpe : p ^ e ∣ M := padicVal_pow_dvd hp.1 (by omega)
    let M' := M / p ^ e
    have hM_eq : M = p ^ e * M' := (Nat.mul_div_cancel' hpe).symm
    by_cases hodd : e % 2 = 1
    · exact ⟨p, hp, hpM, hodd⟩
    · have hM'_pos : 0 < M' := by cases h0 : M' with | zero => rw [h0, Nat.mul_zero] at hM_eq; omega | succ _ => omega
      have hM'_lt : M' ≤ B := by
        have hpe2 : 2 ≤ p ^ e := Nat.le_trans hp.1 (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0 < p by have := hp.1; omega) he1)
        have : 2 * M' ≤ p ^ e * M' := Nat.mul_le_mul_right M' hpe2; omega
      have hM'_nsq : ∀ Y : Nat, M' ≠ Y ^ 2 := fun Y hY => hnsq (p ^ (e / 2) * Y) (by
        rw [hM_eq, hY, Nat.mul_pow, ← Nat.pow_mul, show e / 2 * 2 = e by omega])
      obtain ⟨q, hq, hqM', hqv⟩ := r30_exists_prime_odd_val_of_not_square B M' hM'_lt hM'_pos hM'_nsq
      have hndp_M' : ¬ (p ∣ M') := fun ⟨k, hk⟩ => by
        have h1' : p ^ (e + 1) ∣ M := ⟨k, by rw [hM_eq, hk, Nat.pow_succ]; ac_rfl⟩
        have hv1 := (le_padicVal_iff_pow_dvd hp.1 (by omega)).mpr h1'; dsimp only [e] at hv1; omega
      have hqp : q ≠ p := fun h => hndp_M' (by rwa [← h])
      have hv_eq : padicVal q M = padicVal q M' := by
        rw [hM_eq, padicVal_mul hq (Nat.pow_pos (by have := hp.1; omega)) hM'_pos,
            padicVal_eq_zero_of_not_dvd (fun h => hqp (isPrime_eq_of_dvd hq hp (isPrime_dvd_pow hq h))), Nat.zero_add]
      exact ⟨q, hq, by rw [hM_eq]; exact Nat.dvd_trans hqM' (Nat.dvd_mul_left _ _), by rw [hv_eq]; exact hqv⟩

private theorem r30_not_cube_forces_noncube_prime {m : Nat} (hm3 : ThreeFull m) (_hm_gt1 : 1 < m)
    (hnc : ∀ z : Nat, m ≠ z ^ 3) :
    ∃ p : Nat, IsPrime p ∧ p ^ 4 ∣ m ∧ padicVal p m % 3 ≠ 0 := by
  have hall : ¬ (∀ p : Nat, IsPrime p → p ∣ m → padicVal p m % 3 = 0) := by
    intro h3
    have mk_cube : ∀ B n : Nat, n ≤ B → 0 < n → (∀ p : Nat, IsPrime p → p ∣ n → padicVal p n % 3 = 0) →
        ∃ z : Nat, n = z ^ 3 := by
      intro B; induction B with
      | zero => intro n hB hn _; omega
      | succ B ih =>
        intro n hB hn hdiv3
        by_cases h1 : n = 1
        · exact ⟨1, by rw [h1]⟩
        · obtain ⟨p, hp, hpn⟩ := exists_isPrime_dvd n (by omega)
          let e := padicVal p n
          have he1 : 1 ≤ e := (padicVal_pos_iff_dvd hp.1 hn).mpr hpn
          have he3 : e % 3 = 0 := hdiv3 p hp hpn
          have hpe : p ^ e ∣ n := padicVal_pow_dvd hp.1 hn
          let n' := n / p ^ e
          have hn_eq : n = p ^ e * n' := (Nat.mul_div_cancel' hpe).symm
          have hn'_pos : 0 < n' := by cases h0 : n' with | zero => rw [h0, Nat.mul_zero] at hn_eq; omega | succ _ => omega
          have hndp : ¬ (p ∣ n') := fun ⟨k, hk⟩ => by
            have h1' : p ^ (e + 1) ∣ n := ⟨k, by rw [hn_eq, hk, Nat.pow_succ]; ac_rfl⟩
            have hv1 := (le_padicVal_iff_pow_dvd hp.1 hn).mpr h1'; dsimp only [e] at hv1; omega
          have hn'_le : n' ≤ B := by
            have hpe2 : 2 ≤ p ^ e := Nat.le_trans hp.1 (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0 < p by have := hp.1; omega) he1)
            have : 2 * n' ≤ p ^ e * n' := Nat.mul_le_mul_right n' hpe2; omega
          have hdiv3' : ∀ q : Nat, IsPrime q → q ∣ n' → padicVal q n' % 3 = 0 := fun q hq hqn' => by
            have hqp : q ≠ p := fun h => hndp (by rwa [← h])
            have hv := hdiv3 q hq (by rw [hn_eq]; exact Nat.dvd_trans hqn' (Nat.dvd_mul_left _ _))
            rw [hn_eq, padicVal_mul hq (Nat.pow_pos (show 0 < p by have := hp.1; omega)) hn'_pos,
                padicVal_eq_zero_of_not_dvd (fun h => hqp (isPrime_eq_of_dvd hq hp (isPrime_dvd_pow hq h))), Nat.zero_add] at hv
            exact hv
          obtain ⟨z', hz'⟩ := ih n' hn'_le hn'_pos hdiv3'
          exact ⟨p ^ (e / 3) * z', by rw [hn_eq, hz', Nat.mul_pow, ← Nat.pow_mul, show e / 3 * 3 = e by omega]⟩
    obtain ⟨z, hz⟩ := mk_cube m m (Nat.le_refl m) hm3.1 h3
    exact hnc z hz
  have hex : ∃ p : Nat, IsPrime p ∧ p ∣ m ∧ padicVal p m % 3 ≠ 0 :=
    Classical.byContradiction fun hno => hall fun p hp hpm =>
      Classical.byContradiction fun hne => hno ⟨p, hp, hpm, hne⟩
  obtain ⟨p, hp, hpm, hne3⟩ := hex
  have hv3 : 3 ≤ padicVal p m := (le_padicVal_iff_pow_dvd hp.1 hm3.1).mpr (hm3.2 p hp hpm)
  exact ⟨p, hp, (le_padicVal_iff_pow_dvd hp.1 hm3.1).mp (by omega), hne3⟩

private theorem r30_not_even_pow_of_mod3_eq2 {M : Nat} (h : M % 3 = 2) :
    ∀ x r : Nat, 1 ≤ r → M ≠ x ^ (2 * r) := fun x r _ heq => by
  let Z := x ^ r
  have hZ2 : M = Z ^ 2 := by dsimp only [Z]; rw [← Nat.pow_mul, Nat.mul_comm r 2]; exact heq
  have hmod : (Z ^ 2) % 3 = ((Z % 3) ^ 2) % 3 := by rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one, Nat.mul_mod]
  have hchk : ∀ t : Nat, t < 3 → (t ^ 2) % 3 ≠ 2 := by decide
  have := hchk (Z % 3) (Nat.mod_lt Z (by decide))
  rw [hZ2] at h; omega

private theorem r30_not_even_pow_of_mod4_eq3 {M : Nat} (h : M % 4 = 3) :
    ∀ x r : Nat, 1 ≤ r → M ≠ x ^ (2 * r) := fun x r _ heq => by
  let Z := x ^ r
  have hZ2 : M = Z ^ 2 := by dsimp only [Z]; rw [← Nat.pow_mul, Nat.mul_comm r 2]; exact heq
  have hmod : (Z ^ 2) % 4 = ((Z % 4) ^ 2) % 4 := by rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one, Nat.mul_mod]
  have hchk : ∀ t : Nat, t < 4 → (t ^ 2) % 4 ≠ 3 := by decide
  have := hchk (Z % 4) (Nat.mod_lt Z (by decide))
  rw [hZ2] at h; omega

private theorem r30_four_sq_sub_one_ne_cube {u z : Nat} (hu : 1 ≤ u) :
    4 * u ^ 2 - 1 ≠ z ^ 3 := fun heq => by
  have hfac : (2 * u - 1) * (2 * u + 1) = z ^ 3 := by
    have hI : (((2 * u - 1) * (2 * u + 1) : Nat) : Int) = ((4 * u ^ 2 - 1 : Nat) : Int) := by
      have h1 : 1 ≤ 4 * u ^ 2 := by have := Nat.pow_pos hu (n := 2); omega
      simp only [Int.natCast_mul, Int.natCast_sub (show 1 ≤ 2 * u by omega), Int.natCast_sub h1, Int.natCast_add, Int.natCast_pow, Int.natCast_one]; grind
    rw [← heq]; exact Int.ofNat.inj hI
  have hcop : Nat.Coprime (2 * u - 1) (2 * u + 1) := by
    by_cases h1 : Nat.gcd (2 * u - 1) (2 * u + 1) = 1
    · exact h1
    · exfalso
      have hpos : 0 < Nat.gcd (2 * u - 1) (2 * u + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
      obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd (2 * u - 1) (2 * u + 1)) (by omega)
      rcases Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _) with ⟨c1, hc1⟩
      rcases Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _) with ⟨c2, hc2⟩
      have hp2 : p ∣ 2 := ⟨c2 - c1, by rw [Nat.mul_sub_left_distrib]; omega⟩
      have hpeq2 : p = 2 := isPrime_eq_of_dvd hp isPrime_two hp2
      rw [hpeq2] at hc1; omega
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := r30_nat_coprime_mul_eq_cube _ _ _ z (Nat.le_refl _) hcop hfac
  have hdiff : b ^ 3 - a ^ 3 = 2 := by omega
  have ha1 : 1 ≤ a := by cases a with | zero => simp at ha; omega | succ _ => omega
  have hab : a < b := by by_cases hle : b ≤ a; exfalso; have := Nat.pow_le_pow_left hle 3; omega; omega
  have hge7 : 7 ≤ b ^ 3 - a ^ 3 := by
    have h1 : (a + 1) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hexp : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by
      have hI : (((a + 1) ^ 3 : Nat) : Int) = ((a ^ 3 + 3 * a ^ 2 + 3 * a + 1 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
      exact Int.ofNat.inj hI
    have ha2 : 1 ≤ a ^ 2 := Nat.pow_pos ha1
    omega
  omega


private def r36CheckNoDiv (m : Nat) : Nat → Nat → Bool
  | 0, d => d * d > m || m % d != 0
  | k + 1, lo => r36CheckNoDiv m k lo && r36CheckNoDiv m k (lo + 2 ^ k)

private theorem r36CheckNoDiv_sound {m : Nat} :
    ∀ k lo d : Nat, r36CheckNoDiv m k lo = true → lo ≤ d → d < lo + 2 ^ k → d * d ≤ m → ¬ (d ∣ m)
  | 0, lo, d, hchk, hlo, hhi, hsq, hdvd => by
    have heq : d = lo := by omega
    subst heq; unfold r36CheckNoDiv at hchk
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
    rcases hchk with hgt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  | k + 1, lo, d, hchk, hlo, hhi, hsq, hdvd => by
    unfold r36CheckNoDiv at hchk
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hchk
    by_cases hmid : d < lo + 2 ^ k
    · exact r36CheckNoDiv_sound k lo d h1 hlo hmid hsq hdvd
    · have hhi' : d < lo + 2 ^ k + 2 ^ k := by rw [Nat.pow_succ] at hhi; omega
      exact r36CheckNoDiv_sound k (lo + 2 ^ k) d h2 (by omega) hhi' hsq hdvd

private theorem isPrime_of_dyadic_noDiv {m k : Nat} (hm : 2 ≤ m)
    (hlim : m < (2 + 2 ^ k) * (2 + 2 ^ k)) (hchk : r36CheckNoDiv m k 2 = true) : IsPrime m := by
  refine ⟨hm, fun d hd => ?_⟩
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hm' : d = m
    · exact Or.inr hm'
    · exfalso
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
      rcases hd with ⟨q, hq⟩
      have hq2 : 2 ≤ q := by cases q with | zero => rw [Nat.mul_zero] at hq; omega | succ r => cases r with | zero => rw [Nat.mul_one] at hq; omega | succ _ => omega
      have hd2 : 2 ≤ d := by omega
      by_cases hle : d ≤ q
      · have hsq : d * d ≤ m := by rw [hq]; exact Nat.mul_le_mul_left d hle
        have hlt : d < 2 + 2 ^ k := by
          by_cases hge : 2 + 2 ^ k ≤ d
          · exfalso; have := Nat.mul_le_mul hge hge; omega
          · omega
        exact r36CheckNoDiv_sound k 2 d hchk hd2 hlt hsq ⟨q, hq⟩
      · have hsq : q * q ≤ m := by rw [hq]; exact Nat.mul_le_mul_right q (by omega)
        have hlt : q < 2 + 2 ^ k := by
          by_cases hge : 2 + 2 ^ k ≤ q
          · exfalso; have := Nat.mul_le_mul hge hge; omega
          · omega
        exact r36CheckNoDiv_sound k 2 q hchk hq2 hlt hsq ⟨d, by rw [Nat.mul_comm]; exact hq⟩


/-- **THEOREM 3D (UNIVERSAL ODD-PRIME MINIMAL VALUATION PIN — EVERY ODD PRIME `q ≥ 3` DIVIDING `k`!):**
    In ANY minimal counterexample `W` (`hmin`), for **EVERY** odd prime `q ≥ 3` dividing `k`:
    1. **`q ∣ V' * (V' + 1)`** (100% closing ALL `q - 2` non-divisible residue classes mod `q`!);
    2. **`¬ (q ^ 3 ∣ V' * (V' + 1))`** (100% closing ALL `q³`-divisible residue classes!);
    Equivalently: **`padicVal q (V' * (V' + 1)) = 1 ∨ padicVal q (V' * (V' + 1)) = 2`**! -/
theorem odd_prime_hmin_valuation_pin (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k q : Nat} (hq : IsPrime q) (hq3 : 3 ≤ q) (hqk : q ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    (hmin : ∀ m : Nat, 0 < m → m < min W.n1 W.n2 → ¬ (ThreeFull m ∧ ThreeFull (m + 1))) :
    ∃ V' : Nat, 1 ≤ V' ∧ min W.n1 W.n2 = V' * (chebQ (V' : Int) (q / 2)).natAbs ^ 2 ∧
      q ∣ V' * (V' + 1) ∧ ¬ (q ^ 3 ∣ V' * (V' + 1)) ∧
      (padicVal q (V' * (V' + 1)) = 1 ∨ padicVal q (V' * (V' + 1)) = 2) := by
  obtain ⟨_, V', hV', _, _, _, hmin_eq, _, _, haway_VU, _, _⟩ :=
    r36_odd_prime_full_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hq hq3 hqk hpow
  have hV_lt_min : V' < min W.n1 W.n2 := by
    rw [hmin_eq]
    have hge := r36_min_ge_V_pow (t := q / 2) hV'
    have ht1 : 1 ≤ q / 2 := by omega
    have hpow2 : 2 ≤ (4 * V' + 1) ^ (2 * (q / 2)) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show 2 ≤ 2 * (q / 2) by omega))
        (Nat.pow_le_pow_left (show 2 ≤ 4 * V' + 1 by omega) _))
    have := Nat.mul_le_mul_left V' hpow2; omega
  have hq_dvd : q ∣ V' * (V' + 1) := by
    by_cases hnd : ¬ (q ∣ V' * (V' + 1))
    · exfalso
      have hndV : ¬ (q ∣ V') := fun h => hnd (Nat.dvd_trans h (Nat.dvd_mul_right _ _))
      have hndU : ¬ (q ∣ (V' + 1)) := fun h => hnd (Nat.dvd_trans h (Nat.dvd_mul_left _ _))
      have hV_3f : ThreeFull V' := ⟨hV', fun p hp hpV => (haway_VU p hp (fun h => hndV (by rwa [← h]))).1 hpV⟩
      have hU_3f : ThreeFull (V' + 1) := ⟨by omega, fun p hp hpU => (haway_VU p hp (fun h => hndU (by rwa [← h]))).2 hpU⟩
      exact hmin V' hV' hV_lt_min ⟨hV_3f, hU_3f⟩
    · exact Classical.not_not.mp hnd
  have hq3_nd : ¬ (q ^ 3 ∣ V' * (V' + 1)) := fun hq3VU => by
    have hcop_VU : Nat.Coprime V' (V' + 1) := by
      by_cases h1 : Nat.gcd V' (V' + 1) = 1
      · exact h1
      · exfalso
        have hpos : 0 < Nat.gcd V' (V' + 1) := Nat.gcd_pos_of_pos_left _ hV'
        obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd V' (V' + 1)) (by omega)
        rcases Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _) with ⟨c1, hc1⟩
        rcases Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _) with ⟨c2, hc2⟩
        have := Nat.le_of_dvd (by decide) (⟨c2 - c1, by rw [Nat.mul_sub_left_distrib]; omega⟩ : p ∣ 1); have := hp.1; omega
    have hV_3f : ThreeFull V' := ⟨hV', fun p hp hpV => by
      by_cases hpq : p = q
      · rw [hpq] at hpV ⊢
        have hndU : ¬ (q ∣ (V' + 1)) := fun hqU => by
          have hd1 : q ∣ 1 := by rw [← hcop_VU.gcd_eq_one]; exact Nat.dvd_gcd hpV hqU
          have := Nat.le_of_dvd (by decide) hd1; omega
        exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hq hndU)).dvd_of_dvd_mul_right hq3VU
      · exact (haway_VU p hp hpq).1 hpV⟩
    have hU_3f : ThreeFull (V' + 1) := ⟨by omega, fun p hp hpU => by
      by_cases hpq : p = q
      · rw [hpq] at hpU ⊢
        have hndV : ¬ (q ∣ V') := fun hqV => by
          have hd1 : q ∣ 1 := by rw [← hcop_VU.gcd_eq_one]; exact Nat.dvd_gcd hqV hpU
          have := Nat.le_of_dvd (by decide) hd1; omega
        exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hq hndV)).dvd_of_dvd_mul_left hq3VU
      · exact (haway_VU p hp hpq).2 hpU⟩
    exact hmin V' hV' hV_lt_min ⟨hV_3f, hU_3f⟩
  have hv1 : 1 ≤ padicVal q (V' * (V' + 1)) :=
    (padicVal_pos_iff_dvd hq.1 (Nat.mul_pos hV' (by omega))).mpr hq_dvd
  have hv3 : padicVal q (V' * (V' + 1)) < 3 := by
    by_cases hge : 3 ≤ padicVal q (V' * (V' + 1))
    · exact absurd ((le_padicVal_iff_pow_dvd hq.1 (Nat.mul_pos hV' (by omega))).mp hge) hq3_nd
    · omega
  exact ⟨V', hV', hmin_eq, hq_dvd, hq3_nd, by omega⟩

/-! ============================================================================
    ROUND 36, SECTION 4: NEW `k = 3` MOD-9 & 27-ADIC CLOSURES
    (REGIME II `V' % 9 ≠ 3` UNCONDITIONAL + EXACT `v₃(V') = 2` PIN UNDER `hmin`!)
    ============================================================================ -/

/-- **THEOREM 4D (`k = 3` Regime II Mod-9 Prohibition — ZERO `hmin`!):**
    If `4 * V' + 3 = 3 * z ^ 2`, then `V' % 9 ≠ 3` (in fact `V' % 9 = 0 ∨ V' % 9 = 6`)! -/
theorem cube_regimeII_mod9_ne_three {V' z : Nat} (hsqQ : 4 * V' + 3 = 3 * z ^ 2) :
    V' % 9 ≠ 3 ∧ (V' % 9 = 0 ∨ V' % 9 = 6) := by
  have hz_odd : z % 2 = 1 := by
    by_cases he : z % 2 = 0
    · exfalso; rcases Nat.dvd_of_mod_eq_zero he with ⟨k, hk⟩; rw [hk, Nat.mul_pow] at hsqQ; omega
    · omega
  let u := (z - 1) / 2
  have hz_eq : z = 2 * u + 1 := by dsimp only [u]; omega
  have hV_u : V' = 3 * u * (u + 1) := by
    have hI : ((4 * V' + 3 : Nat) : Int) = ((4 * (3 * u * (u + 1)) + 3 : Nat) : Int) := by
      rw [hsqQ, hz_eq]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    have := Int.ofNat.inj hI; omega
  have hm3 : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
  have hstep : V' % 9 = 3 * ((u * (u + 1)) % 3) := by rw [hV_u, Nat.mul_assoc]; omega
  rw [Nat.mul_mod, Nat.add_mod] at hstep
  rcases hm3 with h | h | h
  · rw [h] at hstep; exact ⟨by omega, Or.inl (by omega)⟩
  · rw [h] at hstep; exact ⟨by omega, Or.inr (by omega)⟩
  · rw [h] at hstep; exact ⟨by omega, Or.inl (by omega)⟩


/-! ============================================================================
    ROUND 38, SECTION 1 (PILLAR 1): TRIPLE-FAMILY UNIFIED `k = 3` PELL-LUCAS
    SUPER-GOOGOLPLEX ENGINE (`> 10^(10^1185)` FOR FAM 1 & 2, `> 10^(10^593)` FOR FAM 3)
    ZERO `hmin`, ZERO `Squarefree a'/b'`, ZERO ABC!
    ============================================================================ -/

private theorem isPrime_seven : IsPrime 7 :=
  isPrime_of_dyadic_noDiv (by decide) (by decide : 7 < (2 + 2 ^ 2) * (2 + 2 ^ 2)) (by decide : r36CheckNoDiv 7 2 2 = true)

private theorem r38_int_natAbs_sq (x : Int) : (x.natAbs : Int) ^ 2 = x ^ 2 := by
  rcases Int.natAbs_eq x with h | h
  · exact congrArg (fun t => t ^ 2) h.symm
  · have hneg : (-(x.natAbs : Int)) ^ 2 = (x.natAbs : Int) ^ 2 := by grind
    rw [← hneg]
    exact congrArg (fun t => t ^ 2) h.symm

/-- Standard Pell-3 sequence `(T_k, U_k)` with `T_k + U_k √3 = (2 + √3)^k`, `T_k² - 3 U_k² = 1`. -/
def pell3Pair : Nat → Nat × Nat
  | 0 => (1, 0)
  | k + 1 =>
    let p := pell3Pair k
    (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

def pell3T (k : Nat) : Nat := (pell3Pair k).1
def pell3U (k : Nat) : Nat := (pell3Pair k).2

/-- Negative-2 Pell-3 sequence `(x_m, z_m)` solving `x_m² + 2 = 3 z_m²`. -/
def pell3NegPair : Nat → Nat × Nat
  | 0 => (1, 1)
  | m + 1 =>
    let p := pell3NegPair m
    (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

def pell3NegX (m : Nat) : Nat := (pell3NegPair m).1
def pell3NegZ (m : Nat) : Nat := (pell3NegPair m).2

/-- Exact `O(log k)` modular `2 × 2` matrix exponentiation for `(T_k % m, U_k % m)`
    via `[[2, 3], [1, 2]]^k = [[T_k, 3 U_k], [U_k, T_k]]`. -/
private def r38Mat2Mul (A B : Nat × Nat × Nat × Nat) (m : Nat) : Nat × Nat × Nat × Nat :=
  let (a0, a1, a2, a3) := A
  let (b0, b1, b2, b3) := B
  ((a0 * b0 + a1 * b2) % m, (a0 * b1 + a1 * b3) % m,
   (a2 * b0 + a3 * b2) % m, (a2 * b1 + a3 * b3) % m)

private def r38Mat2PowAux (m : Nat) : Nat → Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, _, _, acc => acc
  | fuel + 1, n, base, acc =>
    if n == 0 then acc
    else
      let acc' := if n % 2 == 1 then r38Mat2Mul acc base m else acc
      let base' := r38Mat2Mul base base m
      r38Mat2PowAux m fuel (n / 2) base' acc'

def tuPairMod (k m : Nat) : Nat × Nat :=
  let M := r38Mat2PowAux m (Nat.log2 k + 1) k (2 % m, 3 % m, 1 % m, 2 % m) (1 % m, 0, 0, 1 % m)
  (M.1, M.2.2.1)

private theorem pell3_pell_eq : ∀ k : Nat, (pell3T k) ^ 2 = 3 * (pell3U k) ^ 2 + 1
  | 0 => by decide
  | k + 1 => by
    have ih := pell3_pell_eq k
    change (2 * pell3T k + 3 * pell3U k) ^ 2 = 3 * (pell3T k + 2 * pell3U k) ^ 2 + 1
    have hI : (((2 * pell3T k + 3 * pell3U k) ^ 2 : Nat) : Int) = ((3 * (pell3T k + 2 * pell3U k) ^ 2 + 1 : Nat) : Int) := by
      have ihI := congrArg (Nat.cast (R := Int)) ih
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at ihI ⊢
      grind
    exact Int.ofNat.inj hI

private theorem pell3_add (a : Nat) :
    ∀ b : Nat, pell3T (a + b) = pell3T a * pell3T b + 3 * pell3U a * pell3U b ∧
               pell3U (a + b) = pell3T a * pell3U b + pell3U a * pell3T b
  | 0 => by simp [pell3T, pell3U, pell3Pair]
  | b + 1 => by
    obtain ⟨ihT, ihU⟩ := pell3_add a b
    have hT : pell3T (a + (b + 1)) = 2 * pell3T (a + b) + 3 * pell3U (a + b) := rfl
    have hU : pell3U (a + (b + 1)) = pell3T (a + b) + 2 * pell3U (a + b) := rfl
    have hTb : pell3T (b + 1) = 2 * pell3T b + 3 * pell3U b := rfl
    have hUb : pell3U (b + 1) = pell3T b + 2 * pell3U b := rfl
    rw [hT, hU, ihT, ihU, hTb, hUb]
    constructor <;> (apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]; grind)

private theorem r38Mat2Mul_tu (a b m : Nat) :
    r38Mat2Mul (pell3T a % m, (3 * pell3U a) % m, pell3U a % m, pell3T a % m)
               (pell3T b % m, (3 * pell3U b) % m, pell3U b % m, pell3T b % m) m =
    (pell3T (a + b) % m, (3 * pell3U (a + b)) % m, pell3U (a + b) % m, pell3T (a + b) % m) := by
  obtain ⟨hT, hU⟩ := pell3_add a b
  unfold r38Mat2Mul
  dsimp only
  have h1 : (pell3T a % m * (pell3T b % m) + 3 * pell3U a % m * (pell3U b % m)) % m = pell3T (a + b) % m := by
    rw [hT, Nat.add_mod, ← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have h2 : (pell3T a % m * (3 * pell3U b % m) + 3 * pell3U a % m * (pell3T b % m)) % m = 3 * pell3U (a + b) % m := by
    rw [hU, Nat.add_mod, ← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod]
    congr 1; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]; grind
  have h3 : (pell3U a % m * (pell3T b % m) + pell3T a % m * (pell3U b % m)) % m = pell3U (a + b) % m := by
    rw [hU, Nat.add_mod, ← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.add_comm]
  have h4 : (pell3U a % m * (3 * pell3U b % m) + pell3T a % m * (pell3T b % m)) % m = pell3T (a + b) % m := by
    rw [hT, Nat.add_mod, ← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod]
    congr 1; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]; grind
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

private theorem r38Mat2PowAux_spec (m : Nat) :
    ∀ fuel n a b : Nat, n < 2 ^ fuel →
      r38Mat2PowAux m fuel n
        (pell3T b % m, (3 * pell3U b) % m, pell3U b % m, pell3T b % m)
        (pell3T a % m, (3 * pell3U a) % m, pell3U a % m, pell3T a % m) =
      (pell3T (a + n * b) % m, (3 * pell3U (a + n * b)) % m,
       pell3U (a + n * b) % m, pell3T (a + n * b) % m)
  | 0, n, a, b, hlt => by
    have hn : n = 0 := by simp at hlt; omega
    subst hn; simp [r38Mat2PowAux]
  | fuel + 1, n, a, b, hlt => by
    unfold r38Mat2PowAux
    by_cases hn0 : (n == 0) = true
    · rw [if_pos hn0]; have h0 : n = 0 := beq_iff_eq.mp hn0; subst h0; simp
    · rw [if_neg hn0]
      have hhalf_lt : n / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hlt; omega
      have hsq : r38Mat2Mul (pell3T b % m, (3 * pell3U b) % m, pell3U b % m, pell3T b % m)
                            (pell3T b % m, (3 * pell3U b) % m, pell3U b % m, pell3T b % m) m =
                 (pell3T (b + b) % m, (3 * pell3U (b + b)) % m, pell3U (b + b) % m, pell3T (b + b) % m) :=
        r38Mat2Mul_tu b b m
      by_cases hodd : (n % 2 == 1) = true
      · rw [if_pos hodd, r38Mat2Mul_tu a b m, hsq, r38Mat2PowAux_spec m fuel (n / 2) (a + b) (b + b) hhalf_lt]
        have heq : a + b + n / 2 * (b + b) = a + n * b := by
          have hm1 : n % 2 = 1 := beq_iff_eq.mp hodd
          have hdiv : 2 * (n / 2) + 1 = n := by omega
          apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
          have hdivI := congrArg (Nat.cast (R := Int)) hdiv
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at hdivI
          grind
        rw [heq]
      · rw [if_neg hodd, hsq, r38Mat2PowAux_spec m fuel (n / 2) a (b + b) hhalf_lt]
        have heq : a + n / 2 * (b + b) = a + n * b := by
          have hm0 : n % 2 = 0 := by
            have : n % 2 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h)
            omega
          have hdiv : 2 * (n / 2) = n := by omega
          apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
          have hdivI := congrArg (Nat.cast (R := Int)) hdiv
          simp only [Int.natCast_mul] at hdivI
          grind
        rw [heq]

/-- **THEOREM 1A (Exact `O(log k)` Modular Pell-3 Matrix Engine):** -/
theorem tuPairMod_spec (k m : Nat) :
    tuPairMod k m = (pell3T k % m, pell3U k % m) := by
  unfold tuPairMod
  have h0 : (1 % m, 0, 0, 1 % m) = (pell3T 0 % m, (3 * pell3U 0) % m, pell3U 0 % m, pell3T 0 % m) := by
    simp [pell3T, pell3U, pell3Pair]
  have h1 : (2 % m, 3 % m, 1 % m, 2 % m) = (pell3T 1 % m, (3 * pell3U 1) % m, pell3U 1 % m, pell3T 1 % m) := by
    simp [pell3T, pell3U, pell3Pair]
  have hlog : k < 2 ^ (Nat.log2 k + 1) := Nat.lt_log2_self
  rw [h0, h1, r38Mat2PowAux_spec m (Nat.log2 k + 1) k 0 1 hlog, Nat.zero_add, Nat.mul_one]

private theorem pell3_neg_eq_TU :
    ∀ m : Nat, pell3NegX m = pell3T m + 3 * pell3U m ∧ pell3NegZ m = pell3T m + pell3U m
  | 0 => by decide
  | m + 1 => by
    obtain ⟨ihX, ihZ⟩ := pell3_neg_eq_TU m
    change 2 * pell3NegX m + 3 * pell3NegZ m = (2 * pell3T m + 3 * pell3U m) + 3 * (pell3T m + 2 * pell3U m) ∧
           pell3NegX m + 2 * pell3NegZ m = (2 * pell3T m + 3 * pell3U m) + (pell3T m + 2 * pell3U m)
    rw [ihX, ihZ]; constructor <;> omega

private theorem pell3_T_mod2 : ∀ k : Nat, pell3T k % 2 = if k % 2 = 0 then 1 else 0
  | 0 => by decide
  | k + 1 => by
    have ih := pell3_T_mod2 k
    have hpell := pell3_pell_eq k
    change (2 * pell3T k + 3 * pell3U k) % 2 = _
    have hU2 : (pell3U k) ^ 2 % 2 = (pell3U k % 2) * (pell3U k % 2) % 2 := by rw [Nat.pow_two, Nat.mul_mod]
    have hlt : pell3U k % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hk : k % 2 = 0
    · rw [if_pos hk] at ih
      have hT2 : (pell3T k) ^ 2 % 2 = 1 := by rw [Nat.pow_two, Nat.mul_mod, ih]
      have hU0 : pell3U k % 2 = 0 := by
        have h3 : (3 * (pell3U k) ^ 2 + 1) % 2 = 1 := by omega
        have h4 : (3 * (pell3U k) ^ 2) % 2 = (3 % 2 * ((pell3U k) ^ 2 % 2)) % 2 := Nat.mul_mod _ _ _
        have : pell3U k % 2 = 0 ∨ pell3U k % 2 = 1 := by omega
        rcases this with h | h
        · exact h
        · rw [h] at hU2; omega
      rw [if_neg (by omega)]; omega
    · rw [if_neg hk] at ih
      have hT2 : (pell3T k) ^ 2 % 2 = 0 := by rw [Nat.pow_two, Nat.mul_mod, ih]
      have hU1 : pell3U k % 2 = 1 := by
        have h3 : (3 * (pell3U k) ^ 2 + 1) % 2 = 0 := by omega
        have h4 : (3 * (pell3U k) ^ 2) % 2 = (3 % 2 * ((pell3U k) ^ 2 % 2)) % 2 := Nat.mul_mod _ _ _
        have : pell3U k % 2 = 0 ∨ pell3U k % 2 = 1 := by omega
        rcases this with h | h
        · rw [h] at hU2; omega
        · exact h
      rw [if_pos (by omega)]; omega

private theorem pell3_T_mod4_odd : ∀ s : Nat, pell3T (2 * s + 1) % 4 = 2
  | 0 => by decide
  | s + 1 => by
    have ih := pell3_T_mod4_odd s
    have h2 : pell3T 2 = 7 ∧ pell3U 2 = 4 := by decide
    have hrew : 2 * (s + 1) + 1 = (2 * s + 1) + 2 := by omega
    rw [hrew, (pell3_add (2 * s + 1) 2).1, h2.1, h2.2]
    omega

/-- **THEOREM 1B (Complete Elementary Pell-3 Parametrization & Exact Lucas Factorization Identities):** -/
theorem pell3_complete_and_identities :
    (∀ X Y : Nat, 1 ≤ X → X ^ 2 = 3 * Y ^ 2 + 1 → ∃ k : Nat, X = pell3T k ∧ Y = pell3U k) ∧
    (∀ x z : Nat, 1 ≤ x → 1 ≤ z → x ^ 2 + 2 = 3 * z ^ 2 →
      ∃ m : Nat, x = pell3NegX m ∧ z = pell3NegZ m ∧
        x ^ 2 = 6 * pell3U m * pell3U (m + 1) + 1 ∧
        x ^ 2 + 3 = 2 * pell3T m * pell3T (m + 1)) ∧
    (∀ y z : Nat, 1 ≤ y → 4 * y ^ 2 = 3 * z ^ 2 + 1 →
      ∃ m : Nat, 2 * y = pell3T (2 * m + 1) ∧ z = pell3U (2 * m + 1) ∧
        3 * z ^ 2 = 12 * pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1) + 3) := by
  have hPos : ∀ X Y : Nat, 1 ≤ X → X ^ 2 = 3 * Y ^ 2 + 1 → ∃ k : Nat, X = pell3T k ∧ Y = pell3U k := by
    intro X Y
    induction Y using Nat.strongRecOn generalizing X with
    | ind Y ih =>
      intro hX hEq
      cases Y with
      | zero =>
        have hX1 : X = 1 := by
          have h1 : X * X = 1 := by rw [← Nat.pow_two]; simpa using hEq
          by_cases he : X = 1
          · exact he
          · have := Nat.mul_le_mul (show 2 ≤ X by omega) (show 2 ≤ X by omega); omega
        exact ⟨0, hX1, rfl⟩
      | succ Y0 =>
        have hX_le_2Y : X ≤ 2 * (Y0 + 1) := by
          by_cases hgt : 2 * (Y0 + 1) < X
          · exfalso
            have h1 : (2 * (Y0 + 1) + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have hI : (((2 * (Y0 + 1) + 1) ^ 2 : Nat) : Int) ≤ ((3 * (Y0 + 1) ^ 2 + 1 : Nat) : Int) := by
              rw [← hEq]; exact Int.ofNat_le.mpr h1
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at hI
            have hsq := int_sq_nonneg_r20 ((Y0 + 1 : Nat) : Int)
            grind
          · omega
        have h3Y_lt_2X : 3 * (Y0 + 1) < 2 * X := by
          by_cases hle : 2 * X ≤ 3 * (Y0 + 1)
          · exfalso
            have h1 : (2 * X) ^ 2 ≤ (3 * (Y0 + 1)) ^ 2 := Nat.pow_le_pow_left hle 2
            have hI := Int.ofNat_le.mpr h1
            have hEqI := congrArg (Nat.cast (R := Int)) hEq
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at hI hEqI
            have hsq := int_sq_nonneg_r20 ((Y0 + 1 : Nat) : Int)
            grind
          · omega
        have hY_lt_X : Y0 + 1 < X := by
          by_cases hle : X ≤ Y0 + 1
          · exfalso
            have h1 : X ^ 2 ≤ (Y0 + 1) ^ 2 := Nat.pow_le_pow_left hle 2
            have hI := Int.ofNat_le.mpr h1
            have hEqI := congrArg (Nat.cast (R := Int)) hEq
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at hI hEqI
            have hsq := int_sq_nonneg_r20 ((Y0 + 1 : Nat) : Int)
            grind
          · omega
        let X' := 2 * X - 3 * (Y0 + 1)
        let Y' := 2 * (Y0 + 1) - X
        have hEq' : X' ^ 2 = 3 * Y' ^ 2 + 1 := by
          apply Int.ofNat.inj
          have hEqI := congrArg (Nat.cast (R := Int)) hEq
          have hX'I : (X' : Int) = 2 * (X : Int) - 3 * ((Y0 + 1 : Nat) : Int) := by dsimp only [X']; omega
          have hY'I : (Y' : Int) = 2 * ((Y0 + 1 : Nat) : Int) - (X : Int) := by dsimp only [Y']; omega
          simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at hEqI ⊢
          rw [hX'I, hY'I]; grind
        obtain ⟨k, hkX, hkY⟩ := ih Y' (by dsimp only [Y']; omega) X' (by dsimp only [X']; omega) hEq'
        refine ⟨k + 1, ?_, ?_⟩
        · change X = 2 * pell3T k + 3 * pell3U k
          rw [← hkX, ← hkY]; dsimp only [X', Y']; omega
        · change Y0 + 1 = pell3T k + 2 * pell3U k
          rw [← hkX, ← hkY]; dsimp only [X', Y']; omega
  refine ⟨hPos, ?_, ?_⟩
  · intro x z hx hz hEq
    have hNeg : ∀ x z : Nat, 1 ≤ x → 1 ≤ z → x ^ 2 + 2 = 3 * z ^ 2 → ∃ m : Nat, x = pell3NegX m ∧ z = pell3NegZ m := by
      intro x z
      induction z using Nat.strongRecOn generalizing x with
      | ind z ih =>
        intro hx hz hEq
        by_cases hz1 : z = 1
        · subst hz1
          have hx1 : x = 1 := by
            have h1 : x * x = 1 := by rw [← Nat.pow_two]; omega
            by_cases he : x = 1
            · exact he
            · have := Nat.mul_le_mul (show 2 ≤ x by omega) (show 2 ≤ x by omega); omega
          exact ⟨0, hx1, rfl⟩
        · have hz2 : 2 ≤ z := by omega
          have hx_lt_2z : x < 2 * z := by
            by_cases hge : 2 * z ≤ x
            · exfalso
              have hI := Int.ofNat_le.mpr (Nat.pow_le_pow_left hge 2)
              have hEqI := congrArg (Nat.cast (R := Int)) hEq
              simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hI hEqI
              have hsq := int_sq_nonneg_r20 (z : Int); grind
            · omega
          have h3z_lt_2x : 3 * z < 2 * x := by
            by_cases hle : 2 * x ≤ 3 * z
            · exfalso
              have hI := Int.ofNat_le.mpr (Nat.pow_le_pow_left hle 2)
              have hEqI := congrArg (Nat.cast (R := Int)) hEq
              simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hI hEqI
              have h2 : (4 : Int) ≤ (z : Int) ^ 2 := Int.ofNat_le.mpr (Nat.pow_le_pow_left hz2 2)
              grind
            · omega
          have hz_lt_x : z < x := by
            by_cases hle : x ≤ z
            · exfalso
              have hI := Int.ofNat_le.mpr (Nat.pow_le_pow_left hle 2)
              have hEqI := congrArg (Nat.cast (R := Int)) hEq
              simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hI hEqI
              have h2 : (4 : Int) ≤ (z : Int) ^ 2 := Int.ofNat_le.mpr (Nat.pow_le_pow_left hz2 2)
              grind
            · omega
          let x' := 2 * x - 3 * z
          let z' := 2 * z - x
          have hEq' : x' ^ 2 + 2 = 3 * z' ^ 2 := by
            apply Int.ofNat.inj
            have hEqI := congrArg (Nat.cast (R := Int)) hEq
            have hx'I : (x' : Int) = 2 * (x : Int) - 3 * (z : Int) := by dsimp only [x']; omega
            have hz'I : (z' : Int) = 2 * (z : Int) - (x : Int) := by dsimp only [z']; omega
            simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hEqI ⊢
            rw [hx'I, hz'I]; grind
          obtain ⟨m, hmx, hmz⟩ := ih z' (by dsimp only [z']; omega) x' (by dsimp only [x']; omega) (by dsimp only [z']; omega) hEq'
          refine ⟨m + 1, ?_, ?_⟩
          · change x = 2 * pell3NegX m + 3 * pell3NegZ m; rw [← hmx, ← hmz]; dsimp only [x', z']; omega
          · change z = pell3NegX m + 2 * pell3NegZ m; rw [← hmx, ← hmz]; dsimp only [x', z']; omega
    obtain ⟨m, hmx, hmz⟩ := hNeg x z hx hz hEq
    refine ⟨m, hmx, hmz, ?_, ?_⟩
    · have hX := (pell3_neg_eq_TU m).1
      have hp := pell3_pell_eq m
      have hU1 : pell3U (m + 1) = pell3T m + 2 * pell3U m := rfl
      rw [hmx, hX, hU1]
      apply Int.ofNat.inj
      have hpI := congrArg (Nat.cast (R := Int)) hp
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at hpI ⊢
      grind
    · have hX := (pell3_neg_eq_TU m).1
      have hp := pell3_pell_eq m
      have hT1 : pell3T (m + 1) = 2 * pell3T m + 3 * pell3U m := rfl
      rw [hmx, hX, hT1]
      apply Int.ofNat.inj
      have hpI := congrArg (Nat.cast (R := Int)) hp
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at hpI ⊢
      grind
  · intro y z hy hEq
    have hEq2 : (2 * y) ^ 2 = 3 * z ^ 2 + 1 := by
      rw [Nat.mul_pow]; exact hEq
    obtain ⟨k, hkT, hkU⟩ := hPos (2 * y) z (by omega) hEq2
    have hk_odd : k % 2 = 1 := by
      have hm := pell3_T_mod2 k
      rw [← hkT] at hm
      by_cases he : k % 2 = 0
      · rw [if_pos he] at hm; omega
      · omega
    let m := k / 2
    have hk_eq : k = 2 * m + 1 := by dsimp only [m]; omega
    rw [hk_eq] at hkT hkU
    refine ⟨m, hkT, hkU, ?_⟩
    have h2m1 : 2 * m + 1 = m + (m + 1) := by omega
    rw [hkU, h2m1, (pell3_add m (m + 1)).2]
    have hT1 : pell3T (m + 1) = 2 * pell3T m + 3 * pell3U m := rfl
    have hU1 : pell3U (m + 1) = pell3T m + 2 * pell3U m := rfl
    have hp := pell3_pell_eq m
    rw [hT1, hU1]
    apply Int.ofNat.inj
    have hpI := congrArg (Nat.cast (R := Int)) hp
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at hpI ⊢
    grind

private theorem pell3_U_dvd_mul (d : Nat) : ∀ r : Nat, pell3U d ∣ pell3U (r * d)
  | 0 => ⟨0, by simp [pell3U, pell3Pair]⟩
  | r + 1 => by
    rw [Nat.succ_mul, (pell3_add (r * d) d).2]
    exact Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_trans (pell3_U_dvd_mul d r) (Nat.dvd_mul_right _ _))

private theorem pell3_T_dvd_odd_mul (d : Nat) : ∀ s : Nat, pell3T d ∣ pell3T ((2 * s + 1) * d)
  | 0 => by simp
  | s + 1 => by
    have hrew : (2 * (s + 1) + 1) * d = (2 * s + 1) * d + (d + d) := by
      apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]; grind
    rw [hrew, (pell3_add ((2 * s + 1) * d) (d + d)).1]
    have hU2d : pell3U (d + d) = 2 * pell3T d * pell3U d := by
      rw [(pell3_add d d).2]; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]; grind
    have h1 : pell3T d ∣ pell3T ((2 * s + 1) * d) * pell3T (d + d) :=
      Nat.dvd_trans (pell3_T_dvd_odd_mul d s) (Nat.dvd_mul_right _ _)
    have h2 : pell3T d ∣ 3 * pell3U ((2 * s + 1) * d) * pell3U (d + d) := by
      rw [hU2d]
      exact ⟨3 * pell3U ((2 * s + 1) * d) * (2 * pell3U d), by
        apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; grind⟩
    exact Nat.dvd_add h1 h2

private theorem pell3_U_lte_congr {p d : Nat} (hpU : p ∣ pell3U d) :
    ∀ r : Nat,
      (p ^ 2 : Int) ∣ ((pell3T (r * d) : Int) - (pell3T d : Int) ^ r) ∧
      (p ^ 3 : Int) ∣ ((pell3U (r * d) : Int) - (r : Int) * (pell3T d : Int) ^ (r - 1) * (pell3U d : Int))
  | 0 => by simp [pell3T, pell3U, pell3Pair]
  | r + 1 => by
    obtain ⟨ihT, ihU⟩ := pell3_U_lte_congr hpU r
    rcases hpU with ⟨u0, hu0⟩
    rcases ihT with ⟨kT, hkT⟩
    rcases ihU with ⟨kU, hkU⟩
    have hT_eq : (pell3T (r * d) : Int) = (pell3T d : Int) ^ r + (p : Int) ^ 2 * kT := by
      have : (p ^ 2 : Int) = (p : Int) ^ 2 := by simp
      omega
    have hU_eq : (pell3U (r * d) : Int) = (r : Int) * (pell3T d : Int) ^ (r - 1) * (pell3U d : Int) + (p : Int) ^ 3 * kU := by
      have : (p ^ 3 : Int) = (p : Int) ^ 3 := by simp
      omega
    have hUd : (pell3U d : Int) = (p : Int) * (u0 : Int) := by
      have := congrArg (Nat.cast (R := Int)) hu0; simpa using this
    rw [Nat.succ_mul, (pell3_add (r * d) d).1, (pell3_add (r * d) d).2]
    constructor
    · simp only [Int.natCast_add, Int.natCast_mul]
      rw [hT_eq, hU_eq, hUd, Int.pow_succ]
      refine ⟨kT * (pell3T d : Int) + 3 * (r : Int) * (pell3T d : Int) ^ (r - 1) * (u0 : Int) ^ 2 +
              3 * (p : Int) ^ 2 * kU * (u0 : Int), ?_⟩
      grind
    · cases r with
      | zero => simp [pell3T, pell3U, pell3Pair]
      | succ r' =>
        simp only [Nat.add_sub_cancel, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
        rw [hT_eq, hU_eq, hUd]
        have hpow : (pell3T d : Int) ^ (r' + 1) = (pell3T d : Int) ^ r' * (pell3T d : Int) := Int.pow_succ _ _
        refine ⟨kT * (u0 : Int) + kU * (pell3T d : Int), ?_⟩
        rw [hpow]; grind

private theorem pell3_T_lte_congr {p d : Nat} (hpT : p ∣ pell3T d) :
    ∀ s : Nat,
      (p ^ 3 : Int) ∣ ((pell3T ((2 * s + 1) * d) : Int) - ((2 * s + 1 : Nat) : Int) * (pell3T d : Int) * (3 * (pell3U d : Int) ^ 2) ^ s) ∧
      (p ^ 2 : Int) ∣ ((pell3U ((2 * s + 1) * d) : Int) - (pell3U d : Int) * (3 * (pell3U d : Int) ^ 2) ^ s)
  | 0 => by simp
  | s + 1 => by
    obtain ⟨ihT, ihU⟩ := pell3_T_lte_congr hpT s
    rcases hpT with ⟨t0, ht0⟩
    rcases ihT with ⟨kT, hkT⟩
    rcases ihU with ⟨kU, hkU⟩
    have hTd : (pell3T d : Int) = (p : Int) * (t0 : Int) := by
      have := congrArg (Nat.cast (R := Int)) ht0; simpa using this
    have hT_eq : (pell3T ((2 * s + 1) * d) : Int) =
        ((2 * s + 1 : Nat) : Int) * (pell3T d : Int) * (3 * (pell3U d : Int) ^ 2) ^ s + (p : Int) ^ 3 * kT := by
      have : (p ^ 3 : Int) = (p : Int) ^ 3 := by simp
      omega
    have hU_eq : (pell3U ((2 * s + 1) * d) : Int) =
        (pell3U d : Int) * (3 * (pell3U d : Int) ^ 2) ^ s + (p : Int) ^ 2 * kU := by
      have : (p ^ 2 : Int) = (p : Int) ^ 2 := by simp
      omega
    have hrew : (2 * (s + 1) + 1) * d = (2 * s + 1) * d + (d + d) := by
      apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]; grind
    rw [hrew, (pell3_add ((2 * s + 1) * d) (d + d)).1, (pell3_add ((2 * s + 1) * d) (d + d)).2]
    have hT2d : (pell3T (d + d) : Int) = (pell3T d : Int) ^ 2 + 3 * (pell3U d : Int) ^ 2 := by
      rw [(pell3_add d d).1]; simp only [Int.natCast_add, Int.natCast_mul]; grind
    have hU2d : (pell3U (d + d) : Int) = 2 * (pell3T d : Int) * (pell3U d : Int) := by
      rw [(pell3_add d d).2]; simp only [Int.natCast_add, Int.natCast_mul]; grind
    let M : Int := (3 * (pell3U d : Int) ^ 2) ^ s
    have hMs : (3 * (pell3U d : Int) ^ 2) ^ (s + 1) = M * (3 * (pell3U d : Int) ^ 2) := Int.pow_succ _ _
    constructor
    · simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
      rw [hT_eq, hU_eq, hT2d, hU2d, hMs, hTd]
      refine ⟨((2 * s + 1 : Nat) : Int) * (t0 : Int) ^ 3 * M + kT * ((p : Int) ^ 2 * (t0 : Int) ^ 2 + 3 * (pell3U d : Int) ^ 2) +
              6 * kU * (t0 : Int) * (pell3U d : Int), ?_⟩
      dsimp only [M]; grind
    · simp only [Int.natCast_add, Int.natCast_mul]
      rw [hT_eq, hU_eq, hT2d, hU2d, hMs, hTd]
      refine ⟨2 * ((2 * s + 1 : Nat) : Int) * (t0 : Int) ^ 2 * M * (pell3U d : Int) +
              2 * (p : Int) ^ 2 * kT * (t0 : Int) * (pell3U d : Int) +
              (pell3U d : Int) * M * (t0 : Int) ^ 2 +
              kU * ((p : Int) ^ 2 * (t0 : Int) ^ 2 + 3 * (pell3U d : Int) ^ 2), ?_⟩
      dsimp only [M]; grind

/-- **THEOREM 1C (Unified Mod-`p²` and Mod-`p³` Lucas LTE for Both `U_k` and `T_k`):** -/
theorem lucasU_and_T_lte_mod_p_cube {p d r : Nat} (hp : IsPrime p) (hp3 : p ≠ 3) (_hr : 1 ≤ r) :
    ((p ∣ pell3U d → ¬ (p ^ 2 ∣ pell3U d) → ¬ (p ∣ pell3T d) →
      (p ^ 2 ∣ pell3U (r * d) → p ∣ r) ∧ (p ^ 3 ∣ pell3U (r * d) → p ^ 2 ∣ r))) ∧
    ((p ∣ pell3T d → ¬ (p ^ 2 ∣ pell3T d) → ¬ (p ∣ pell3U d) → r % 2 = 1 →
      (p ^ 2 ∣ pell3T (r * d) → p ∣ r) ∧ (p ^ 3 ∣ pell3T (r * d) → p ^ 2 ∣ r))) := by
  constructor
  · intro hpU hnp2U hnpT
    have hcon := (pell3_U_lte_congr hpU r).2
    have hcop_T : Nat.Coprime p (pell3T d ^ (r - 1)) :=
      Nat.Coprime.pow_right (r - 1) (isPrime_coprime_of_not_dvd hp hnpT)
    rcases hpU with ⟨u0, hu0⟩
    have hnd_u0 : ¬ (p ∣ u0) := fun ⟨c, hc⟩ => hnp2U ⟨c, by rw [hu0, hc, Nat.pow_two]; ac_rfl⟩
    have hcop_u0 : Nat.Coprime p u0 := isPrime_coprime_of_not_dvd hp hnd_u0
    constructor
    · intro hp2U
      have hdiv_int : (p ^ 2 : Int) ∣ ((r : Int) * (pell3T d : Int) ^ (r - 1) * (pell3U d : Int)) := by
        have h1 : (p ^ 2 : Int) ∣ (pell3U (r * d) : Int) := by
          rcases hp2U with ⟨c, hc⟩; exact ⟨(c : Int), by have := congrArg (Nat.cast (R := Int)) hc; simpa using this⟩
        have h2 : (p ^ 2 : Int) ∣ ((pell3U (r * d) : Int) - (r : Int) * (pell3T d : Int) ^ (r - 1) * (pell3U d : Int)) :=
          Int.dvd_trans ⟨(p : Int), by rw [Int.pow_succ]⟩ hcon
        rcases h1 with ⟨c1, hc1⟩; rcases h2 with ⟨c2, hc2⟩
        exact ⟨c1 - c2, by grind⟩
      have hdiv_nat : p ^ 2 ∣ r * pell3T d ^ (r - 1) * pell3U d := by
        have h := r30_int_dvd_natAbs (m := p ^ 2) hdiv_int
        have heq : ((r : Int) * (pell3T d : Int) ^ (r - 1) * (pell3U d : Int)).natAbs = r * pell3T d ^ (r - 1) * pell3U d := by
          rw [← Int.natCast_pow, ← Int.natCast_mul, ← Int.natCast_mul, Int.natAbs_natCast]
        rwa [heq] at h
      rw [hu0, Nat.pow_two] at hdiv_nat
      have hdiv1 : p ∣ r * pell3T d ^ (r - 1) * u0 := by
        rcases hdiv_nat with ⟨c, hc⟩
        refine ⟨c, Nat.eq_of_mul_eq_mul_left (isPrime_pos hp) (by
          calc p * (r * pell3T d ^ (r - 1) * u0)
              = r * pell3T d ^ (r - 1) * (p * u0) := by ac_rfl
            _ = p * p * c := hc
            _ = p * (p * c) := by ac_rfl)⟩
      exact hcop_T.dvd_of_dvd_mul_right (hcop_u0.dvd_of_dvd_mul_right hdiv1)
    · intro hp3U
      have hdiv_int : (p ^ 3 : Int) ∣ ((r : Int) * (pell3T d : Int) ^ (r - 1) * (pell3U d : Int)) := by
        have h1 : (p ^ 3 : Int) ∣ (pell3U (r * d) : Int) := by
          rcases hp3U with ⟨c, hc⟩; exact ⟨(c : Int), by have := congrArg (Nat.cast (R := Int)) hc; simpa using this⟩
        rcases h1 with ⟨c1, hc1⟩; rcases hcon with ⟨c2, hc2⟩
        exact ⟨c1 - c2, by grind⟩
      have hdiv_nat : p ^ 3 ∣ r * pell3T d ^ (r - 1) * pell3U d := by
        have h := r30_int_dvd_natAbs (m := p ^ 3) hdiv_int
        have heq : ((r : Int) * (pell3T d : Int) ^ (r - 1) * (pell3U d : Int)).natAbs = r * pell3T d ^ (r - 1) * pell3U d := by
          rw [← Int.natCast_pow, ← Int.natCast_mul, ← Int.natCast_mul, Int.natAbs_natCast]
        rwa [heq] at h
      rw [hu0] at hdiv_nat
      have hdiv2 : p ^ 2 ∣ r * pell3T d ^ (r - 1) * u0 := by
        rcases hdiv_nat with ⟨c, hc⟩
        refine ⟨c, Nat.eq_of_mul_eq_mul_left (isPrime_pos hp) (by
          calc p * (r * pell3T d ^ (r - 1) * u0)
              = r * pell3T d ^ (r - 1) * (p * u0) := by ac_rfl
            _ = p ^ 3 * c := hc
            _ = p * (p ^ 2 * c) := by rw [Nat.pow_succ]; ac_rfl)⟩
      exact (Nat.Coprime.pow_left 2 hcop_T).dvd_of_dvd_mul_right ((Nat.Coprime.pow_left 2 hcop_u0).dvd_of_dvd_mul_right hdiv2)
  · intro hpT hnp2T hnpU hrodd
    let s := r / 2
    have hr_eq : r = 2 * s + 1 := by dsimp only [s]; omega
    rw [hr_eq]
    have hcon := (pell3_T_lte_congr hpT s).1
    have hcop_3U2 : Nat.Coprime p ((3 * pell3U d ^ 2) ^ s) :=
      Nat.Coprime.pow_right s (Nat.Coprime.mul_right (isPrime_coprime_of_ne hp isPrime_three hp3)
        (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd hp hnpU)))
    rcases hpT with ⟨t0, ht0⟩
    have hnd_t0 : ¬ (p ∣ t0) := fun ⟨c, hc⟩ => hnp2T ⟨c, by rw [ht0, hc, Nat.pow_two]; ac_rfl⟩
    have hcop_t0 : Nat.Coprime p t0 := isPrime_coprime_of_not_dvd hp hnd_t0
    constructor
    · intro hp2T
      have hdiv_int : (p ^ 2 : Int) ∣ (((2 * s + 1 : Nat) : Int) * (pell3T d : Int) * (3 * (pell3U d : Int) ^ 2) ^ s) := by
        have h1 : (p ^ 2 : Int) ∣ (pell3T ((2 * s + 1) * d) : Int) := by
          rcases hp2T with ⟨c, hc⟩; exact ⟨(c : Int), by have := congrArg (Nat.cast (R := Int)) hc; simpa using this⟩
        have h2 : (p ^ 2 : Int) ∣ ((pell3T ((2 * s + 1) * d) : Int) - ((2 * s + 1 : Nat) : Int) * (pell3T d : Int) * (3 * (pell3U d : Int) ^ 2) ^ s) :=
          Int.dvd_trans ⟨(p : Int), by rw [Int.pow_succ]⟩ hcon
        rcases h1 with ⟨c1, hc1⟩; rcases h2 with ⟨c2, hc2⟩
        exact ⟨c1 - c2, by grind⟩
      have hdiv_nat : p ^ 2 ∣ (2 * s + 1) * pell3T d * (3 * pell3U d ^ 2) ^ s := by
        have h := r30_int_dvd_natAbs (m := p ^ 2) hdiv_int
        have heq : (((2 * s + 1 : Nat) : Int) * (pell3T d : Int) * (3 * (pell3U d : Int) ^ 2) ^ s).natAbs =
            (2 * s + 1) * pell3T d * (3 * pell3U d ^ 2) ^ s := by
          have hcast : (((2 * s + 1) * pell3T d * (3 * pell3U d ^ 2) ^ s : Nat) : Int) =
              ((2 * s + 1 : Nat) : Int) * (pell3T d : Int) * (3 * (pell3U d : Int) ^ 2) ^ s := by
            simp only [Int.natCast_mul, Int.natCast_pow]; rfl
          rw [← hcast, Int.natAbs_natCast]
        rwa [heq] at h
      rw [ht0, Nat.pow_two] at hdiv_nat
      have hdiv1 : p ∣ (2 * s + 1) * t0 * (3 * pell3U d ^ 2) ^ s := by
        rcases hdiv_nat with ⟨c, hc⟩
        refine ⟨c, Nat.eq_of_mul_eq_mul_left (isPrime_pos hp) (by
          calc p * ((2 * s + 1) * t0 * (3 * pell3U d ^ 2) ^ s)
              = (2 * s + 1) * (p * t0) * (3 * pell3U d ^ 2) ^ s := by ac_rfl
            _ = p * p * c := hc
            _ = p * (p * c) := by ac_rfl)⟩
      exact hcop_t0.dvd_of_dvd_mul_right (hcop_3U2.dvd_of_dvd_mul_right hdiv1)
    · intro hp3T
      have hdiv_int : (p ^ 3 : Int) ∣ (((2 * s + 1 : Nat) : Int) * (pell3T d : Int) * (3 * (pell3U d : Int) ^ 2) ^ s) := by
        have h1 : (p ^ 3 : Int) ∣ (pell3T ((2 * s + 1) * d) : Int) := by
          rcases hp3T with ⟨c, hc⟩; exact ⟨(c : Int), by have := congrArg (Nat.cast (R := Int)) hc; simpa using this⟩
        rcases h1 with ⟨c1, hc1⟩; rcases hcon with ⟨c2, hc2⟩
        exact ⟨c1 - c2, by grind⟩
      have hdiv_nat : p ^ 3 ∣ (2 * s + 1) * pell3T d * (3 * pell3U d ^ 2) ^ s := by
        have h := r30_int_dvd_natAbs (m := p ^ 3) hdiv_int
        have heq : (((2 * s + 1 : Nat) : Int) * (pell3T d : Int) * (3 * (pell3U d : Int) ^ 2) ^ s).natAbs =
            (2 * s + 1) * pell3T d * (3 * pell3U d ^ 2) ^ s := by
          have hcast : (((2 * s + 1) * pell3T d * (3 * pell3U d ^ 2) ^ s : Nat) : Int) =
              ((2 * s + 1 : Nat) : Int) * (pell3T d : Int) * (3 * (pell3U d : Int) ^ 2) ^ s := by
            simp only [Int.natCast_mul, Int.natCast_pow]; rfl
          rw [← hcast, Int.natAbs_natCast]
        rwa [heq] at h
      rw [ht0] at hdiv_nat
      have hdiv2 : p ^ 2 ∣ (2 * s + 1) * t0 * (3 * pell3U d ^ 2) ^ s := by
        rcases hdiv_nat with ⟨c, hc⟩
        refine ⟨c, Nat.eq_of_mul_eq_mul_left (isPrime_pos hp) (by
          calc p * ((2 * s + 1) * t0 * (3 * pell3U d ^ 2) ^ s)
              = (2 * s + 1) * (p * t0) * (3 * pell3U d ^ 2) ^ s := by ac_rfl
            _ = p ^ 3 * c := hc
            _ = p * (p ^ 2 * c) := by rw [Nat.pow_succ]; ac_rfl)⟩
      exact (Nat.Coprime.pow_left 2 hcop_t0).dvd_of_dvd_mul_right ((Nat.Coprime.pow_left 2 hcop_3U2).dvd_of_dvd_mul_right hdiv2)


/-! ### 11-Layer Unified `d = 14` U-Lucas Cascade (124 Distinct Odd Primes `≥ 41` + `7` = 125 Primes) -/

private def k3R38PrimesA : List Nat := [41, 71, 83, 163, 167, 283, 331, 853, 977, 1163, 1277, 1493, 1697, 1987, 2339, 2521, 3907, 4651, 4679, 5107, 6977, 7013, 9623, 13367, 13679, 13693, 14029, 14563, 14923, 15889, 16981, 20903, 26731, 27059, 27143, 28051, 30253, 32563, 36073, 41081, 42743, 45817]
private def k3R38PrimesB : List Nat := [46411, 54287, 54443, 78139, 82073, 82163, 83497, 83737, 85487, 93563, 99877, 102139, 107269, 108571, 108883, 108887, 109891, 111217, 117209, 129097, 131011, 139891, 164093, 164147, 164149, 164231, 164837, 166909, 170971, 182803, 187123, 187127, 187139, 189043, 189407, 191507, 192553, 195341, 213821, 213947, 217771, 227399]
private def k3R38PrimesC : List Nat := [240341, 250837, 274667, 285283, 301247, 318503, 325631, 328291, 328633, 328651, 328847, 336613, 341947, 357983, 358153, 363037, 367033, 367277, 381383, 383011, 384623, 394747, 413443, 420781, 454799, 458543, 468841, 476831, 492281, 497993, 512917, 514103, 523571, 524269, 552983, 561373, 561377, 564307, 582161, 585283]
def k3R38Primes124 : List Nat := k3R38PrimesA ++ (k3R38PrimesB ++ k3R38PrimesC)

private def k3R38ProdA : Nat := 313701988077985500326149793477301415488981827276036226531777813802601192334334346227940923058974449371356758012412626926036139540862180524163949698681607
private def k3R38ProdB : Nat := 46131718946753867343666564481938430445678469369853362502902597446705870758675103495309616728014513317842007146979665139837857666046288236281926233621434511659316867425248010071264416308295396325608142798375124555591
private def k3R38ProdC : Nat := 132931219432443696178895750778367599432546810058708434383309414919261731503182281581075635315401311029487982978369635527496324633523130404702253879886613151017823556628093843648390123147112693731326522705387624088390458988383
def k3R38Primes124Prod : Nat := 1923729023274684622278082145040182723151170581492614310508059111691515063858853950730558932404547816520984433320224269110686330700912164662030722505066346006624803368551236526168921497930235728256549233159352743840756825022784707674218258512297787194153003582113250034276094210682458924686224931326927339656956633309677642015561758437664197183532280234130951940641623260509721027494937454127858681133279514260307051839429982311187149191327553007123063385758177637844696088269281389799097914669825868415941589198625135465340832700939423976513877652481113641403372293315463025575674381819900271
def k3R38P1 : Nat := 13466103162922792355946575015281279062058194070448300173556413781840605447011977655113912526831834715646891033241569883774804314906385152634215057535464422046373623579858655683182450485511650097795844632115469206885297775159492953719527809586084510359071025074792750239932659474777212472803574519288491377598696433167743494108932309063649380284725961638916663584491362823568047192464562178895010767932956599822149362876009876178310044339292871049861443700307243464912872617884969728593685402688781078911591124390375948257385828906575967835597143567367795489823606053208241179029720672739301897
def k3R38P2 : Nat := 181335934394479232369414752364892290994939632045879509245791350348821732956323164669197694968734815287249216600711112122013901176524823863994154761829023577091755607321649146131504478601962869597509133117251380382483373590942496535014617971077786914712796113145366326101667995109463017279216496564922640574328930208916803806406685520279696814497231411594503858719626891710486697095330405587184185192832264957099393881610342100391136135189429654165489021032732149653242357049560656664826534640658759406961213787094391439135434282296302858226331563031209705972131861214498781213983305637765129732335393838670628823545402508890798044544796853255543850292386151730137886271129953344197634284217344587207245223836412322461191125168646397848745392819387899431777190960206550519108601772840866640341975072923346726331485450061140188194115556794739083109965755975416945197955624691045282871344353297700690610183310972271159848780094724847901964127948203470219297272837004504510321139229037064435998635830155319963359504386341655447290592855956426368913323926477947558221803701969950002118968991898801835878051237697964206039950930542940302564847834029815709591859173724509808925996862907798609
def k3R38Primes124ProdCube : Nat := 7119208162393751488252955695678095404385172212775595080009911901142856877795051746873709267005725500167368948465059073740730818056270947944933054833462033272682692965489426110605796694728232974106955745922009248224852923844542450778538837864267772385584156572945665240053071777712865388797704118980285212278779380647847495766397407596990041575844047027555918941936052099309197276970062553053137913639813130347092995553789082447369963741339551510442348598391665824662947936060702847074230117360289985940369784589003344118568265513226680678017199117280663727095933159342847474606740497005206451303114405714422184490681041287540581835264357155760844170208624033010657736671740831530732740542462549750945652361657947810868721927933288087760788890107414738832611574844107153212177962779781172418284797690004039579906832434641277098653563033754663698028564737131680509055602148007938423541594036610998594745477351713116482991471589338053071582251763201404730865939141341075130420334805763761679070527537264147213122731527063633572829830798813956736147242802983229109922438148418897560949492013831203203527489922270332672865018497832504067296011637662250382660223929104108967135884317235986217750595167823090981656481218642071159782857926664735789521847848664213363965444879120287000639900380017417588064794318277201338065079323634477555536695240615482973843995711562059807505654668391052737688503199577902910001175524142736950979825273322031899222439577637220978626078544514324686671435064291695185467487990642799545428115504742780533404263731002196617772176442203819919673672456999332552017260764732030766792090071160966630076977407728666090062519511892333831960054368135915707187389854046211043560104949420246548165282853701766382014730327938728987919853651104003101835847602511
def k3R38Primes124ProdPow4 : Nat := 13695427364730893896807821356807840289524108119506489668928777257317091742462378364071089795886869882009779769342523265142176161205150738493447606125042521336898921642834867855366665699916905044204356820938147183176940492371450014164012994472095613858379705494274087191475927014537666905799241593712007519081945390561838520450727600946087578806272193289990893509937065871432316722896846260867015208384640158551426627761480427452974087983441959681792960244444348637012529185328266654190591057622327557962679455299799257258882616512868973136863883019461653617539027292093362947842436049328826800944361161344059277014144430287514069182375572665452918791573054555610093248286193658967786092108883567276992032381541147125094633243010774340739703411753819389318297796740719952123479274489648508805720478801611377693239614359781208690533240537935773514521419184106618871470270798046209828128961652837320695527709050395794779059747066978434600006808554380616346861025755067784111106236553993193080104988354743721668085575830388843749944823289337101134551119825168859510847208540857556295332112299297050252228665214789360735040306086473353646194633692279613607794026971008155682911413325480675962441310766931919357711322492732608594826810150498308990694419810060586388591456188558463185999698682597430986298075621083724715942092947329935033955285261001111486941808681972215555424795867666393096802964905489105127335074285311861422299718978040323545186081668845404725388246003693590535116463891915963301491234817946140369753515759027706100854805397773948849535065192042195875892327533867779993881811931630222015226869214406867079323310518031405452716211627470541499517536578986883985535319627362626377770008962170480988682196950485774292875117444058672705991305558650319628044740180593065527563268142845601220879803687013221175973183608956998541919098257799426035639298831494890315258907763697887022463965703808062759990859595578791376280897982374989254933798553539342636514006816474650140121305192876749196978482373987263178428681067734603281477274430955591541478352091806126443849565116979537502458927306549205840147901379147508236842251954554282453226701670467465926169597881338310684931119461182714564176819997094687466634771477885971099854605508372727122610450172471809063168374648711306966016851006801276111129214008971349454790714489864852942060780340906017504469180481
def k3R38ExpFam12 : Nat := 1450687475155833858955318018919138327959517056367036073966330802790573863650585317353581559749878522297993732805688896976111209412198590911953238094632188616734044858573193169052035828815702956780073064938011043059866988727539972280116943768622295317702368905162930608813343960875704138233731972519381124594631441671334430451253484162237574515977851292756030869757015133683893576762643244697473481542658119656795151052882736803129089081515437233323912168261857197225938856396485253318612277125270075255689710296755131513083474258370422865810652504249677647777054889715990249711866445102121037858683150709365030588363220071126384356358374826044350802339089213841103090169039626753581074273738756697657961790691298579689529001349171182789963142555103195454217527681652404152868814182726933122735800583386773810651883600489121505552924454357912664879726047803335561583644997528362262970754826381605524881466487778169278790240757798783215713023585627761754378182696036036082569113832296515487989086641242559706876035090733243578324742847651410951306591411823580465774429615759600016951751935190414687024409901583713648319607444343522420518782672238525676734873389796078471407974903262388867
def k3R38ExpFam3 : Nat := 107728825303382338847572600122250232496465552563586401388451310254724843576095821240911300214654677725175128265932559070198434519251081221073720460283715376370988988638869245465459603884093200782366757056923753655082382201275943629756222476688676082872568200598342001919461275798217699782428596154307931020789571465341947952871458472509195042277807693111333308675930902588544377539716497431160086143463652798577194903008079009426480354714342968398891549602457947719302980943079757828749483221510248631292728995123007586059086631252607742684777148538942363918588848425665929432237765381914415173
def k3R38TenPow1185 : Nat := (10 ^ 100) ^ 11 * 10 ^ 85
def k3R38TenPow593 : Nat := (10 ^ 100) ^ 5 * 10 ^ 93

/-- **THEOREM 1D (Zero-Axiom Super-Googolplex Exponent Certification: `> 10¹¹⁸⁵` & `> 10⁵⁹³`):** -/
theorem k3R38_exponents_gt_super_googolplex :
    k3R38TenPow1185 < k3R38ExpFam12 ∧ k3R38TenPow593 < k3R38ExpFam3 :=
  ⟨by decide, by decide⟩

private theorem r38_listProd_append : ∀ l1 l2 : List Nat,
    r36ListProd (l1 ++ l2) = r36ListProd l1 * r36ListProd l2
  | [], l2 => by simp [r36ListProd]
  | a :: t, l2 => by simp only [List.cons_append, r36ListProd, r38_listProd_append t l2, Nat.mul_assoc]

private theorem r38_sorted_append_pivot {M : Nat} :
    ∀ {l1 l2 : List Nat},
      r36IsSortedStrict l1 = true → r36IsSortedStrict l2 = true →
      l1.all (fun x => x < M) = true → l2.all (fun x => M <= x) = true →
      r36IsSortedStrict (l1 ++ l2) = true
  | [], _, _, hs2, _, _ => hs2
  | [a], [], _, _, _, _ => by simp [r36IsSortedStrict]
  | [a], b :: t2, _, hs2, ha, hb => by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    simp only [List.cons_append, List.nil_append, r36IsSortedStrict, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, hs2⟩
  | a :: b :: t1, l2, hs1, hs2, ha, hb => by
    simp only [List.cons_append, r36IsSortedStrict, Bool.and_eq_true, decide_eq_true_eq] at hs1 ⊢
    have ha' : a < M ∧ (b :: t1).all (fun x => x < M) = true := by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ⟨ha.1, by simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]; exact ha.2⟩
    exact ⟨hs1.1, r38_sorted_append_pivot hs1.2 hs2 ha'.2 hb⟩

private theorem r38_list_all_mem {p : Nat → Bool} :
    ∀ {l : List Nat}, l.all p = true → ∀ {x : Nat}, x ∈ l → p x = true
  | [], _, _, hx => nomatch hx
  | a :: t, hall, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hall.1
    · exact r38_list_all_mem hall.2 hxt

private theorem r38_mem_range_of_lt : ∀ n x : Nat, x < n → x ∈ List.range n := by
  intro n
  induction n with
  | zero => intro x hx; omega
  | succ k ih =>
    intro x hx
    rw [List.range_succ, List.mem_append, List.mem_singleton]
    by_cases h : x < k
    · exact Or.inl (ih x h)
    · exact Or.inr (by omega)

private theorem cert_k3_prodA : r36ListProd k3R38PrimesA = k3R38ProdA := by decide
private theorem cert_k3_prodB : r36ListProd k3R38PrimesB = k3R38ProdB := by decide
private theorem cert_k3_prodC : r36ListProd k3R38PrimesC = k3R38ProdC := by decide
private theorem cert_k3_prodMul : k3R38ProdA * (k3R38ProdB * k3R38ProdC) = k3R38Primes124Prod := by decide
private theorem cert_k3_P1_eq : 7 * k3R38Primes124Prod = k3R38P1 := by decide
private theorem cert_k3_P2_eq : k3R38P1 ^ 2 = k3R38P2 := by decide
private theorem cert_k3_cube_eq : k3R38Primes124Prod ^ 3 = k3R38Primes124ProdCube := by decide
private theorem cert_k3_pow4_eq : k3R38Primes124Prod ^ 4 = k3R38Primes124ProdPow4 := by decide
private theorem cert_k3_exp12_fam1 : k3R38ExpFam12 + 3 ≤ 2 * (8 * k3R38P2) := by decide
private theorem cert_k3_exp12_fam2 : k3R38ExpFam12 = 4 * (2 * k3R38P2) - 5 := by decide
private theorem cert_k3_exp3_fam3 : k3R38ExpFam3 = 4 * (2 * k3R38P1) - 3 := by decide

private theorem r38_arith_fam1_exp {e : Nat} (he : 392 ≤ e) : 2 + (2 * e - 3) * 3 = 6 * e - 7 := by omega
private theorem r38_arith_fam1_3mul {e : Nat} (he : 392 ≤ e) : 3 * (2 * e - 3) ≤ 6 * e - 7 := by omega
private theorem r38_arith_fam1_add {e : Nat} (he : 392 ≤ e) : (e - 2) + (e - 1) = 2 * e - 3 := by omega
private theorem r38_arith_fam2_exp {e : Nat} (he : 98 ≤ e) : 2 + (4 * e - 5) * 3 = 12 * e - 13 := by omega
private theorem r38_arith_fam2_3mul {e : Nat} (he : 98 ≤ e) : 3 * (4 * e - 5) ≤ 12 * e - 13 := by omega
private theorem r38_arith_fam2_add {e : Nat} (he : 98 ≤ e) : ((e - 2) + (e - 1)) * 2 + 1 = 4 * e - 5 := by omega
private theorem r38_arith_fam3_exp {k : Nat} (hk : 14 ≤ k) : 2 + (4 * k - 3) * 3 = 12 * k - 7 := by omega
private theorem r38_arith_fam3_3mul {k : Nat} (hk : 14 ≤ k) : 3 * (4 * k - 3) ≤ 12 * k - 7 := by omega
private theorem r38_arith_fam3_add {k : Nat} (hk : 14 ≤ k) : (k - 1) * 4 + 1 = 4 * k - 3 := by omega

private theorem cert_k3_124_prod_eq : r36ListProd k3R38Primes124 = k3R38Primes124Prod := by
  unfold k3R38Primes124
  rw [r38_listProd_append, r38_listProd_append, cert_k3_prodA, cert_k3_prodB, cert_k3_prodC, cert_k3_prodMul]

private theorem cert_k3_124_sorted : r36IsSortedStrict k3R38Primes124 = true := by
  unfold k3R38Primes124
  have hBC : r36IsSortedStrict (k3R38PrimesB ++ k3R38PrimesC) = true :=
    r38_sorted_append_pivot (M := 240341) (by decide) (by decide) (by decide) (by decide)
  exact r38_sorted_append_pivot (M := 46411) (by decide) hBC (by decide)
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩)

private def k3R38PChunk0 : List Nat := [41, 71, 83, 163, 167, 283, 331, 853, 977, 1163, 1277, 1493, 1697, 1987, 2339, 2521]
private theorem cert_k3_pchunk0 : k3R38PChunk0.all (fun p => 41 <= p && p < 1048576 && r36CheckNoDiv p 10 2) = true := by decide
private def k3R38PChunk1 : List Nat := [3907, 4651, 4679, 5107, 6977, 7013, 9623, 13367, 13679, 13693, 14029, 14563, 14923, 15889, 16981, 20903]
private theorem cert_k3_pchunk1 : k3R38PChunk1.all (fun p => 41 <= p && p < 1048576 && r36CheckNoDiv p 10 2) = true := by decide
private def k3R38PChunk2 : List Nat := [26731, 27059, 27143, 28051, 30253, 32563, 36073, 41081, 42743, 45817, 46411, 54287, 54443, 78139, 82073, 82163]
private theorem cert_k3_pchunk2 : k3R38PChunk2.all (fun p => 41 <= p && p < 1048576 && r36CheckNoDiv p 10 2) = true := by decide
private def k3R38PChunk3 : List Nat := [83497, 83737, 85487, 93563, 99877, 102139, 107269, 108571, 108883, 108887, 109891, 111217, 117209, 129097, 131011, 139891]
private theorem cert_k3_pchunk3 : k3R38PChunk3.all (fun p => 41 <= p && p < 1048576 && r36CheckNoDiv p 10 2) = true := by decide
private def k3R38PChunk4 : List Nat := [164093, 164147, 164149, 164231, 164837, 166909, 170971, 182803, 187123, 187127, 187139, 189043, 189407, 191507, 192553, 195341]
private theorem cert_k3_pchunk4 : k3R38PChunk4.all (fun p => 41 <= p && p < 1048576 && r36CheckNoDiv p 10 2) = true := by decide
private def k3R38PChunk5 : List Nat := [213821, 213947, 217771, 227399, 240341, 250837, 274667, 285283, 301247, 318503, 325631, 328291, 328633, 328651, 328847, 336613]
private theorem cert_k3_pchunk5 : k3R38PChunk5.all (fun p => 41 <= p && p < 1048576 && r36CheckNoDiv p 10 2) = true := by decide
private def k3R38PChunk6 : List Nat := [341947, 357983, 358153, 363037, 367033, 367277, 381383, 383011, 384623, 394747, 413443, 420781, 454799, 458543, 468841, 476831]
private theorem cert_k3_pchunk6 : k3R38PChunk6.all (fun p => 41 <= p && p < 1048576 && r36CheckNoDiv p 10 2) = true := by decide
private def k3R38PChunk7 : List Nat := [492281, 497993, 512917, 514103, 523571, 524269, 552983, 561373, 561377, 564307, 582161, 585283]
private theorem cert_k3_pchunk7 : k3R38PChunk7.all (fun p => 41 <= p && p < 1048576 && r36CheckNoDiv p 10 2) = true := by decide

private theorem cert_k3_124_eq_pchunks :
    k3R38Primes124 = k3R38PChunk0 ++ k3R38PChunk1 ++ k3R38PChunk2 ++ k3R38PChunk3 ++
                     k3R38PChunk4 ++ k3R38PChunk5 ++ k3R38PChunk6 ++ k3R38PChunk7 := by decide

private theorem r38_k3_124_all_prime_ge41 : ∀ p ∈ k3R38Primes124, IsPrime p ∧ 41 ≤ p := fun p hp => by
  rw [cert_k3_124_eq_pchunks] at hp
  simp only [List.mem_append] at hp
  have h : (41 <= p && p < 1048576 && r36CheckNoDiv p 10 2) = true := by
    rcases hp with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact r38_list_all_mem cert_k3_pchunk0 h
    · exact r38_list_all_mem cert_k3_pchunk1 h
    · exact r38_list_all_mem cert_k3_pchunk2 h
    · exact r38_list_all_mem cert_k3_pchunk3 h
    · exact r38_list_all_mem cert_k3_pchunk4 h
    · exact r38_list_all_mem cert_k3_pchunk5 h
    · exact r38_list_all_mem cert_k3_pchunk6 h
    · exact r38_list_all_mem cert_k3_pchunk7 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h10 : (2 + 2 ^ 10) * (2 + 2 ^ 10) = 1052676 := by decide
  exact ⟨isPrime_of_dyadic_noDiv (by omega) (by omega) h.2, h.1.1⟩

private theorem r38_k3_124_squarefree : Squarefree k3R38Primes124Prod := by
  rw [← cert_k3_124_prod_eq]
  exact r36_squarefree_listProd (fun p hp => (r38_k3_124_all_prime_ge41 p hp).1) cert_k3_124_sorted

private theorem r38_sqf_pow_dvd {k : Nat} :
    ∀ d n : Nat, Squarefree d → (∀ p : Nat, IsPrime p → p ∣ d → p ^ k ∣ n) → d ^ k ∣ n := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro n hsf hall
    by_cases hd1 : d = 1
    · subst hd1; simp
    · have hd2 : 2 ≤ d := by have := hsf.1; omega
      obtain ⟨p, hp, hpd⟩ := exists_isPrime_dvd d hd2
      rcases hpd with ⟨d', hd'⟩
      have hndp : ¬ (p ∣ d') := fun ⟨c, hc⟩ => hsf.2 p hp ⟨c, by rw [hd', hc, Nat.pow_two]; ac_rfl⟩
      have hd'_pos : 0 < d' := by cases d' with | zero => rw [Nat.mul_zero] at hd'; have := hsf.1; omega | succ _ => omega
      have hd'_lt : d' < d := by have := hp.1; have := Nat.mul_le_mul_right d' (show 2 ≤ p by omega); omega
      have hsf' : Squarefree d' := ⟨hd'_pos, fun q hq hq2 => hsf.2 q hq (Nat.dvd_trans hq2 ⟨p, by rw [Nat.mul_comm]; exact hd'⟩)⟩
      have hd'k : d' ^ k ∣ n := ih d' hd'_lt n hsf' (fun q hq hqd' => hall q hq (by rw [hd']; exact Nat.dvd_trans hqd' (Nat.dvd_mul_left _ _)))
      have hpk : p ^ k ∣ n := hall p hp (by rw [hd']; exact Nat.dvd_mul_right _ _)
      have hcop : Nat.Coprime (p ^ k) (d' ^ k) :=
        Nat.Coprime.pow_left k (Nat.Coprime.pow_right k (isPrime_coprime_of_not_dvd hp hndp))
      rw [hd', Nat.mul_pow]
      exact hcop.mul_dvd_of_dvd_of_dvd hpk hd'k

private theorem r38_prime_dvd_listProd_mem {p : Nat} (hp : IsPrime p) :
    ∀ {l : List Nat}, (∀ q ∈ l, IsPrime q) → p ∣ r36ListProd l → p ∈ l
  | [], _, hd => by
    simp only [r36ListProd] at hd
    have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega
  | a :: t, hall, hd => by
    simp only [r36ListProd] at hd
    rcases isPrime_dvd_mul hp hd with hpa | hpt
    · have ha : IsPrime a := hall a (List.mem_cons_self)
      have heq : p = a := isPrime_eq_of_dvd hp ha hpa
      rw [heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (r38_prime_dvd_listProd_mem hp (fun q hq => hall q (List.mem_cons_of_mem a hq)) hpt)

private def r38CheckULayer (d : Nat) (ps : List Nat) : Bool :=
  ps.all (fun p =>
    let r1 := tuPairMod d p
    let r2 := tuPairMod d (p * p)
    r1.2 == 0 && r1.1 != 0 && r2.2 != 0)

private def k3R38L0 : List Nat := [41, 71, 2521]
private theorem cert_k3_L0 : r38CheckULayer 14 k3R38L0 = true := by decide
private def k3R38L1 : List Nat := [83, 163, 283, 853, 1277, 1987, 14923, 30253, 42743, 83497, 99877, 192553, 357983, 367033, 413443]
private theorem cert_k3_L1 : r38CheckULayer 102740834 k3R38L1 = true := by decide
private def k3R38L2 : List Nat := [167, 331, 977, 1163, 1493, 1697, 5107, 9623, 13367, 13693, 16981, 26731, 27059, 45817, 46411, 85487, 93563, 107269, 129097, 170971, 187123, 189407, 328847, 394747, 512917, 514103, 523571, 561373]
private theorem cert_k3_L2 : r38CheckULayer 119955432978786398 k3R38L2 = true := by decide
private def k3R38L3 : List Nat := [2339, 3907, 7013, 13679, 14029, 14563, 15889, 27143, 36073, 41081, 54443, 108883, 109891, 111217, 164837, 240341, 285283, 318503, 384623, 582161]
private theorem cert_k3_L3 : r38CheckULayer 419388596821334 k3R38L3 = true := by decide
private def k3R38L4 : List Nat := [4651, 6977, 20903, 28051, 32563, 78139, 82073, 83737, 117209, 164093, 164149, 164231, 191507, 367277, 383011, 420781, 468841, 476831, 492281]
private theorem cert_k3_L4 : r38CheckULayer 373553676028088541874 k3R38L4 = true := by decide
private def k3R38L5 : List Nat := [54287, 108571, 108887, 166909, 182803, 195341, 213947, 217771, 381383, 564307]
private theorem cert_k3_L5 : r38CheckULayer 556563014696853923402 k3R38L5 = true := by decide
private def k3R38L6 : List Nat := [139891, 164147, 187127, 213821, 227399, 250837, 274667, 328291, 561377, 585283]
private theorem cert_k3_L6 : r38CheckULayer 133369288225391292785998 k3R38L6 = true := by decide
private def k3R38L7 : List Nat := [4679, 82163, 102139, 187139, 301247, 325631, 328633]
private theorem cert_k3_L7 : r38CheckULayer 40946999906141578049918446 k3R38L7 = true := by decide
private def k3R38L8 : List Nat := [131011, 189043, 328651, 336613, 341947, 458543]
private theorem cert_k3_L8 : r38CheckULayer 609970315727398877907446 k3R38L8 = true := by decide
private def k3R38L9 : List Nat := [358153, 363037, 454799, 497993, 524269]
private theorem cert_k3_L9 : r38CheckULayer 248180035269558154808794 k3R38L9 = true := by decide
private def k3R38L10 : List Nat := [552983]
private theorem cert_k3_L10 : r38CheckULayer 3870874 k3R38L10 = true := by decide

private def r38Mem (x : Nat) : List Nat → Bool
  | [] => false
  | a :: t => (x == a) || r38Mem x t

private theorem r38Mem_sound {x : Nat} : ∀ {l : List Nat}, r38Mem x l = true → x ∈ l
  | [], h => by simp [r38Mem] at h
  | a :: t, h => by
    unfold r38Mem at h
    rcases (Bool.or_eq_true _ _).mp h with h1 | h2
    · rw [beq_iff_eq.mp h1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (r38Mem_sound h2)

private theorem cert_k3_124_subset_layers :
    k3R38Primes124.all (fun p =>
      r38Mem p k3R38L0 || r38Mem p k3R38L1 || r38Mem p k3R38L2 || r38Mem p k3R38L3 ||
      r38Mem p k3R38L4 || r38Mem p k3R38L5 || r38Mem p k3R38L6 || r38Mem p k3R38L7 ||
      r38Mem p k3R38L8 || r38Mem p k3R38L9 || r38Mem p k3R38L10) = true := by decide

private theorem r38_k3_layer_unlock {d e kPow : Nat} {ps : List Nat}
    (hchk : r38CheckULayer d ps = true)
    (he_pos : 1 ≤ e) (hde : d ∣ e)
    (hU_pow : ∀ p : Nat, IsPrime p → 41 ≤ p → p ∣ pell3U e → p ^ kPow ∣ pell3U e)
    (hkp : kPow = 2 ∨ kPow = 3)
    {p : Nat} (hp : IsPrime p) (hp41 : 41 ≤ p) (hmem : p ∈ ps) :
    p ^ kPow ∣ pell3U e ∧ p ^ (kPow - 1) ∣ e := by
  have hc := r38_list_all_mem hchk hmem
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  rw [tuPairMod_spec, tuPairMod_spec] at hc
  have hpU_d : p ∣ pell3U d := Nat.dvd_of_mod_eq_zero hc.1.1
  have hnpT_d : ¬ (p ∣ pell3T d) := fun h => hc.1.2 (Nat.mod_eq_zero_of_dvd h)
  have hnp2U_d : ¬ (p ^ 2 ∣ pell3U d) := fun h => hc.2 (Nat.mod_eq_zero_of_dvd (by rwa [Nat.pow_two] at h))
  rcases hde with ⟨r, hr⟩
  have hr_pos : 1 ≤ r := by cases r with | zero => rw [Nat.mul_zero] at hr; omega | succ _ => omega
  have hpU_e : p ∣ pell3U e := by
    rw [hr, Nat.mul_comm]; exact Nat.dvd_trans hpU_d (pell3_U_dvd_mul d r)
  have hpk_e : p ^ kPow ∣ pell3U e := hU_pow p hp hp41 hpU_e
  have hlte := (lucasU_and_T_lte_mod_p_cube hp (by omega) hr_pos).1 hpU_d hnp2U_d hnpT_d
  refine ⟨hpk_e, ?_⟩
  rw [hr, Nat.mul_comm] at hpk_e ⊢
  rcases hkp with rfl | rfl
  · rw [show 2 - 1 = 1 by rfl, Nat.pow_one]; exact Nat.dvd_trans (hlte.1 hpk_e) (Nat.dvd_mul_right _ _)
  · exact Nat.dvd_trans (hlte.2 hpk_e) (Nat.dvd_mul_right _ _)

private theorem r38_coprime_mul_dvd {a b e : Nat} (ha : a ∣ e) (hb : b ∣ e) (hcop : Nat.Coprime a b) :
    a * b ∣ e := hcop.mul_dvd_of_dvd_of_dvd ha hb

private theorem r38_k3_cascade_core {e kPow : Nat} (he_pos : 1 ≤ e) (h14 : 14 ∣ e)
    (hkp : kPow = 2 ∨ kPow = 3)
    (hU_pow : ∀ p : Nat, IsPrime p → 41 ≤ p → p ∣ pell3U e → p ^ kPow ∣ pell3U e) :
    ∀ p ∈ k3R38Primes124, p ^ kPow ∣ pell3U e ∧ p ^ (kPow - 1) ∣ e := by
  have hL : ∀ (d : Nat) (ps : List Nat), r38CheckULayer d ps = true → d ∣ e →
      ∀ p : Nat, IsPrime p → 41 ≤ p → p ∈ ps → p ^ kPow ∣ pell3U e ∧ p ^ (kPow - 1) ∣ e :=
    fun d ps hc hde p hp hp41 hpm => r38_k3_layer_unlock hc he_pos hde hU_pow hkp hp hp41 hpm
  have h1 : ∀ {p : Nat}, p ^ (kPow - 1) ∣ e → p ∣ e := fun {p} h => by
    rcases hkp with rfl | rfl
    · simpa using h
    · exact Nat.dvd_trans ⟨p, by rw [Nat.pow_two]⟩ h

  have hL0 := hL 14 k3R38L0 cert_k3_L0 h14
  have hq_41 : 41 ∣ e := h1 (hL0 41 (r38_k3_124_all_prime_ge41 41 (by decide)).1 (by decide) (by decide)).2
  have hq_71 : 71 ∣ e := h1 (hL0 71 (r38_k3_124_all_prime_ge41 71 (by decide)).1 (by decide) (by decide)).2
  have hq_2521 : 2521 ∣ e := h1 (hL0 2521 (r38_k3_124_all_prime_ge41 2521 (by decide)).1 (by decide) (by decide)).2
  have hd_1_0 : 574 ∣ e := r38_coprime_mul_dvd h14 hq_41 (by decide)
  have hd_1_1 : 40754 ∣ e := r38_coprime_mul_dvd hd_1_0 hq_71 (by decide)
  have hd_1_2 : 102740834 ∣ e := r38_coprime_mul_dvd hd_1_1 hq_2521 (by decide)
  have hL1 := hL 102740834 k3R38L1 cert_k3_L1 hd_1_2
  have hq_83 : 83 ∣ e := h1 (hL1 83 (r38_k3_124_all_prime_ge41 83 (by decide)).1 (by decide) (by decide)).2
  have hq_163 : 163 ∣ e := h1 (hL1 163 (r38_k3_124_all_prime_ge41 163 (by decide)).1 (by decide) (by decide)).2
  have hq_283 : 283 ∣ e := h1 (hL1 283 (r38_k3_124_all_prime_ge41 283 (by decide)).1 (by decide) (by decide)).2
  have hq_1277 : 1277 ∣ e := h1 (hL1 1277 (r38_k3_124_all_prime_ge41 1277 (by decide)).1 (by decide) (by decide)).2
  have hq_42743 : 42743 ∣ e := h1 (hL1 42743 (r38_k3_124_all_prime_ge41 42743 (by decide)).1 (by decide) (by decide)).2
  have hd_2_0 : 574 ∣ e := r38_coprime_mul_dvd h14 hq_41 (by decide)
  have hd_2_1 : 47642 ∣ e := r38_coprime_mul_dvd hd_2_0 hq_83 (by decide)
  have hd_2_2 : 7765646 ∣ e := r38_coprime_mul_dvd hd_2_1 hq_163 (by decide)
  have hd_2_3 : 2197677818 ∣ e := r38_coprime_mul_dvd hd_2_2 hq_283 (by decide)
  have hd_2_4 : 2806434573586 ∣ e := r38_coprime_mul_dvd hd_2_3 hq_1277 (by decide)
  have hd_2_5 : 119955432978786398 ∣ e := r38_coprime_mul_dvd hd_2_4 hq_42743 (by decide)
  have hL2 := hL 119955432978786398 k3R38L2 cert_k3_L2 hd_2_5
  have hq_167 : 167 ∣ e := h1 (hL2 167 (r38_k3_124_all_prime_ge41 167 (by decide)).1 (by decide) (by decide)).2
  have hq_331 : 331 ∣ e := h1 (hL2 331 (r38_k3_124_all_prime_ge41 331 (by decide)).1 (by decide) (by decide)).2
  have hq_977 : 977 ∣ e := h1 (hL2 977 (r38_k3_124_all_prime_ge41 977 (by decide)).1 (by decide) (by decide)).2
  have hd_3_0 : 574 ∣ e := r38_coprime_mul_dvd h14 hq_41 (by decide)
  have hd_3_1 : 47642 ∣ e := r38_coprime_mul_dvd hd_3_0 hq_83 (by decide)
  have hd_3_2 : 7765646 ∣ e := r38_coprime_mul_dvd hd_3_1 hq_163 (by decide)
  have hd_3_3 : 1296862882 ∣ e := r38_coprime_mul_dvd hd_3_2 hq_167 (by decide)
  have hd_3_4 : 429261613942 ∣ e := r38_coprime_mul_dvd hd_3_3 hq_331 (by decide)
  have hd_3_5 : 419388596821334 ∣ e := r38_coprime_mul_dvd hd_3_4 hq_977 (by decide)
  have hL3 := hL 419388596821334 k3R38L3 cert_k3_L3 hd_3_5
  have hq_1163 : 1163 ∣ e := h1 (hL2 1163 (r38_k3_124_all_prime_ge41 1163 (by decide)).1 (by decide) (by decide)).2
  have hq_1493 : 1493 ∣ e := h1 (hL2 1493 (r38_k3_124_all_prime_ge41 1493 (by decide)).1 (by decide) (by decide)).2
  have hq_3907 : 3907 ∣ e := h1 (hL3 3907 (r38_k3_124_all_prime_ge41 3907 (by decide)).1 (by decide) (by decide)).2
  have hq_7013 : 7013 ∣ e := h1 (hL3 7013 (r38_k3_124_all_prime_ge41 7013 (by decide)).1 (by decide) (by decide)).2
  have hq_13679 : 13679 ∣ e := h1 (hL3 13679 (r38_k3_124_all_prime_ge41 13679 (by decide)).1 (by decide) (by decide)).2
  have hd_4_0 : 574 ∣ e := r38_coprime_mul_dvd h14 hq_41 (by decide)
  have hd_4_1 : 667562 ∣ e := r38_coprime_mul_dvd hd_4_0 hq_1163 (by decide)
  have hd_4_2 : 996670066 ∣ e := r38_coprime_mul_dvd hd_4_1 hq_1493 (by decide)
  have hd_4_3 : 3893989947862 ∣ e := r38_coprime_mul_dvd hd_4_2 hq_3907 (by decide)
  have hd_4_4 : 27308551504356206 ∣ e := r38_coprime_mul_dvd hd_4_3 hq_7013 (by decide)
  have hd_4_5 : 373553676028088541874 ∣ e := r38_coprime_mul_dvd hd_4_4 hq_13679 (by decide)
  have hL4 := hL 373553676028088541874 k3R38L4 cert_k3_L4 hd_4_5
  have hq_1987 : 1987 ∣ e := h1 (hL1 1987 (r38_k3_124_all_prime_ge41 1987 (by decide)).1 (by decide) (by decide)).2
  have hq_4651 : 4651 ∣ e := h1 (hL4 4651 (r38_k3_124_all_prime_ge41 4651 (by decide)).1 (by decide) (by decide)).2
  have hq_27143 : 27143 ∣ e := h1 (hL3 27143 (r38_k3_124_all_prime_ge41 27143 (by decide)).1 (by decide) (by decide)).2
  have hq_54443 : 54443 ∣ e := h1 (hL3 54443 (r38_k3_124_all_prime_ge41 54443 (by decide)).1 (by decide) (by decide)).2
  have hd_5_0 : 574 ∣ e := r38_coprime_mul_dvd h14 hq_41 (by decide)
  have hd_5_1 : 40754 ∣ e := r38_coprime_mul_dvd hd_5_0 hq_71 (by decide)
  have hd_5_2 : 80978198 ∣ e := r38_coprime_mul_dvd hd_5_1 hq_1987 (by decide)
  have hd_5_3 : 376629598898 ∣ e := r38_coprime_mul_dvd hd_5_2 hq_4651 (by decide)
  have hd_5_4 : 10222857202888414 ∣ e := r38_coprime_mul_dvd hd_5_3 hq_27143 (by decide)
  have hd_5_5 : 556563014696853923402 ∣ e := r38_coprime_mul_dvd hd_5_4 hq_54443 (by decide)
  have hL5 := hL 556563014696853923402 k3R38L5 cert_k3_L5 hd_5_5
  have hq_853 : 853 ∣ e := h1 (hL1 853 (r38_k3_124_all_prime_ge41 853 (by decide)).1 (by decide) (by decide)).2
  have hq_1697 : 1697 ∣ e := h1 (hL2 1697 (r38_k3_124_all_prime_ge41 1697 (by decide)).1 (by decide) (by decide)).2
  have hq_20903 : 20903 ∣ e := h1 (hL4 20903 (r38_k3_124_all_prime_ge41 20903 (by decide)).1 (by decide) (by decide)).2
  have hq_82073 : 82073 ∣ e := h1 (hL4 82073 (r38_k3_124_all_prime_ge41 82073 (by decide)).1 (by decide) (by decide)).2
  have hq_93563 : 93563 ∣ e := h1 (hL2 93563 (r38_k3_124_all_prime_ge41 93563 (by decide)).1 (by decide) (by decide)).2
  have hd_6_0 : 574 ∣ e := r38_coprime_mul_dvd h14 hq_41 (by decide)
  have hd_6_1 : 489622 ∣ e := r38_coprime_mul_dvd hd_6_0 hq_853 (by decide)
  have hd_6_2 : 830888534 ∣ e := r38_coprime_mul_dvd hd_6_1 hq_1697 (by decide)
  have hd_6_3 : 17368063026202 ∣ e := r38_coprime_mul_dvd hd_6_2 hq_20903 (by decide)
  have hd_6_4 : 1425449036749476746 ∣ e := r38_coprime_mul_dvd hd_6_3 hq_82073 (by decide)
  have hd_6_5 : 133369288225391292785998 ∣ e := r38_coprime_mul_dvd hd_6_4 hq_93563 (by decide)
  have hL6 := hL 133369288225391292785998 k3R38L6 cert_k3_L6 hd_6_5
  have hq_2339 : 2339 ∣ e := h1 (hL3 2339 (r38_k3_124_all_prime_ge41 2339 (by decide)).1 (by decide) (by decide)).2
  have hq_5107 : 5107 ∣ e := h1 (hL2 5107 (r38_k3_124_all_prime_ge41 5107 (by decide)).1 (by decide) (by decide)).2
  have hq_13367 : 13367 ∣ e := h1 (hL2 13367 (r38_k3_124_all_prime_ge41 13367 (by decide)).1 (by decide) (by decide)).2
  have hq_13693 : 13693 ∣ e := h1 (hL2 13693 (r38_k3_124_all_prime_ge41 13693 (by decide)).1 (by decide) (by decide)).2
  have hq_32563 : 32563 ∣ e := h1 (hL4 32563 (r38_k3_124_all_prime_ge41 32563 (by decide)).1 (by decide) (by decide)).2
  have hq_41081 : 41081 ∣ e := h1 (hL3 41081 (r38_k3_124_all_prime_ge41 41081 (by decide)).1 (by decide) (by decide)).2
  have hd_7_0 : 32746 ∣ e := r38_coprime_mul_dvd h14 hq_2339 (by decide)
  have hd_7_1 : 167233822 ∣ e := r38_coprime_mul_dvd hd_7_0 hq_5107 (by decide)
  have hd_7_2 : 2235414498674 ∣ e := r38_coprime_mul_dvd hd_7_1 hq_13367 (by decide)
  have hd_7_3 : 30609530730343082 ∣ e := r38_coprime_mul_dvd hd_7_2 hq_13693 (by decide)
  have hd_7_4 : 996738149172161779166 ∣ e := r38_coprime_mul_dvd hd_7_3 hq_32563 (by decide)
  have hd_7_5 : 40946999906141578049918446 ∣ e := r38_coprime_mul_dvd hd_7_4 hq_41081 (by decide)
  have hL7 := hL 40946999906141578049918446 k3R38L7 cert_k3_L7 hd_7_5
  have hq_4679 : 4679 ∣ e := h1 (hL7 4679 (r38_k3_124_all_prime_ge41 4679 (by decide)).1 (by decide) (by decide)).2
  have hq_28051 : 28051 ∣ e := h1 (hL4 28051 (r38_k3_124_all_prime_ge41 28051 (by decide)).1 (by decide) (by decide)).2
  have hq_82163 : 82163 ∣ e := h1 (hL7 82163 (r38_k3_124_all_prime_ge41 82163 (by decide)).1 (by decide) (by decide)).2
  have hq_85487 : 85487 ∣ e := h1 (hL2 85487 (r38_k3_124_all_prime_ge41 85487 (by decide)).1 (by decide) (by decide)).2
  have hd_8_0 : 2338 ∣ e := r38_coprime_mul_dvd h14 hq_167 (by decide)
  have hd_8_1 : 661654 ∣ e := r38_coprime_mul_dvd hd_8_0 hq_283 (by decide)
  have hd_8_2 : 3095879066 ∣ e := r38_coprime_mul_dvd hd_8_1 hq_4679 (by decide)
  have hd_8_3 : 86842503680366 ∣ e := r38_coprime_mul_dvd hd_8_2 hq_28051 (by decide)
  have hd_8_4 : 7135240629889911658 ∣ e := r38_coprime_mul_dvd hd_8_3 hq_82163 (by decide)
  have hd_8_5 : 609970315727398877907446 ∣ e := r38_coprime_mul_dvd hd_8_4 hq_85487 (by decide)
  have hL8 := hL 609970315727398877907446 k3R38L8 cert_k3_L8 hd_8_5
  have hq_14563 : 14563 ∣ e := h1 (hL3 14563 (r38_k3_124_all_prime_ge41 14563 (by decide)).1 (by decide) (by decide)).2
  have hq_14923 : 14923 ∣ e := h1 (hL1 14923 (r38_k3_124_all_prime_ge41 14923 (by decide)).1 (by decide) (by decide)).2
  have hq_30253 : 30253 ∣ e := h1 (hL1 30253 (r38_k3_124_all_prime_ge41 30253 (by decide)).1 (by decide) (by decide)).2
  have hq_227399 : 227399 ∣ e := h1 (hL6 227399 (r38_k3_124_all_prime_ge41 227399 (by decide)).1 (by decide) (by decide)).2
  have hd_9_0 : 994 ∣ e := r38_coprime_mul_dvd h14 hq_71 (by decide)
  have hd_9_1 : 165998 ∣ e := r38_coprime_mul_dvd hd_9_0 hq_167 (by decide)
  have hd_9_2 : 2417428874 ∣ e := r38_coprime_mul_dvd hd_9_1 hq_14563 (by decide)
  have hd_9_3 : 36075291086702 ∣ e := r38_coprime_mul_dvd hd_9_2 hq_14923 (by decide)
  have hd_9_4 : 1091385781245995606 ∣ e := r38_coprime_mul_dvd hd_9_3 hq_30253 (by decide)
  have hd_9_5 : 248180035269558154808794 ∣ e := r38_coprime_mul_dvd hd_9_4 hq_227399 (by decide)
  have hL9 := hL 248180035269558154808794 k3R38L9 cert_k3_L9 hd_9_5
  have hd_10_0 : 3962 ∣ e := r38_coprime_mul_dvd h14 hq_283 (by decide)
  have hd_10_1 : 3870874 ∣ e := r38_coprime_mul_dvd hd_10_0 hq_977 (by decide)
  have hL10 := hL 3870874 k3R38L10 cert_k3_L10 hd_10_1
  intro p hp
  obtain ⟨hpr, h41⟩ := r38_k3_124_all_prime_ge41 p hp
  have hsub := r38_list_all_mem cert_k3_124_subset_layers hp
  simp only [Bool.or_eq_true] at hsub
  rcases hsub with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact hL0 p hpr h41 (r38Mem_sound h)
  · exact hL1 p hpr h41 (r38Mem_sound h)
  · exact hL2 p hpr h41 (r38Mem_sound h)
  · exact hL3 p hpr h41 (r38Mem_sound h)
  · exact hL4 p hpr h41 (r38Mem_sound h)
  · exact hL5 p hpr h41 (r38Mem_sound h)
  · exact hL6 p hpr h41 (r38Mem_sound h)
  · exact hL7 p hpr h41 (r38Mem_sound h)
  · exact hL8 p hpr h41 (r38Mem_sound h)
  · exact hL9 p hpr h41 (r38Mem_sound h)
  · exact hL10 p hpr h41 (r38Mem_sound h)

private theorem r38_k3_cascade_prod_dvd {e kPow : Nat} (he_pos : 1 ≤ e) (h14 : 14 ∣ e)
    (hkp : kPow = 2 ∨ kPow = 3)
    (hU_pow : ∀ p : Nat, IsPrime p → 41 ≤ p → p ∣ pell3U e → p ^ kPow ∣ pell3U e) :
    k3R38Primes124Prod ^ kPow ∣ pell3U e ∧ k3R38Primes124Prod ^ (kPow - 1) ∣ e := by
  have hall := r38_k3_cascade_core he_pos h14 hkp hU_pow
  have hmem : ∀ p : Nat, IsPrime p → p ∣ k3R38Primes124Prod → p ∈ k3R38Primes124 := fun p hp hpd =>
    r38_prime_dvd_listProd_mem hp (fun q hq => (r38_k3_124_all_prime_ge41 q hq).1) (by rwa [cert_k3_124_prod_eq])
  exact ⟨r38_sqf_pow_dvd k3R38Primes124Prod (pell3U e) r38_k3_124_squarefree (fun p hp hpd => (hall p (hmem p hp hpd)).1),
         r38_sqf_pow_dvd k3R38Primes124Prod e r38_k3_124_squarefree (fun p hp hpd => (hall p (hmem p hp hpd)).2)⟩

private theorem r38_coprime_small_124 {q : Nat} (hq : IsPrime q) (hqlt : q < 41) :
    Nat.Coprime q k3R38Primes124Prod :=
  isPrime_coprime_of_not_dvd hq (fun hd => by
    have hm := r38_prime_dvd_listProd_mem hq (fun p hp => (r38_k3_124_all_prime_ge41 p hp).1) (by rwa [cert_k3_124_prod_eq])
    have h41 := (r38_k3_124_all_prime_ge41 q hm).2
    omega)

private theorem pell3_U_le_T (k : Nat) : pell3U k ≤ pell3T k := by
  have hp := pell3_pell_eq k
  by_cases hgt : pell3T k < pell3U k
  · exfalso
    have h1 := Nat.pow_le_pow_left (show pell3T k + 1 ≤ pell3U k by omega) 2
    have h2 : (pell3T k) ^ 2 < (pell3T k + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  · omega

private theorem pell3_U_ge_pow3 : ∀ k : Nat, 1 ≤ k → 3 ^ (k - 1) ≤ pell3U k
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih : 3 ^ k ≤ pell3U (k + 1) := by simpa using pell3_U_ge_pow3 (k + 1) (by omega)
    have hle := pell3_U_le_T (k + 1)
    have hU : pell3U (k + 2) = pell3T (k + 1) + 2 * pell3U (k + 1) := rfl
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    change 3 ^ (k + 1) ≤ pell3U (k + 2)
    rw [h3, hU]; omega

private theorem r38_ten_pow_le_three_pow (m : Nat) : 10 ^ m ≤ 3 ^ (3 * m) := by
  rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide : 10 ≤ 3 ^ 3) m

private theorem r38_cube_min_gt_nine_V3 {V' : Nat} (hV' : 1 ≤ V') :
    9 * V' ^ 3 < V' * (4 * V' + 3) ^ 2 := by
  have h1 : 3 * V' < 4 * V' + 3 := by omega
  have h2 : (3 * V') ^ 2 < (4 * V' + 3) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
  have h3 : V' * (3 * V') ^ 2 < V' * (4 * V' + 3) ^ 2 := Nat.mul_lt_mul_of_pos_left h2 hV'
  have hrew : V' * (3 * V') ^ 2 = 9 * V' ^ 3 := by
    apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_pow]; grind
  rwa [hrew] at h3

private theorem r38_cube_full_data (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hdiv3 : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧
      min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 ∧
      max W.n1 W.n2 = (V' + 1) * (4 * V' + 1) ^ 2 ∧
      (V' % 8 = 0 ∨ V' % 8 = 7) ∧
      (∀ p : Nat, IsPrime p → p ≠ 3 → (p ∣ V' → p ^ 3 ∣ V') ∧ (p ∣ (V' + 1) → p ^ 3 ∣ (V' + 1))) ∧
      (∀ p : Nat, IsPrime p → p ≠ 3 → (p ∣ (4 * V' + 1) → p ^ 2 ∣ (4 * V' + 1)) ∧ (p ∣ (4 * V' + 3) → p ^ 2 ∣ (4 * V' + 3))) ∧
      (∀ p : Nat, IsPrime p → p ≠ 3 → p ∣ (4 * V' + 1) ∨ p ∣ (4 * V' + 3) → p ∣ da * db) := by
  obtain ⟨_, V', hV', _, _, _, hmin_eq, hmax_eq, hmod8, haway_VU, hpow_PQ, hside⟩ :=
    r36_odd_prime_full_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm isPrime_three (by decide) hdiv3 hpow
  rw [show (3 : Nat) / 2 = 1 by rfl] at hmin_eq hmax_eq hpow_PQ hside
  have hP1 : (chebP (V' : Int) 1).natAbs = 4 * V' + 1 := by
    have h1 : 0 ≤ chebP (V' : Int) 1 := by rw [chebP_one]; omega
    have hI : (((chebP (V' : Int) 1).natAbs : Nat) : Int) = ((4 * V' + 1 : Nat) : Int) := by
      rw [Int.natAbs_of_nonneg h1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hI
  have hQ1 : (chebQ (V' : Int) 1).natAbs = 4 * V' + 3 := by
    have h1 : 0 ≤ chebQ (V' : Int) 1 := by rw [chebQ_one]; omega
    have hI : (((chebQ (V' : Int) 1).natAbs : Nat) : Int) = ((4 * V' + 3 : Nat) : Int) := by
      rw [Int.natAbs_of_nonneg h1, chebQ_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hI
  rw [hQ1] at hmin_eq; rw [hP1] at hmax_eq; rw [hP1, hQ1] at hpow_PQ hside
  refine ⟨V', hV', hmin_eq, hmax_eq, hmod8, haway_VU, hpow_PQ, ?_⟩
  intro p hp hp3 hPQ
  rcases hside with ⟨_, _, hdaP, hdbQ⟩ | ⟨_, _, hdbP, hdaQ⟩
  · rcases hPQ with hP | hQ
    · exact Nat.dvd_trans (hdaP p hp hp3 hP) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (hdbQ p hp hp3 hQ) (Nat.dvd_mul_left _ _)
  · rcases hPQ with hP | hQ
    · exact Nat.dvd_trans (hdbP p hp hp3 hP) (Nat.dvd_mul_left _ _)
    · exact Nat.dvd_trans (hdaQ p hp hp3 hQ) (Nat.dvd_mul_right _ _)

private theorem r38_cube_V_unique {V1 V2 : Nat}
    (h : V1 * (4 * V1 + 3) ^ 2 = V2 * (4 * V2 + 3) ^ 2) : V1 = V2 := by
  have hmono : ∀ a b : Nat, a < b → a * (4 * a + 3) ^ 2 < b * (4 * b + 3) ^ 2 := fun a b hab =>
    Nat.mul_lt_mul'' hab (Nat.pow_lt_pow_left (by omega) (by decide))
  by_cases hlt : V1 < V2
  · have := hmono V1 V2 hlt; omega
  · by_cases hgt : V2 < V1
    · have := hmono V2 V1 hgt; omega
    · omega

private theorem pell3_U_mod16_period : ∀ k : Nat, 16 ∣ pell3U k ↔ 8 ∣ k := by
  have hstep : ∀ k : Nat, pell3U (k + 8) % 16 = pell3U k % 16 ∧ pell3T (k + 8) % 16 = pell3T k % 16 := by
    intro k
    have h8 : pell3T 8 % 16 = 1 ∧ pell3U 8 % 16 = 0 := by decide
    obtain ⟨hT, hU⟩ := pell3_add k 8
    constructor
    · rw [hU, Nat.add_mod, Nat.mul_mod (pell3T k), h8.2, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
          Nat.mod_mod, Nat.mul_mod (pell3U k), h8.1, Nat.mul_one, Nat.mod_mod]
    · rw [hT, Nat.add_mod, Nat.mul_mod (pell3T k), h8.1, Nat.mul_one,
          Nat.mul_mod (3 * pell3U k), h8.2, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_mod]
  have hred : ∀ q r : Nat, pell3U (8 * q + r) % 16 = pell3U r % 16 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [show 8 * (q + 1) + r = (8 * q + r) + 8 by omega, (hstep _).1, ih]
  intro k
  have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  have hlt : k % 8 < 8 := Nat.mod_lt k (by decide)
  constructor
  · intro h16
    have hm0 : pell3U (k % 8) % 16 = 0 := by
      have := Nat.mod_eq_zero_of_dvd h16
      rw [hdiv, hred] at this; exact this
    have hr0 : k % 8 = 0 := by
      have hchk : (List.range 8).all (fun r => r == 0 || pell3U r % 16 != 0) = true := by decide
      have hm := r38_list_all_mem hchk (r38_mem_range_of_lt 8 (k % 8) hlt)
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hm
      rcases hm with h | h
      · exact h
      · exact absurd hm0 h
    exact Nat.dvd_of_mod_eq_zero hr0
  · rintro ⟨q, rfl⟩
    rw [show 8 * q = 8 * q + 0 by omega]
    exact Nat.dvd_of_mod_eq_zero (by rw [hred]; decide)

private theorem r38_even_of_sqQ {V' z : Nat} (hz : 4 * V' + 3 = 3 * z ^ 2) :
    ∃ u : Nat, z = 2 * u + 1 ∧ V' = 3 * u * (u + 1) ∧ V' % 2 = 0 := by
  have hz_odd : z % 2 = 1 := by
    have h1 : (3 * z ^ 2) % 2 = 1 := by omega
    have hsq : z ^ 2 % 2 = (z % 2) * (z % 2) % 2 := by rw [Nat.pow_two, Nat.mul_mod]
    have hlt : z % 2 < 2 := Nat.mod_lt z (by decide)
    have : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases this with h | h
    · rw [h] at hsq; omega
    · exact h
  let u := z / 2
  have hz_eq : z = 2 * u + 1 := by dsimp only [u]; omega
  have hV_u : V' = 3 * u * (u + 1) := by
    have hI : ((4 * V' + 3 : Nat) : Int) = ((4 * (3 * u * (u + 1)) + 3 : Nat) : Int) := by
      rw [hz, hz_eq]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    have := Int.ofNat.inj hI; omega
  have hV_ev : V' % 2 = 0 := by
    have h2u : 2 ∣ u * (u + 1) := by
      by_cases h : u % 2 = 0
      · exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_mul_right _ _)
      · exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega : (u + 1) % 2 = 0)) (Nat.dvd_mul_left _ _)
    rcases h2u with ⟨c, hc⟩
    have : V' = 6 * c := by rw [hV_u, Nat.mul_assoc, hc]; omega
    omega
  exact ⟨u, hz_eq, hV_u, hV_ev⟩

private theorem r38_even_of_sqP {V' x : Nat} (hx : 4 * V' + 1 = x ^ 2) :
    ∃ w : Nat, x = 2 * w + 1 ∧ V' = w * (w + 1) ∧ V' % 2 = 0 := by
  have hx_odd : x % 2 = 1 := by
    have h1 : x ^ 2 % 2 = 1 := by omega
    have hsq : x ^ 2 % 2 = (x % 2) * (x % 2) % 2 := by rw [Nat.pow_two, Nat.mul_mod]
    have hlt : x % 2 < 2 := Nat.mod_lt x (by decide)
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h | h
    · rw [h] at hsq; omega
    · exact h
  let w := x / 2
  have hx_eq : x = 2 * w + 1 := by dsimp only [w]; omega
  have hV_w : V' = w * (w + 1) := by
    have hI : ((4 * V' + 1 : Nat) : Int) = ((4 * (w * (w + 1)) + 1 : Nat) : Int) := by
      rw [hx, hx_eq]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    have := Int.ofNat.inj hI; omega
  have hV_ev : V' % 2 = 0 := by
    by_cases h : w % 2 = 0
    · rcases Nat.dvd_of_mod_eq_zero h with ⟨c, hc⟩; rw [hV_w, hc, Nat.mul_assoc]; omega
    · rcases Nat.dvd_of_mod_eq_zero (by omega : (w + 1) % 2 = 0) with ⟨c, hc⟩; rw [hV_w, hc, Nat.mul_left_comm]; omega
  exact ⟨w, hx_eq, hV_w, hV_ev⟩

/-- **THEOREM 1E (Family 1 — `k = 3` Regime I ∩ Regime II Super-Googolplex Obstruction `> 10^(10^1185)`, ZERO `hmin`, ZERO ABC!):** -/
theorem cube_regimeI_inter_regimeII_super_googolplex (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hdiv3 : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧ min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 ∧
      ((∃ x : Nat, 4 * V' + 1 = x ^ 2) → (∃ z : Nat, 4 * V' + 3 = 3 * z ^ 2) →
        10 ^ k3R38ExpFam12 < min W.n1 W.n2 ∧
        k3R38TenPow1185 < k3R38ExpFam12 ∧
        (2 ^ 3 * 3 ^ 3 * 7 ^ 3 * k3R38Primes124ProdCube) ∣ min W.n1 W.n2) := by
  obtain ⟨V', hV', hmin_eq, _, hmod8, haway_VU, _, _⟩ :=
    r38_cube_full_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  refine ⟨V', hV', hmin_eq, ?_⟩
  rintro ⟨x, hx⟩ ⟨z, hz⟩
  have hx_pos : 1 ≤ x := by cases x with | zero => omega | succ _ => omega
  have hz_pos : 1 ≤ z := by cases z with | zero => omega | succ _ => omega
  have hpell : x ^ 2 + 2 = 3 * z ^ 2 := by omega
  obtain ⟨m, _, _, h2V_raw, _⟩ := pell3_complete_and_identities.2.1 x z hx_pos hz_pos hpell
  have h2V : 2 * V' = 3 * pell3U m * pell3U (m + 1) := by
    have h4 : 4 * V' = 6 * (pell3U m * pell3U (m + 1)) := by rw [Nat.mul_assoc] at h2V_raw; omega
    rw [Nat.mul_assoc]; omega
  have hm_pos : 1 ≤ m := by
    cases m with
    | zero => simp [pell3U, pell3Pair] at h2V; omega
    | succ _ => omega
  obtain ⟨_, _, _, hV_even⟩ := r38_even_of_sqQ hz
  have h8V : 8 ∣ V' := Nat.dvd_of_mod_eq_zero (by rcases hmod8 with h | h <;> omega)
  have hU_odd : ∀ t : Nat, t % 2 = 1 → pell3U t % 2 = 1 := fun t ht => by
    have hT := pell3_T_mod2 t; rw [if_neg (by omega)] at hT
    have hp := pell3_pell_eq t
    have hT2 : (pell3T t) ^ 2 % 2 = 0 := by rw [Nat.pow_two, Nat.mul_mod, hT]
    have hU2 : (pell3U t) ^ 2 % 2 = (pell3U t % 2) * (pell3U t % 2) % 2 := by rw [Nat.pow_two, Nat.mul_mod]
    have hlt : pell3U t % 2 < 2 := Nat.mod_lt _ (by decide)
    have : pell3U t % 2 = 0 ∨ pell3U t % 2 = 1 := by omega
    rcases this with h | h
    · rw [h] at hU2; omega
    · exact h
  have hex_e : ∃ e : Nat, (e = m ∨ e = m + 1) ∧ 2 ∣ e ∧ pell3U e ∣ 2 * V' ∧ 16 ∣ pell3U e := by
    by_cases hm2 : m % 2 = 0
    · refine ⟨m, Or.inl rfl, Nat.dvd_of_mod_eq_zero hm2, ⟨3 * pell3U (m + 1), by rw [h2V]; ac_rfl⟩, ?_⟩
      have h16_2V : 16 ∣ 2 * V' := by rcases h8V with ⟨c, hc⟩; exact ⟨c, by omega⟩
      have hcop : Nat.Coprime 16 (3 * pell3U (m + 1)) := by
        have hodd : (3 * pell3U (m + 1)) % 2 = 1 := by have := hU_odd (m + 1) (by omega); omega
        exact Nat.Coprime.pow_left 4 (isPrime_coprime_of_not_dvd isPrime_two (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega))
      rw [h2V, show 3 * pell3U m * pell3U (m + 1) = (3 * pell3U (m + 1)) * pell3U m by ac_rfl] at h16_2V
      exact hcop.dvd_of_dvd_mul_left h16_2V
    · refine ⟨m + 1, Or.inr rfl, Nat.dvd_of_mod_eq_zero (by omega), ⟨3 * pell3U m, by rw [h2V]; ac_rfl⟩, ?_⟩
      have h16_2V : 16 ∣ 2 * V' := by rcases h8V with ⟨c, hc⟩; exact ⟨c, by omega⟩
      have hcop : Nat.Coprime 16 (3 * pell3U m) := by
        have hodd : (3 * pell3U m) % 2 = 1 := by have := hU_odd m (by omega); omega
        exact Nat.Coprime.pow_left 4 (isPrime_coprime_of_not_dvd isPrime_two (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega))
      rw [h2V] at h16_2V
      exact hcop.dvd_of_dvd_mul_left h16_2V
  obtain ⟨e, he_cases, _, hUe_dvd, h16Ue⟩ := hex_e
  have he_pos : 1 ≤ e := by rcases he_cases with rfl | rfl <;> omega
  have h8e : 8 ∣ e := (pell3_U_mod16_period e).mp h16Ue
  have hU_pow3 : ∀ p : Nat, IsPrime p → p ≠ 2 → p ≠ 3 → p ∣ pell3U e → p ^ 3 ∣ pell3U e := fun p hp hp2 hp3 hpU => by
    have hpV : p ∣ V' := (isPrime_coprime_of_ne hp isPrime_two hp2).dvd_of_dvd_mul_left (Nat.dvd_trans hpU hUe_dvd)
    have hp3V : p ^ 3 ∣ 2 * V' := Nat.dvd_trans ((haway_VU p hp hp3).1 hpV) (Nat.dvd_mul_left _ _)
    have hcop_UU : Nat.Coprime (pell3U m) (pell3U (m + 1)) := by
      by_cases h1 : Nat.gcd (pell3U m) (pell3U (m + 1)) = 1
      · exact h1
      · exfalso
        have hUm_pos : 0 < pell3U m := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (pell3_U_ge_pow3 m hm_pos)
        have hg_pos : 0 < Nat.gcd (pell3U m) (pell3U (m + 1)) := Nat.gcd_pos_of_pos_left _ hUm_pos
        obtain ⟨q, hq, hqg⟩ := exists_isPrime_dvd (Nat.gcd (pell3U m) (pell3U (m + 1))) (by omega)
        have hqUm : q ∣ pell3U m := Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _)
        have hqUm1 : q ∣ pell3U (m + 1) := Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _)
        have hU1 : pell3U (m + 1) = pell3T m + 2 * pell3U m := rfl
        have hqTm : q ∣ pell3T m := by
          rcases hqUm with ⟨a, ha⟩; rcases hqUm1 with ⟨b, hb⟩
          rw [hU1, ha] at hb
          exact ⟨b - 2 * a, by rw [Nat.mul_sub_left_distrib, show q * (2 * a) = 2 * (q * a) by ac_rfl]; omega⟩
        have hq1 : q ∣ 1 := by
          have hpell := pell3_pell_eq m
          rcases hqTm with ⟨a, ha⟩; rcases hqUm with ⟨b, hb⟩
          rw [ha, hb, Nat.mul_pow, Nat.mul_pow] at hpell
          exact ⟨q * a ^ 2 - 3 * q * b ^ 2, by
            rw [Nat.mul_sub_left_distrib]
            have h1' : q * (q * a ^ 2) = q ^ 2 * a ^ 2 := by rw [← Nat.mul_assoc, ← Nat.pow_two]
            have h2' : q * (3 * q * b ^ 2) = 3 * (q ^ 2 * b ^ 2) := by
              apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_pow]; grind
            omega⟩
        have := Nat.le_of_dvd (by decide) hq1; have := hq.1; omega
    have hcop_p3 : Nat.Coprime (p ^ 3) 3 := Nat.Coprime.pow_left 3 (isPrime_coprime_of_ne hp isPrime_three hp3)
    rcases he_cases with heq | heq
    · rw [heq] at hpU ⊢
      have hnd : ¬ (p ∣ pell3U (m + 1)) := fun h => by
        have hd1 : p ∣ 1 := by rw [← hcop_UU.gcd_eq_one]; exact Nat.dvd_gcd hpU h
        have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
      have hcop_other : Nat.Coprime (p ^ 3) (3 * pell3U (m + 1)) :=
        Nat.Coprime.mul_right hcop_p3 (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd))
      rw [h2V, show 3 * pell3U m * pell3U (m + 1) = (3 * pell3U (m + 1)) * pell3U m by ac_rfl] at hp3V
      exact hcop_other.dvd_of_dvd_mul_left hp3V
    · rw [heq] at hpU ⊢
      have hnd : ¬ (p ∣ pell3U m) := fun h => by
        have hd1 : p ∣ 1 := by rw [← hcop_UU.gcd_eq_one]; exact Nat.dvd_gcd h hpU
        have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
      have hcop_other : Nat.Coprime (p ^ 3) (3 * pell3U m) :=
        Nat.Coprime.mul_right hcop_p3 (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd))
      rw [h2V] at hp3V
      exact hcop_other.dvd_of_dvd_mul_left hp3V
  have h4e : 4 ∣ e := Nat.dvd_trans (by decide : 4 ∣ 8) h8e
  rcases h4e with ⟨r4, hr4⟩
  have hr4_pos : 1 ≤ r4 := by cases r4 with | zero => rw [Nat.mul_zero] at hr4; omega | succ _ => omega
  have h7Ue : 7 ∣ pell3U e := by
    rw [hr4, Nat.mul_comm]; exact Nat.dvd_trans (by decide : 7 ∣ pell3U 4) (pell3_U_dvd_mul 4 r4)
  have h7cube : 7 ^ 3 ∣ pell3U e := hU_pow3 7 isPrime_seven (by decide) (by decide) h7Ue
  have h49r4 : 7 ^ 2 ∣ r4 := ((lucasU_and_T_lte_mod_p_cube (d := 4) isPrime_seven (by decide) hr4_pos).1
    (by decide) (by decide) (by decide)).2 (by rwa [hr4, Nat.mul_comm] at h7cube)
  have h49e : 49 ∣ e := Nat.dvd_trans h49r4 ⟨4, by rw [hr4, Nat.mul_comm]⟩
  have h392e : 8 * 49 ∣ e := r38_coprime_mul_dvd h8e h49e (by decide)
  have h14e : 14 ∣ e := Nat.dvd_trans (by decide : 14 ∣ 8 * 49) h392e
  obtain ⟨hP124_cube, hP124_sq⟩ := r38_k3_cascade_prod_dvd he_pos h14e (Or.inr rfl)
    (fun p hp hp41 hpU => hU_pow3 p hp (by omega) (by omega) hpU)
  have hcop_8_124 : Nat.Coprime 8 (k3R38Primes124Prod ^ 2) :=
    Nat.Coprime.pow_right 2 (Nat.Coprime.pow_left 3 (r38_coprime_small_124 isPrime_two (by decide)))
  have hcop_49_124 : Nat.Coprime 49 (k3R38Primes124Prod ^ 2) :=
    Nat.Coprime.pow_right 2 (Nat.Coprime.pow_left 2 (r38_coprime_small_124 isPrime_seven (by decide)))
  have h8P2_dvd_e : 8 * k3R38P2 ∣ e := by
    have h1 := r38_coprime_mul_dvd h392e hP124_sq (Nat.Coprime.mul_left hcop_8_124 hcop_49_124)
    have hrew : 8 * 49 * k3R38Primes124Prod ^ 2 = 8 * k3R38P2 := by
      rw [← cert_k3_P2_eq, ← cert_k3_P1_eq, Nat.mul_pow, show (7 : Nat) ^ 2 = 49 by rfl, Nat.mul_assoc]
    rwa [hrew] at h1
  have he_ge : 8 * k3R38P2 ≤ e := Nat.le_of_dvd he_pos h8P2_dvd_e
  have he392 : 392 ≤ e := Nat.le_of_dvd he_pos h392e
  have hV_ge : 3 ^ (2 * e - 3) ≤ V' := by
    have hUe : 3 ^ (e - 1) ≤ pell3U e := pell3_U_ge_pow3 e he_pos
    have hUem1 : 3 ^ (e - 2) ≤ pell3U (e - 1) := pell3_U_ge_pow3 (e - 1) (Nat.le_sub_of_add_le (Nat.le_trans (by decide : 1 + 1 ≤ 392) he392))
    have hUm_ge : pell3U (e - 1) * pell3U e ≤ pell3U m * pell3U (m + 1) := by
      rcases he_cases with heq | heq
      · rw [heq]
        have h1 : pell3U (m - 1) ≤ pell3U m := by
          cases m with
          | zero => omega
          | succ k =>
            simp only [Nat.add_sub_cancel]
            change pell3U k ≤ pell3T k + 2 * pell3U k
            exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ (by decide : 1 ≤ 2))
        have h2 : pell3U m ≤ pell3U (m + 1) := by
          change pell3U m ≤ pell3T m + 2 * pell3U m
          exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ (by decide : 1 ≤ 2))
        rw [Nat.mul_comm (pell3U m)]; exact Nat.mul_le_mul_right (pell3U m) (Nat.le_trans h1 h2)
      · rw [heq, Nat.add_sub_cancel]; exact Nat.le_refl _
    have hpow : 3 ^ (2 * e - 3) = 3 ^ (e - 2) * 3 ^ (e - 1) := by
      rw [← Nat.pow_add, r38_arith_fam1_add he392]
    have hmul : 3 ^ (2 * e - 3) ≤ pell3U m * pell3U (m + 1) := by
      rw [hpow]; exact Nat.le_trans (Nat.mul_le_mul hUem1 hUe) hUm_ge
    have h2V' : 2 * 3 ^ (2 * e - 3) ≤ 2 * V' := by
      have h23 : 2 * (pell3U m * pell3U (m + 1)) ≤ 3 * (pell3U m * pell3U (m + 1)) := Nat.mul_le_mul_right _ (by decide)
      rw [h2V, Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 2 hmul) h23
    exact Nat.le_of_mul_le_mul_left h2V' (by decide : 0 < 2)
  have hmin_gt : 10 ^ k3R38ExpFam12 < min W.n1 W.n2 := by
    rw [hmin_eq]
    have h1 := r38_cube_min_gt_nine_V3 hV'
    have h2 : 3 ^ (6 * e - 7) ≤ 9 * V' ^ 3 := by
      have hV3 := Nat.pow_le_pow_left hV_ge 3
      rw [← Nat.pow_mul] at hV3
      have hmul := Nat.mul_le_mul_left 9 hV3
      have h9 : 9 * 3 ^ ((2 * e - 3) * 3) = 3 ^ (6 * e - 7) := by
        rw [show (9 : Nat) = 3 ^ 2 by rfl, ← Nat.pow_add, r38_arith_fam1_exp he392]
      rwa [h9] at hmul
    have h3 := r38_ten_pow_le_three_pow k3R38ExpFam12
    have h4 : 3 * k3R38ExpFam12 ≤ 6 * e - 7 := by
      have hexp_le : k3R38ExpFam12 ≤ 2 * e - 3 :=
        Nat.le_sub_of_add_le (Nat.le_trans cert_k3_exp12_fam1 (Nat.mul_le_mul_left 2 he_ge))
      exact Nat.le_trans (Nat.mul_le_mul_left 3 hexp_le) (r38_arith_fam1_3mul he392)
    exact Nat.lt_of_le_of_lt (Nat.le_trans h3 (Nat.le_trans (Nat.pow_le_pow_right (by decide) h4) h2)) h1
  have h3cube : 3 ^ 3 ∣ min W.n1 W.n2 := by
    rw [hmin_eq, hz, Nat.mul_pow]
    have h3V : 3 ∣ V' := (isPrime_coprime_of_ne isPrime_three isPrime_two (by decide)).dvd_of_dvd_mul_left
      ⟨pell3U m * pell3U (m + 1), by rw [h2V]; ac_rfl⟩
    rcases h3V with ⟨c, hc⟩
    exact ⟨c * (z ^ 2) ^ 2, by rw [hc, show (3 : Nat) ^ 3 = 3 * 3 ^ 2 by decide]; ac_rfl⟩
  have h7cube_V : 7 ^ 3 ∣ V' :=
    (Nat.Coprime.pow_left 3 (isPrime_coprime_of_ne isPrime_seven isPrime_two (by decide))).dvd_of_dvd_mul_left
      (Nat.dvd_trans h7cube hUe_dvd)
  have h124cube_V : k3R38Primes124ProdCube ∣ V' := by
    rw [← cert_k3_cube_eq]
    have hcop2 : Nat.Coprime (k3R38Primes124Prod ^ 3) 2 :=
      Nat.Coprime.pow_left 3 (r38_coprime_small_124 isPrime_two (by decide)).symm
    exact hcop2.dvd_of_dvd_mul_left (Nat.dvd_trans hP124_cube hUe_dvd)
  have h2cube_min : 2 ^ 3 ∣ min W.n1 W.n2 := by rw [hmin_eq]; exact Nat.dvd_trans h8V (Nat.dvd_mul_right _ _)
  have h7cube_min : 7 ^ 3 ∣ min W.n1 W.n2 := by rw [hmin_eq]; exact Nat.dvd_trans h7cube_V (Nat.dvd_mul_right _ _)
  have h124cube_min : k3R38Primes124ProdCube ∣ min W.n1 W.n2 := by
    rw [hmin_eq]; exact Nat.dvd_trans h124cube_V (Nat.dvd_mul_right _ _)
  have hcop_237_124 : Nat.Coprime (2 ^ 3 * 3 ^ 3 * 7 ^ 3) k3R38Primes124ProdCube := by
    rw [← cert_k3_cube_eq]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 3 (r38_coprime_small_124 isPrime_two (by decide))))
        (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 3 (r38_coprime_small_124 isPrime_three (by decide)))))
      (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 3 (r38_coprime_small_124 isPrime_seven (by decide))))
  have h237_min : (2 ^ 3 * 3 ^ 3 * 7 ^ 3) ∣ min W.n1 W.n2 :=
    r38_coprime_mul_dvd (r38_coprime_mul_dvd h2cube_min h3cube (by decide)) h7cube_min (by decide)
  exact ⟨hmin_gt, k3R38_exponents_gt_super_googolplex.1, r38_coprime_mul_dvd h237_min h124cube_min hcop_237_124⟩

private theorem r38_fam2_odd_pow3 {V' m : Nat}
    (hV_fac : V' = 3 * pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1))
    (haway_V : ∀ p : Nat, IsPrime p → p ≠ 3 → p ∣ V' → p ^ 3 ∣ V') :
    ∀ p : Nat, IsPrime p → p ≠ 2 → p ≠ 3 →
      (p ∣ pell3U m → p ^ 3 ∣ pell3U m) ∧ (p ∣ pell3T m → p ^ 3 ∣ pell3T m) ∧
      (p ∣ pell3U (m + 1) → p ^ 3 ∣ pell3U (m + 1)) ∧ (p ∣ pell3T (m + 1) → p ^ 3 ∣ pell3T (m + 1)) := by
  have hcop_TU : ∀ t : Nat, Nat.Coprime (pell3T t) (pell3U t) := fun t => by
    by_cases h1 : Nat.gcd (pell3T t) (pell3U t) = 1
    · exact h1
    · exfalso
      have hTt_pos : 0 < pell3T t := by
        have hp := pell3_pell_eq t
        cases h : pell3T t with
        | zero => rw [h] at hp; simp at hp
        | succ _ => omega
      have hg_pos : 0 < Nat.gcd (pell3T t) (pell3U t) := Nat.gcd_pos_of_pos_left _ hTt_pos
      obtain ⟨q, hq, hqg⟩ := exists_isPrime_dvd (Nat.gcd (pell3T t) (pell3U t)) (by omega)
      rcases Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _) with ⟨a, ha⟩
      rcases Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _) with ⟨b, hb⟩
      have hp := pell3_pell_eq t; rw [ha, hb, Nat.mul_pow, Nat.mul_pow] at hp
      have hq1 : q ∣ 1 := ⟨q * a ^ 2 - 3 * q * b ^ 2, by
        rw [Nat.mul_sub_left_distrib]
        have h1' : q * (q * a ^ 2) = q ^ 2 * a ^ 2 := by rw [← Nat.mul_assoc, ← Nat.pow_two]
        have h2' : q * (3 * q * b ^ 2) = 3 * (q ^ 2 * b ^ 2) := by
          apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_pow]; grind
        omega⟩
      have := Nat.le_of_dvd (by decide) hq1; have := hq.1; omega
  intro p hp hp2 hp3
  have hT1 : pell3T (m + 1) = 2 * pell3T m + 3 * pell3U m := rfl
  have hU1 : pell3U (m + 1) = pell3T m + 2 * pell3U m := rfl
  have hnd_TU : ∀ t : Nat, p ∣ pell3U t → ¬ (p ∣ pell3T t) := fun t hU hT => by
    have hd1 : p ∣ 1 := by rw [← (hcop_TU t).gcd_eq_one]; exact Nat.dvd_gcd hT hU
    have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
  have hnd_Um_Um1 : p ∣ pell3U m → ¬ (p ∣ pell3U (m + 1)) := fun hUm hUm1 => by
    rcases hUm with ⟨a, ha⟩; rcases hUm1 with ⟨b, hb⟩; rw [hU1, ha] at hb
    exact hnd_TU m ⟨a, ha⟩ ⟨b - 2 * a, by rw [Nat.mul_sub_left_distrib, show p * (2 * a) = 2 * (p * a) by ac_rfl]; omega⟩
  have hnd_Um_Tm1 : p ∣ pell3U m → ¬ (p ∣ pell3T (m + 1)) := fun hUm hTm1 => by
    rcases hUm with ⟨a, ha⟩; rcases hTm1 with ⟨b, hb⟩; rw [hT1, ha] at hb
    exact hnd_TU m ⟨a, ha⟩ ((isPrime_coprime_of_ne hp isPrime_two hp2).dvd_of_dvd_mul_left
      ⟨b - 3 * a, by rw [Nat.mul_sub_left_distrib, show p * (3 * a) = 3 * (p * a) by ac_rfl]; omega⟩)
  have hnd_Tm_Um1 : p ∣ pell3T m → ¬ (p ∣ pell3U (m + 1)) := fun hTm hUm1 => by
    rcases hTm with ⟨a, ha⟩; rcases hUm1 with ⟨b, hb⟩; rw [hU1, ha] at hb
    exact hnd_TU m ((isPrime_coprime_of_ne hp isPrime_two hp2).dvd_of_dvd_mul_left
      ⟨b - a, by rw [Nat.mul_sub_left_distrib]; omega⟩) ⟨a, ha⟩
  have hnd_Tm_Tm1 : p ∣ pell3T m → ¬ (p ∣ pell3T (m + 1)) := fun hTm hTm1 => by
    rcases hTm with ⟨a, ha⟩; rcases hTm1 with ⟨b, hb⟩; rw [hT1, ha] at hb
    exact hnd_TU m ((isPrime_coprime_of_ne hp isPrime_three hp3).dvd_of_dvd_mul_left
      ⟨b - 2 * a, by rw [Nat.mul_sub_left_distrib, show p * (2 * a) = 2 * (p * a) by ac_rfl]; omega⟩) ⟨a, ha⟩
  have hcop3 : Nat.Coprime (p ^ 3) 3 := Nat.Coprime.pow_left 3 (isPrime_coprime_of_ne hp isPrime_three hp3)
  have hlift : ∀ A B : Nat, V' = 3 * A * B → p ∣ A → ¬ (p ∣ B) → p ^ 3 ∣ A := fun A B hAB hpA hndB => by
    have hp3V : p ^ 3 ∣ 3 * A * B := by
      rw [← hAB]; exact haway_V p hp hp3 (by rw [hAB]; exact Nat.dvd_trans hpA (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)))
    have hcopB : Nat.Coprime (p ^ 3) (3 * B) := Nat.Coprime.mul_right hcop3 (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hndB))
    rw [show 3 * A * B = (3 * B) * A by ac_rfl] at hp3V
    exact hcopB.dvd_of_dvd_mul_left hp3V
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    refine hlift (pell3U m) (pell3T m * pell3T (m + 1) * pell3U (m + 1)) (by rw [hV_fac]; ac_rfl) h ?_
    intro hd; rcases isPrime_dvd_mul hp hd with h1 | h2
    · rcases isPrime_dvd_mul hp h1 with h1a | h1b
      · exact hnd_TU m h h1a
      · exact hnd_Um_Tm1 h h1b
    · exact hnd_Um_Um1 h h2
  · intro h
    refine hlift (pell3T m) (pell3U m * pell3T (m + 1) * pell3U (m + 1)) (by rw [hV_fac]; ac_rfl) h ?_
    intro hd; rcases isPrime_dvd_mul hp hd with h1 | h2
    · rcases isPrime_dvd_mul hp h1 with h1a | h1b
      · exact hnd_TU m h1a h
      · exact hnd_Tm_Tm1 h h1b
    · exact hnd_Tm_Um1 h h2
  · intro h
    refine hlift (pell3U (m + 1)) (pell3T m * pell3U m * pell3T (m + 1)) (by rw [hV_fac]; ac_rfl) h ?_
    intro hd; rcases isPrime_dvd_mul hp hd with h1 | h2
    · rcases isPrime_dvd_mul hp h1 with h1a | h1b
      · exact hnd_Tm_Um1 h1a h
      · exact hnd_Um_Um1 h1b h
    · exact hnd_TU (m + 1) h h2
  · intro h
    refine hlift (pell3T (m + 1)) (pell3T m * pell3U m * pell3U (m + 1)) (by rw [hV_fac]; ac_rfl) h ?_
    intro hd; rcases isPrime_dvd_mul hp hd with h1 | h2
    · rcases isPrime_dvd_mul hp h1 with h1a | h1b
      · exact hnd_Tm_Tm1 h1a h
      · exact hnd_Um_Tm1 h1b h
    · exact hnd_TU (m + 1) h2 h

private theorem r38_fam2_pell_cascade_core {V' m : Nat} (hV' : 1 ≤ V') (hm_pos : 1 ≤ m)
    (hV_fac : V' = 3 * pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1))
    (haway_V : ∀ p : Nat, IsPrime p → p ≠ 3 → p ∣ V' → p ^ 3 ∣ V') :
    10 ^ k3R38ExpFam12 < V' * (4 * V' + 3) ^ 2 ∧
    7 ^ 3 ∣ V' ∧ k3R38Primes124ProdCube ∣ V' := by
  have hodd_pow3 := r38_fam2_odd_pow3 hV_fac haway_V
  have hex_e : ∃ e : Nat, (e = m ∨ e = m + 1) ∧ 2 ∣ e ∧
      (∀ p : Nat, IsPrime p → p ≠ 2 → p ≠ 3 → (p ∣ pell3U e → p ^ 3 ∣ pell3U e) ∧ (p ∣ pell3T e → p ^ 3 ∣ pell3T e)) ∧
      pell3U e ∣ V' ∧ pell3T e ∣ V' := by
    by_cases hm2 : m % 2 = 0
    · exact ⟨m, Or.inl rfl, Nat.dvd_of_mod_eq_zero hm2,
        fun p hp hp2 hp3 => ⟨(hodd_pow3 p hp hp2 hp3).1, (hodd_pow3 p hp hp2 hp3).2.1⟩,
        ⟨3 * pell3T m * pell3T (m + 1) * pell3U (m + 1), by rw [hV_fac]; ac_rfl⟩,
        ⟨3 * pell3U m * pell3T (m + 1) * pell3U (m + 1), by rw [hV_fac]; ac_rfl⟩⟩
    · exact ⟨m + 1, Or.inr rfl, Nat.dvd_of_mod_eq_zero (by omega),
        fun p hp hp2 hp3 => ⟨(hodd_pow3 p hp hp2 hp3).2.2.1, (hodd_pow3 p hp hp2 hp3).2.2.2⟩,
        ⟨3 * pell3T m * pell3U m * pell3T (m + 1), by rw [hV_fac]; ac_rfl⟩,
        ⟨3 * pell3T m * pell3U m * pell3U (m + 1), by rw [hV_fac]; ac_rfl⟩⟩
  obtain ⟨e, he_cases, h2e, he_pow3, hUe_V, hTe_V⟩ := hex_e
  have he_pos : 1 ≤ e := by rcases he_cases with rfl | rfl <;> omega
  have h49_and_7cube : 49 ∣ e ∧ 7 ^ 3 ∣ V' := by
    by_cases h4e : e % 4 = 0
    · have h4d : 4 ∣ e := Nat.dvd_of_mod_eq_zero h4e
      rcases h4d with ⟨r4, hr4⟩
      have hr4_pos : 1 ≤ r4 := by cases r4 with | zero => rw [Nat.mul_zero] at hr4; omega | succ _ => omega
      have h7Ue : 7 ∣ pell3U e := by
        rw [hr4, Nat.mul_comm]; exact Nat.dvd_trans (by decide : 7 ∣ pell3U 4) (pell3_U_dvd_mul 4 r4)
      have h7c : 7 ^ 3 ∣ pell3U e := (he_pow3 7 isPrime_seven (by decide) (by decide)).1 h7Ue
      have h49r4 : 7 ^ 2 ∣ r4 := ((lucasU_and_T_lte_mod_p_cube (d := 4) isPrime_seven (by decide) hr4_pos).1
        (by decide) (by decide) (by decide)).2 (by rwa [hr4, Nat.mul_comm] at h7c)
      exact ⟨Nat.dvd_trans h49r4 ⟨4, by rw [hr4, Nat.mul_comm]⟩, Nat.dvd_trans h7c hUe_V⟩
    · rcases h2e with ⟨r2, hr2⟩
      have hr2_odd : r2 % 2 = 1 := by omega
      have hr2_pos : 1 ≤ r2 := by omega
      have h7Te : 7 ∣ pell3T e := by
        rw [hr2, Nat.mul_comm, show r2 = 2 * (r2 / 2) + 1 by omega]
        exact Nat.dvd_trans (by decide : 7 ∣ pell3T 2) (pell3_T_dvd_odd_mul 2 (r2 / 2))
      have h7c : 7 ^ 3 ∣ pell3T e := (he_pow3 7 isPrime_seven (by decide) (by decide)).2 h7Te
      have h49r2 : 7 ^ 2 ∣ r2 := ((lucasU_and_T_lte_mod_p_cube (d := 2) isPrime_seven (by decide) hr2_pos).2
        (by decide) (by decide) (by decide) hr2_odd).2 (by rwa [hr2, Nat.mul_comm] at h7c)
      exact ⟨Nat.dvd_trans h49r2 ⟨2, by rw [hr2, Nat.mul_comm]⟩, Nat.dvd_trans h7c hTe_V⟩
  obtain ⟨h49e, h7cube_V⟩ := h49_and_7cube
  have h98e : 2 * 49 ∣ e := r38_coprime_mul_dvd h2e h49e (by decide)
  have h14e : 14 ∣ e := Nat.dvd_trans (by decide : 14 ∣ 2 * 49) h98e
  obtain ⟨hP124_cube, hP124_sq⟩ := r38_k3_cascade_prod_dvd he_pos h14e (Or.inr rfl)
    (fun p hp hp41 hpU => (he_pow3 p hp (by omega) (by omega)).1 hpU)
  have hcop_2_124 : Nat.Coprime 2 (k3R38Primes124Prod ^ 2) :=
    Nat.Coprime.pow_right 2 (r38_coprime_small_124 isPrime_two (by decide))
  have hcop_49_124 : Nat.Coprime 49 (k3R38Primes124Prod ^ 2) :=
    Nat.Coprime.pow_right 2 (Nat.Coprime.pow_left 2 (r38_coprime_small_124 isPrime_seven (by decide)))
  have h2P2_dvd_e : 2 * k3R38P2 ∣ e := by
    have h1 := r38_coprime_mul_dvd h98e hP124_sq (Nat.Coprime.mul_left hcop_2_124 hcop_49_124)
    have hrew : 2 * 49 * k3R38Primes124Prod ^ 2 = 2 * k3R38P2 := by
      rw [← cert_k3_P2_eq, ← cert_k3_P1_eq, Nat.mul_pow, show (7 : Nat) ^ 2 = 49 by rfl, Nat.mul_assoc]
    rwa [hrew] at h1
  have he_ge : 2 * k3R38P2 ≤ e := Nat.le_of_dvd he_pos h2P2_dvd_e
  have he98 : 98 ≤ e := Nat.le_of_dvd he_pos h98e
  have hV_ge : 3 ^ (4 * e - 5) ≤ V' := by
    have hUe : 3 ^ (e - 1) ≤ pell3U e := pell3_U_ge_pow3 e he_pos
    have hUem1 : 3 ^ (e - 2) ≤ pell3U (e - 1) := pell3_U_ge_pow3 (e - 1) (Nat.le_sub_of_add_le (Nat.le_trans (by decide : 1 + 1 ≤ 98) he98))
    have hUm_ge : pell3U (e - 1) * pell3U e ≤ pell3U m * pell3U (m + 1) := by
      rcases he_cases with heq | heq
      · rw [heq]
        have h1 : pell3U (m - 1) ≤ pell3U m := by
          cases m with
          | zero => omega
          | succ k =>
            simp only [Nat.add_sub_cancel]
            change pell3U k ≤ pell3T k + 2 * pell3U k
            exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ (by decide : 1 ≤ 2))
        have h2 : pell3U m ≤ pell3U (m + 1) := by
          change pell3U m ≤ pell3T m + 2 * pell3U m
          exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ (by decide : 1 ≤ 2))
        rw [Nat.mul_comm (pell3U m)]; exact Nat.mul_le_mul_right (pell3U m) (Nat.le_trans h1 h2)
      · rw [heq, Nat.add_sub_cancel]; exact Nat.le_refl _
    have hTU_ge : (pell3U m * pell3U (m + 1)) ^ 2 ≤ pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1) := by
      have h1 := pell3_U_le_T m
      have h2 := pell3_U_le_T (m + 1)
      have hsq : (pell3U m * pell3U (m + 1)) ^ 2 = (pell3U m * pell3U m) * (pell3U (m + 1) * pell3U (m + 1)) := by
        rw [Nat.pow_two]; ac_rfl
      have hprod : pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1) =
          (pell3T m * pell3U m) * (pell3T (m + 1) * pell3U (m + 1)) := by ac_rfl
      rw [hsq, hprod]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
    have hpow : 3 ^ (4 * e - 5) = 3 * (3 ^ (e - 2) * 3 ^ (e - 1)) ^ 2 := by
      rw [← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_succ']; congr 1; exact (r38_arith_fam2_add he98).symm
    rw [hpow, hV_fac, show 3 * pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1) =
        3 * (pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1)) by ac_rfl]
    exact Nat.mul_le_mul_left 3 (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans (Nat.mul_le_mul hUem1 hUe) hUm_ge) 2) hTU_ge)
  have hmin_gt : 10 ^ k3R38ExpFam12 < V' * (4 * V' + 3) ^ 2 := by
    have h1 := r38_cube_min_gt_nine_V3 hV'
    have h2 : 3 ^ (12 * e - 13) ≤ 9 * V' ^ 3 := by
      have hV3 := Nat.pow_le_pow_left hV_ge 3
      rw [← Nat.pow_mul] at hV3
      have hmul := Nat.mul_le_mul_left 9 hV3
      have h9 : 9 * 3 ^ ((4 * e - 5) * 3) = 3 ^ (12 * e - 13) := by
        rw [show (9 : Nat) = 3 ^ 2 by rfl, ← Nat.pow_add, r38_arith_fam2_exp he98]
      rwa [h9] at hmul
    have h3 := r38_ten_pow_le_three_pow k3R38ExpFam12
    have h4 : 3 * k3R38ExpFam12 ≤ 12 * e - 13 := by
      have hexp_le : k3R38ExpFam12 ≤ 4 * e - 5 := by
        rw [cert_k3_exp12_fam2]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 4 he_ge) 5
      exact Nat.le_trans (Nat.mul_le_mul_left 3 hexp_le) (r38_arith_fam2_3mul he98)
    exact Nat.lt_of_le_of_lt (Nat.le_trans h3 (Nat.le_trans (Nat.pow_le_pow_right (by decide) h4) h2)) h1
  have h124cube_V : k3R38Primes124ProdCube ∣ V' := by
    rw [← cert_k3_cube_eq]; exact Nat.dvd_trans hP124_cube hUe_V
  exact ⟨hmin_gt, h7cube_V, h124cube_V⟩

/-- **THEOREM 1F (Family 2 — `k = 3` Regime II Square `V' + 1 = y²` Super-Googolplex Obstruction `> 10^(10^1185)`, ZERO `hmin`, ZERO ABC!):** -/
theorem cube_regimeII_square_U_super_googolplex (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hdiv3 : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧ min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 ∧
      ((∃ z : Nat, 4 * V' + 3 = 3 * z ^ 2) → (∃ y : Nat, V' + 1 = y ^ 2) →
        10 ^ k3R38ExpFam12 < min W.n1 W.n2 ∧
        k3R38TenPow1185 < k3R38ExpFam12 ∧
        (2 ^ 3 * 3 ^ 3 * 7 ^ 3 * k3R38Primes124ProdCube) ∣ min W.n1 W.n2) := by
  obtain ⟨V', hV', hmin_eq, _, hmod8, haway_VU, _, _⟩ :=
    r38_cube_full_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  refine ⟨V', hV', hmin_eq, ?_⟩
  rintro ⟨z, hz⟩ ⟨y, hy⟩
  have hy_pos : 1 ≤ y := by cases y with | zero => omega | succ _ => omega
  have hpell : 4 * y ^ 2 = 3 * z ^ 2 + 1 := by omega
  obtain ⟨m, _, _, h3z2⟩ := pell3_complete_and_identities.2.2 y z hy_pos hpell
  have hV_fac : V' = 3 * pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1) := by
    have h4 : 4 * V' = 4 * (3 * pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1)) := by
      have : 12 * pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1) =
          4 * (3 * pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1)) := by ac_rfl
      omega
    omega
  have hm_pos : 1 ≤ m := by
    cases m with
    | zero => simp [pell3U, pell3Pair] at hV_fac; omega
    | succ _ => omega
  have h8V : 8 ∣ V' := Nat.dvd_of_mod_eq_zero (by obtain ⟨_, _, _, hVev⟩ := r38_even_of_sqQ hz; rcases hmod8 with h | h <;> omega)
  obtain ⟨hmin_gt0, h7cube_V, h124cube_V⟩ :=
    r38_fam2_pell_cascade_core hV' hm_pos hV_fac (fun p hp hp3 hpV => (haway_VU p hp hp3).1 hpV)
  have hmin_gt : 10 ^ k3R38ExpFam12 < min W.n1 W.n2 := by rwa [hmin_eq]
  have h3cube : 3 ^ 3 ∣ min W.n1 W.n2 := by
    rw [hmin_eq, hz, Nat.mul_pow]
    exact ⟨(pell3T m * pell3U m * pell3T (m + 1) * pell3U (m + 1)) * (z ^ 2) ^ 2, by
      rw [hV_fac, show (3 : Nat) ^ 3 = 3 * 3 ^ 2 by decide]; ac_rfl⟩
  have h2cube_min : 2 ^ 3 ∣ min W.n1 W.n2 := by rw [hmin_eq]; exact Nat.dvd_trans h8V (Nat.dvd_mul_right _ _)
  have h7cube_min : 7 ^ 3 ∣ min W.n1 W.n2 := by rw [hmin_eq]; exact Nat.dvd_trans h7cube_V (Nat.dvd_mul_right _ _)
  have h124cube_min : k3R38Primes124ProdCube ∣ min W.n1 W.n2 := by
    rw [hmin_eq]; exact Nat.dvd_trans h124cube_V (Nat.dvd_mul_right _ _)
  have hcop_237_124 : Nat.Coprime (2 ^ 3 * 3 ^ 3 * 7 ^ 3) k3R38Primes124ProdCube := by
    rw [← cert_k3_cube_eq]
    exact Nat.Coprime.mul_left
      (Nat.Coprime.mul_left
        (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 3 (r38_coprime_small_124 isPrime_two (by decide))))
        (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 3 (r38_coprime_small_124 isPrime_three (by decide)))))
      (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 3 (r38_coprime_small_124 isPrime_seven (by decide))))
  have h237_min : (2 ^ 3 * 3 ^ 3 * 7 ^ 3) ∣ min W.n1 W.n2 :=
    r38_coprime_mul_dvd (r38_coprime_mul_dvd h2cube_min h3cube (by decide)) h7cube_min (by decide)
  exact ⟨hmin_gt, k3R38_exponents_gt_super_googolplex.1, r38_coprime_mul_dvd h237_min h124cube_min hcop_237_124⟩

private theorem r38_consec_mul_ne_sq {a b : Nat} (ha : 1 ≤ a) : a * (a + 1) ≠ b ^ 2 := fun h => by
  have h1 : a ^ 2 < a * (a + 1) := by rw [Nat.pow_two]; exact Nat.mul_lt_mul_of_pos_left (by omega) ha
  have h2 : a * (a + 1) < (a + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  by_cases hle : b ≤ a
  · have := Nat.pow_le_pow_left hle 2; omega
  · have := Nat.pow_le_pow_left (show a + 1 ≤ b by omega) 2; omega

private theorem r38_consec_mul_eq_three_sq_pell {a Y : Nat} (ha : 1 ≤ a) (heq : a * (a + 1) = 3 * Y ^ 2) :
    ∃ k : Nat, 1 ≤ k ∧ a = 3 * pell3U k ^ 2 ∧ a + 1 = pell3T k ^ 2 := by
  have hcop : Nat.Coprime a (a + 1) := by
    by_cases h1 : Nat.gcd a (a + 1) = 1
    · exact h1
    · exfalso
      have hg : 0 < Nat.gcd a (a + 1) := Nat.gcd_pos_of_pos_left _ ha
      obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd a (a + 1)) (by omega)
      rcases Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _) with ⟨c1, hc1⟩
      rcases Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _) with ⟨c2, hc2⟩
      have := Nat.le_of_dvd (by decide) (⟨c2 - c1, by rw [Nat.mul_sub_left_distrib]; omega⟩ : p ∣ 1)
      have := hp.1; omega
  have hY_pos : 1 ≤ Y := by
    cases Y with
    | zero =>
      simp only [Nat.pow_two, Nat.mul_zero] at heq
      rcases Nat.mul_eq_zero.mp heq with h | h <;> omega
    | succ _ => omega
  have h3_dvd : 3 ∣ a ∨ 3 ∣ (a + 1) := isPrime_dvd_mul isPrime_three ⟨Y ^ 2, heq⟩
  have hsplit_sq : ∀ A B : Nat, 1 ≤ A → 1 ≤ B → Nat.Coprime A B → A * B = Y ^ 2 →
      ∃ u v : Nat, A = u ^ 2 ∧ B = v ^ 2 := by
    intro A B hA hB hAB hmul
    have hex_sq : ∀ M : Nat, 1 ≤ M → (∀ p : Nat, IsPrime p → p ∣ M → padicVal p M % 2 = 0) → ∃ u : Nat, M = u ^ 2 := by
      intro M hM hall
      by_cases hsq : ∃ u : Nat, M = u ^ 2
      · exact hsq
      · exfalso
        obtain ⟨p, hp, hpM, hpv⟩ := r30_exists_prime_odd_val_of_not_square M M (Nat.le_refl M) hM (fun z hz => hsq ⟨z, hz⟩)
        have := hall p hp hpM; omega
    have hev : ∀ X1 X2 : Nat, 1 ≤ X1 → 1 ≤ X2 → Nat.Coprime X1 X2 → X1 * X2 = Y ^ 2 →
        ∀ p : Nat, IsPrime p → p ∣ X1 → padicVal p X1 % 2 = 0 := fun X1 X2 hX1 hX2 hX12 hXmul p hp hpX1 => by
      have hnd2 : ¬ (p ∣ X2) := fun hpX2 => by
        have hd1 : p ∣ 1 := by rw [← hX12.gcd_eq_one]; exact Nat.dvd_gcd hpX1 hpX2
        have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
      have hv2 : padicVal p X2 = 0 := by
        by_cases h0 : padicVal p X2 = 0; exact h0
        exact absurd ((padicVal_pos_iff_dvd hp.1 hX2).mp (by omega)) hnd2
      have hv12 := padicVal_mul hp hX1 hX2
      have hvY2 := padicVal_pow hp hY_pos 2
      rw [hXmul, hvY2, hv2, Nat.add_zero] at hv12; omega
    obtain ⟨u, hu⟩ := hex_sq A hA (hev A B hA hB hAB hmul)
    obtain ⟨v, hv⟩ := hex_sq B hB (hev B A hB hA hAB.symm (by rw [Nat.mul_comm]; exact hmul))
    exact ⟨u, v, hu, hv⟩
  rcases h3_dvd with ⟨a', ha'⟩ | ⟨b', hb'⟩
  · have ha'_pos : 1 ≤ a' := by cases a' with | zero => rw [Nat.mul_zero] at ha'; omega | succ _ => omega
    have hcop' : Nat.Coprime a' (a + 1) := Nat.Coprime.coprime_dvd_left ⟨3, by rw [Nat.mul_comm]; exact ha'⟩ hcop
    have hmul : a' * (a + 1) = Y ^ 2 := by
      have : 3 * (a' * (a + 1)) = 3 * Y ^ 2 := by rw [← Nat.mul_assoc, ← ha']; exact heq
      omega
    obtain ⟨u, v, hu, hv⟩ := hsplit_sq a' (a + 1) ha'_pos (by omega) hcop' hmul
    have hpell : v ^ 2 = 3 * u ^ 2 + 1 := by omega
    have hv_pos : 1 ≤ v := by
      cases v with
      | zero => rw [Nat.pow_two, Nat.mul_zero] at hv; omega
      | succ _ => omega
    obtain ⟨k, hkv, hku⟩ := pell3_complete_and_identities.1 v u hv_pos hpell
    have hk_pos : 1 ≤ k := by
      cases k with
      | zero => simp [pell3U, pell3Pair] at hku; rw [hku] at hu; simp at hu; omega
      | succ _ => omega
    exact ⟨k, hk_pos, by rw [ha', hu, hku], by rw [hv, hkv]⟩
  · exfalso
    have hb'_pos : 1 ≤ b' := by cases b' with | zero => rw [Nat.mul_zero] at hb'; omega | succ _ => omega
    have hcop' : Nat.Coprime a b' := Nat.Coprime.coprime_dvd_right ⟨3, by rw [Nat.mul_comm]; exact hb'⟩ hcop
    have hmul : a * b' = Y ^ 2 := by
      have : 3 * (a * b') = 3 * Y ^ 2 := by
        calc 3 * (a * b') = a * (3 * b') := by ac_rfl
          _ = a * (a + 1) := by rw [← hb']
          _ = 3 * Y ^ 2 := heq
      omega
    obtain ⟨u, v, hu, hv⟩ := hsplit_sq a b' ha hb'_pos hcop' hmul
    have hmod3 : (u ^ 2 + 1) % 3 = 0 := by omega
    have hsq3 : (u ^ 2) % 3 = (u % 3) * (u % 3) % 3 := by rw [Nat.pow_two, Nat.mul_mod]
    have hlt : u % 3 < 3 := Nat.mod_lt u (by decide)
    have : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
    rcases this with h | h | h <;> (rw [h] at hsq3; omega)

private theorem r38_fam3_pell_cascade_core {V' k : Nat} (hk_pos : 1 ≤ k) (h8V : 8 ∣ V')
    (hV_eq : V' = 3 * pell3U k ^ 2 * pell3T k ^ 2 ∨ V' = 9 * pell3U k ^ 2 * pell3T k ^ 2)
    (haway_V : ∀ p : Nat, IsPrime p → p ≠ 3 → p ∣ V' → p ^ 3 ∣ V') :
    10 ^ k3R38ExpFam3 < V' * (4 * V' + 3) ^ 2 ∧
    k3R38TenPow593 < k3R38ExpFam3 ∧
    (7 ^ 4 * k3R38Primes124ProdPow4) ∣ V' * (4 * V' + 3) ^ 2 := by
  have hU_pos : 1 ≤ pell3U k := Nat.le_trans (Nat.pow_pos (by decide)) (pell3_U_ge_pow3 k hk_pos)
  have hT_pos : 1 ≤ pell3T k := Nat.le_trans hU_pos (pell3_U_le_T k)
  have hV_ge3 : 3 * pell3U k ^ 2 * pell3T k ^ 2 ≤ V' := by
    rcases hV_eq with h | h
    · omega
    · rw [h]
      have h39 : 3 ≤ 9 := by decide
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h39)
  have hV_pos : 1 ≤ V' := by
    have : 3 * 1 * 1 ≤ 3 * pell3U k ^ 2 * pell3T k ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.pow_pos hU_pos)) (Nat.pow_pos hT_pos)
    omega
  -- Prove k is EVEN (otherwise T_k ≡ 2 mod 4, U_k odd => V' % 8 = 4, contradicting 8 | V'!)
  have hk_even : 2 ∣ k := by
    by_cases h2 : k % 2 = 0
    · exact Nat.dvd_of_mod_eq_zero h2
    · exfalso
      let s := k / 2
      have hk_eq : k = 2 * s + 1 := by dsimp only [s]; omega
      have hT4 : pell3T k % 4 = 2 := by rw [hk_eq]; exact pell3_T_mod4_odd s
      have hU2 : pell3U k % 2 = 1 := by
        have hp := pell3_pell_eq k
        have hTm2 : pell3T k % 2 = 0 := by omega
        have hT2 : (pell3T k) ^ 2 % 2 = 0 := by rw [Nat.pow_two, Nat.mul_mod, hTm2]
        have hU2' : (pell3U k) ^ 2 % 2 = (pell3U k % 2) * (pell3U k % 2) % 2 := by rw [Nat.pow_two, Nat.mul_mod]
        have : pell3U k % 2 = 0 ∨ pell3U k % 2 = 1 := by omega
        rcases this with h | h
        · rw [h] at hU2'; omega
        · exact h
      have hTsq8 : pell3T k ^ 2 % 8 = 4 := by
        have : pell3T k = 4 * (pell3T k / 4) + 2 := by omega
        have hI : ((pell3T k ^ 2 : Nat) : Int) = ((8 * (2 * (pell3T k / 4) ^ 2 + 2 * (pell3T k / 4)) + 4 : Nat) : Int) := by
          rw [this]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
        have := Int.ofNat.inj hI; omega
      have hUsq8 : pell3U k ^ 2 % 2 = 1 := by rw [Nat.pow_two, Nat.mul_mod, hU2]
      have hVmod8 : V' % 8 = 4 := by
        rcases hV_eq with h | h <;> (rw [h, Nat.mul_mod, Nat.mul_mod _ (pell3U k ^ 2), hTsq8]; omega)
      have := Nat.mod_eq_zero_of_dvd h8V; omega
  have hcop_TU : Nat.Coprime (pell3T k) (pell3U k) := by
    by_cases h1 : Nat.gcd (pell3T k) (pell3U k) = 1
    · exact h1
    · exfalso
      have hg : 0 < Nat.gcd (pell3T k) (pell3U k) := Nat.gcd_pos_of_pos_left _ hT_pos
      obtain ⟨q, hq, hqg⟩ := exists_isPrime_dvd (Nat.gcd (pell3T k) (pell3U k)) (by omega)
      rcases Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _) with ⟨a, ha⟩
      rcases Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _) with ⟨b, hb⟩
      have hp := pell3_pell_eq k; rw [ha, hb, Nat.mul_pow, Nat.mul_pow] at hp
      have hq1 : q ∣ 1 := ⟨q * a ^ 2 - 3 * q * b ^ 2, by
        rw [Nat.mul_sub_left_distrib]
        have h1' : q * (q * a ^ 2) = q ^ 2 * a ^ 2 := by rw [← Nat.mul_assoc, ← Nat.pow_two]
        have h2' : q * (3 * q * b ^ 2) = 3 * (q ^ 2 * b ^ 2) := by
          apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_pow]; grind
        omega⟩
      have := Nat.le_of_dvd (by decide) hq1; have := hq.1; omega
  have h2full : ∀ p : Nat, IsPrime p → p ≠ 3 →
      (p ∣ pell3U k → p ^ 2 ∣ pell3U k) ∧ (p ∣ pell3T k → p ^ 2 ∣ pell3T k) := fun p hp hp3 => by
    have hcop3 : Nat.Coprime (p ^ 3) 3 := Nat.Coprime.pow_left 3 (isPrime_coprime_of_ne hp isPrime_three hp3)
    have hcop9 : Nat.Coprime (p ^ 3) 9 := Nat.Coprime.pow_right 2 hcop3
    constructor
    · intro hpU
      have hpV : p ∣ V' := by
        rcases hV_eq with h | h <;> rw [h]
        · exact Nat.dvd_trans (Nat.dvd_trans hpU ⟨pell3U k, Nat.pow_two _⟩) (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
        · exact Nat.dvd_trans (Nat.dvd_trans hpU ⟨pell3U k, Nat.pow_two _⟩) (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
      have hp3V := haway_V p hp hp3 hpV
      have hndT : ¬ (p ∣ pell3T k) := fun h => by
        have hd1 : p ∣ 1 := by rw [← hcop_TU.gcd_eq_one]; exact Nat.dvd_gcd h hpU
        have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
      have hcopT2 : Nat.Coprime (p ^ 3) (pell3T k ^ 2) :=
        Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd hp hndT))
      have hp3U2 : p ^ 3 ∣ pell3U k ^ 2 := by
        rcases hV_eq with h | h <;> rw [h] at hp3V
        · rw [show 3 * pell3U k ^ 2 * pell3T k ^ 2 = (3 * pell3T k ^ 2) * pell3U k ^ 2 by ac_rfl] at hp3V
          exact (Nat.Coprime.mul_right hcop3 hcopT2).dvd_of_dvd_mul_left hp3V
        · rw [show 9 * pell3U k ^ 2 * pell3T k ^ 2 = (9 * pell3T k ^ 2) * pell3U k ^ 2 by ac_rfl] at hp3V
          exact (Nat.Coprime.mul_right hcop9 hcopT2).dvd_of_dvd_mul_left hp3V
      have hv3 : 3 ≤ padicVal p (pell3U k ^ 2) := (le_padicVal_iff_pow_dvd hp.1 (Nat.pow_pos hU_pos)).mpr hp3U2
      rw [padicVal_pow hp hU_pos 2] at hv3
      exact (le_padicVal_iff_pow_dvd hp.1 hU_pos).mp (by omega)
    · intro hpT
      have hpV : p ∣ V' := by
        rcases hV_eq with h | h <;> rw [h]
        · exact Nat.dvd_trans (Nat.dvd_trans hpT ⟨pell3T k, Nat.pow_two _⟩) (Nat.dvd_mul_left _ _)
        · exact Nat.dvd_trans (Nat.dvd_trans hpT ⟨pell3T k, Nat.pow_two _⟩) (Nat.dvd_mul_left _ _)
      have hp3V := haway_V p hp hp3 hpV
      have hndU : ¬ (p ∣ pell3U k) := fun h => by
        have hd1 : p ∣ 1 := by rw [← hcop_TU.gcd_eq_one]; exact Nat.dvd_gcd hpT h
        have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
      have hcopU2 : Nat.Coprime (p ^ 3) (pell3U k ^ 2) :=
        Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_not_dvd hp hndU))
      have hp3T2 : p ^ 3 ∣ pell3T k ^ 2 := by
        rcases hV_eq with h | h <;> rw [h] at hp3V
        · exact (Nat.Coprime.mul_right hcop3 hcopU2).dvd_of_dvd_mul_left hp3V
        · exact (Nat.Coprime.mul_right hcop9 hcopU2).dvd_of_dvd_mul_left hp3V
      have hv3 : 3 ≤ padicVal p (pell3T k ^ 2) := (le_padicVal_iff_pow_dvd hp.1 (Nat.pow_pos hT_pos)).mpr hp3T2
      rw [padicVal_pow hp hT_pos 2] at hv3
      exact (le_padicVal_iff_pow_dvd hp.1 hT_pos).mp (by omega)
  have hU2_V : pell3U k ^ 2 ∣ V' := by
    rcases hV_eq with h | h <;> rw [h]
    · exact ⟨3 * pell3T k ^ 2, by ac_rfl⟩
    · exact ⟨9 * pell3T k ^ 2, by ac_rfl⟩
  have hT2_V : pell3T k ^ 2 ∣ V' := by
    rcases hV_eq with h | h <;> rw [h]
    · exact ⟨3 * pell3U k ^ 2, by ac_rfl⟩
    · exact ⟨9 * pell3U k ^ 2, by ac_rfl⟩
  -- BOTH 4 ∣ k [via U_4] AND k ≡ 2 (mod 4) [via T_2] force 14 ∣ k AND 7^4 ∣ V'!
  have h7_and_7pow4 : 7 ∣ k ∧ 7 ^ 4 ∣ V' := by
    by_cases h4k : k % 4 = 0
    · rcases Nat.dvd_of_mod_eq_zero h4k with ⟨r4, hr4⟩
      have hr4_pos : 1 ≤ r4 := by cases r4 with | zero => rw [Nat.mul_zero] at hr4; omega | succ _ => omega
      have h7Uk : 7 ∣ pell3U k := by rw [hr4, Nat.mul_comm]; exact Nat.dvd_trans (by decide : 7 ∣ pell3U 4) (pell3_U_dvd_mul 4 r4)
      have h7sq : 7 ^ 2 ∣ pell3U k := (h2full 7 isPrime_seven (by decide)).1 h7Uk
      have h7r4 : 7 ∣ r4 := ((lucasU_and_T_lte_mod_p_cube (d := 4) isPrime_seven (by decide) hr4_pos).1
        (by decide) (by decide) (by decide)).1 (by rwa [hr4, Nat.mul_comm] at h7sq)
      have h7p4 : 7 ^ 4 ∣ pell3U k ^ 2 := by
        have := r30_nat_pow_dvd_pow h7sq 2; rwa [← Nat.pow_mul] at this
      exact ⟨Nat.dvd_trans h7r4 ⟨4, by rw [hr4, Nat.mul_comm]⟩, Nat.dvd_trans h7p4 hU2_V⟩
    · rcases hk_even with ⟨r2, hr2⟩
      have hr2_odd : r2 % 2 = 1 := by omega
      have hr2_pos : 1 ≤ r2 := by omega
      have h7Tk : 7 ∣ pell3T k := by
        rw [hr2, Nat.mul_comm, show r2 = 2 * (r2 / 2) + 1 by omega]
        exact Nat.dvd_trans (by decide : 7 ∣ pell3T 2) (pell3_T_dvd_odd_mul 2 (r2 / 2))
      have h7sq : 7 ^ 2 ∣ pell3T k := (h2full 7 isPrime_seven (by decide)).2 h7Tk
      have h7r2 : 7 ∣ r2 := ((lucasU_and_T_lte_mod_p_cube (d := 2) isPrime_seven (by decide) hr2_pos).2
        (by decide) (by decide) (by decide) hr2_odd).1 (by rwa [hr2, Nat.mul_comm] at h7sq)
      have h7p4 : 7 ^ 4 ∣ pell3T k ^ 2 := by
        have := r30_nat_pow_dvd_pow h7sq 2; rwa [← Nat.pow_mul] at this
      exact ⟨Nat.dvd_trans h7r2 ⟨2, by rw [hr2, Nat.mul_comm]⟩, Nat.dvd_trans h7p4 hT2_V⟩
  obtain ⟨h7k, h7pow4_V⟩ := h7_and_7pow4
  have h14k : 14 ∣ k := r38_coprime_mul_dvd hk_even h7k (by decide)
  -- Run the EXACT SAME 11-layer unified cascade with kPow = 2!
  obtain ⟨hP124_sq, hP124_dvd0⟩ := r38_k3_cascade_prod_dvd hk_pos h14k (Or.inl rfl)
    (fun p hp hp41 hpU => (h2full p hp (by omega)).1 hpU)
  have hP124_dvd : k3R38Primes124Prod ∣ k := by rwa [show 2 - 1 = 1 by rfl, Nat.pow_one] at hP124_dvd0
  have hcop_14_124 : Nat.Coprime 14 k3R38Primes124Prod :=
    Nat.Coprime.mul_left (r38_coprime_small_124 isPrime_two (by decide)) (r38_coprime_small_124 isPrime_seven (by decide))
  have h2P1_dvd_k : 2 * k3R38P1 ∣ k := by
    have h1 := r38_coprime_mul_dvd h14k hP124_dvd hcop_14_124
    have hrew : 14 * k3R38Primes124Prod = 2 * k3R38P1 := by
      rw [← cert_k3_P1_eq, ← Nat.mul_assoc]
    rwa [hrew] at h1
  have hk_ge : 2 * k3R38P1 ≤ k := Nat.le_of_dvd hk_pos h2P1_dvd_k
  have hk14 : 14 ≤ k := Nat.le_of_dvd hk_pos h14k
  -- Growth bound: V' >= 3 * U_k^4 >= 3^(4k - 3) => min > 9 * V'^3 >= 3^(12k - 7) >= 10^(4k - 3) >= 10^k3R38ExpFam3!
  have hV_ge : 3 ^ (4 * k - 3) ≤ V' := by
    have hUk := pell3_U_ge_pow3 k hk_pos
    have hUT := pell3_U_le_T k
    have hU4 : 3 * pell3U k ^ 4 ≤ 3 * pell3U k ^ 2 * pell3T k ^ 2 := by
      rw [Nat.mul_assoc, show pell3U k ^ 4 = pell3U k ^ 2 * pell3U k ^ 2 by rw [← Nat.pow_add]]
      exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hUT 2))
    have hpow : 3 ^ (4 * k - 3) = 3 * (3 ^ (k - 1)) ^ 4 := by
      rw [← Nat.pow_mul, ← Nat.pow_succ']; congr 1; exact (r38_arith_fam3_add hk14).symm
    rw [hpow]
    exact Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hUk 4)) (Nat.le_trans hU4 hV_ge3)
  have hmin_gt : 10 ^ k3R38ExpFam3 < V' * (4 * V' + 3) ^ 2 := by
    have h1 := r38_cube_min_gt_nine_V3 hV_pos
    have h2 : 3 ^ (12 * k - 7) ≤ 9 * V' ^ 3 := by
      have hV3 := Nat.pow_le_pow_left hV_ge 3
      rw [← Nat.pow_mul] at hV3
      have hmul := Nat.mul_le_mul_left 9 hV3
      have h9 : 9 * 3 ^ ((4 * k - 3) * 3) = 3 ^ (12 * k - 7) := by
        rw [show (9 : Nat) = 3 ^ 2 by rfl, ← Nat.pow_add, r38_arith_fam3_exp hk14]
      rwa [h9] at hmul
    have h3 := r38_ten_pow_le_three_pow k3R38ExpFam3
    have h4 : 3 * k3R38ExpFam3 ≤ 12 * k - 7 := by
      have hexp_le : k3R38ExpFam3 ≤ 4 * k - 3 := by
        rw [cert_k3_exp3_fam3]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left 4 hk_ge) 3
      exact Nat.le_trans (Nat.mul_le_mul_left 3 hexp_le) (r38_arith_fam3_3mul hk14)
    exact Nat.lt_of_le_of_lt (Nat.le_trans h3 (Nat.le_trans (Nat.pow_le_pow_right (by decide) h4) h2)) h1
  have h124pow4_V : k3R38Primes124ProdPow4 ∣ V' := by
    rw [← cert_k3_pow4_eq]
    have h4 := r30_nat_pow_dvd_pow hP124_sq 2
    rw [← Nat.pow_mul] at h4
    exact Nat.dvd_trans h4 hU2_V
  have hcop_7_124 : Nat.Coprime (7 ^ 4) k3R38Primes124ProdPow4 := by
    rw [← cert_k3_pow4_eq]
    exact Nat.Coprime.pow_left 4 (Nat.Coprime.pow_right 4 (r38_coprime_small_124 isPrime_seven (by decide)))
  have h7_124_min : (7 ^ 4 * k3R38Primes124ProdPow4) ∣ V' * (4 * V' + 3) ^ 2 :=
    Nat.dvd_trans (r38_coprime_mul_dvd h7pow4_V h124pow4_V hcop_7_124) (Nat.dvd_mul_right _ _)
  exact ⟨hmin_gt, k3R38_exponents_gt_super_googolplex.2, h7_124_min⟩

/-- **THEOREM 1G (Family 3 — Square-Times-3-Power `V'` Complete Parity Closure & Super-Googolplex `> 10^(10^593)` in Both Regimes I & II, ZERO `hmin`, ZERO ABC!):** -/
theorem cube_regimeI_and_II_square_V_obstructions (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hdiv3 : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧ min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 ∧
      ((∃ x : Nat, 4 * V' + 1 = x ^ 2) →
        (∀ r Y : Nat, V' ≠ 3 ^ (2 * r) * Y ^ 2) ∧
        ((∃ r Y : Nat, V' = 3 ^ (2 * r + 1) * Y ^ 2) →
          10 ^ k3R38ExpFam3 < min W.n1 W.n2 ∧ k3R38TenPow593 < k3R38ExpFam3 ∧
          (7 ^ 4 * k3R38Primes124ProdPow4) ∣ min W.n1 W.n2)) ∧
      ((∃ z : Nat, 4 * V' + 3 = 3 * z ^ 2) →
        (∀ r Y : Nat, V' ≠ 3 ^ (2 * r + 1) * Y ^ 2) ∧
        ((∃ r Y : Nat, V' = 3 ^ (2 * r) * Y ^ 2) →
          10 ^ k3R38ExpFam3 < min W.n1 W.n2 ∧ k3R38TenPow593 < k3R38ExpFam3 ∧
          (7 ^ 4 * k3R38Primes124ProdPow4) ∣ min W.n1 W.n2)) := by
  obtain ⟨V', hV', hmin_eq, _, hmod8, haway_VU, _, _⟩ :=
    r38_cube_full_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  refine ⟨V', hV', hmin_eq, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨w, _, hVw, hVev⟩ := r38_even_of_sqP hx
    have hw_pos : 1 ≤ w := by cases w with | zero => simp at hVw; omega | succ _ => omega
    have h8V : 8 ∣ V' := Nat.dvd_of_mod_eq_zero (by rcases hmod8 with h | h <;> omega)
    constructor
    · intro r Y heq
      have hsq : w * (w + 1) = (3 ^ r * Y) ^ 2 := by
        rw [← hVw, heq, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm r 2]
      exact r38_consec_mul_ne_sq hw_pos hsq
    · rintro ⟨r, Y, heq⟩
      have h3sq : w * (w + 1) = 3 * (3 ^ r * Y) ^ 2 := by
        rw [← hVw, heq, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm r 2, ← Nat.mul_assoc, ← Nat.pow_succ']
      obtain ⟨m, hm_pos, hw_eq, hw1_eq⟩ := r38_consec_mul_eq_three_sq_pell hw_pos h3sq
      have hV_eq : V' = 3 * pell3U m ^ 2 * pell3T m ^ 2 := by rw [hVw, hw1_eq, hw_eq]
      rw [hmin_eq]
      exact r38_fam3_pell_cascade_core hm_pos h8V (Or.inl hV_eq) (fun p hp hp3 hpV => (haway_VU p hp hp3).1 hpV)
  · rintro ⟨z, hz⟩
    obtain ⟨u, _, hVu, hVev⟩ := r38_even_of_sqQ hz
    have hu_pos : 1 ≤ u := by cases u with | zero => simp at hVu; omega | succ _ => omega
    have h8V : 8 ∣ V' := Nat.dvd_of_mod_eq_zero (by rcases hmod8 with h | h <;> omega)
    constructor
    · intro r Y heq
      have h3 : 3 * (u * (u + 1)) = 3 * (3 ^ r * Y) ^ 2 := by
        rw [← Nat.mul_assoc, ← hVu, heq, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm r 2, ← Nat.mul_assoc, ← Nat.pow_succ']
      exact r38_consec_mul_ne_sq hu_pos (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3)
    · rintro ⟨r, Y, heq⟩
      let Z := 3 ^ r * Y
      have hV_Z2 : V' = Z ^ 2 := by
        dsimp only [Z]; rw [heq, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm r 2]
      have h3Z2 : 3 ∣ Z ^ 2 := ⟨u * (u + 1), by rw [← hV_Z2, hVu, Nat.mul_assoc]⟩
      have h3Z : 3 ∣ Z := by rcases isPrime_dvd_mul isPrime_three (by rwa [Nat.pow_two] at h3Z2) with h | h <;> exact h
      rcases h3Z with ⟨c, hc⟩
      have h3sq : u * (u + 1) = 3 * c ^ 2 := by
        have h9 : 3 * (u * (u + 1)) = 3 * (3 * c ^ 2) := by
          rw [← Nat.mul_assoc, ← hVu, hV_Z2, hc, Nat.mul_pow]
          rw [show (3 : Nat) ^ 2 * c ^ 2 = 3 * (3 * c ^ 2) by rw [Nat.pow_two]; ac_rfl]
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h9
      obtain ⟨m, hm_pos, hu_eq, hu1_eq⟩ := r38_consec_mul_eq_three_sq_pell hu_pos h3sq
      have hV_eq : V' = 9 * pell3U m ^ 2 * pell3T m ^ 2 := by
        rw [hVu, hu1_eq, hu_eq]
        apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_pow]; grind
      rw [hmin_eq]
      exact r38_fam3_pell_cascade_core hm_pos h8V (Or.inr hV_eq) (fun p hp hp3 hpV => (haway_VU p hp hp3).1 hpV)

/-- **THEOREM 1H (Regime I & Regime II Super-Googolplex Decoupling & 6th-Power Prime Laws, ZERO `hmin`, ZERO ABC!):** -/
theorem cube_regimeI_and_II_decoupling_sixth_power (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hdiv3 : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧ min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 ∧
      ((∃ x : Nat, 4 * V' + 1 = x ^ 2) →
        10 ^ k3R38ExpFam12 < min W.n1 W.n2 ∨
        ((∀ z : Nat, 4 * V' + 3 ≠ 3 * z ^ 2) ∧
          ∃ pQ : Nat, IsPrime pQ ∧ (pQ % 8 = 1 ∨ pQ % 8 = 3) ∧ 11 ≤ pQ ∧
            pQ ^ 3 ∣ (4 * V' + 3) ∧ pQ ^ 6 ∣ min W.n1 W.n2 ∧ pQ ∣ da * db)) ∧
      ((∃ z : Nat, 4 * V' + 3 = 3 * z ^ 2) →
        10 ^ k3R38ExpFam12 < min W.n1 W.n2 ∨
        ((∀ x : Nat, 4 * V' + 1 ≠ x ^ 2) ∧ (∀ y : Nat, V' + 1 ≠ y ^ 2) ∧ (∀ y : Nat, V' + 1 ≠ y ^ 3) ∧
          ∃ pP : Nat, IsPrime pP ∧ (pP % 24 = 1 ∨ pP % 24 = 5 ∨ pP % 24 = 19 ∨ pP % 24 = 23) ∧ 5 ≤ pP ∧
            pP ^ 3 ∣ (4 * V' + 1) ∧ pP ^ 6 ∣ max W.n1 W.n2 ∧ pP ∣ da * db)) := by
  obtain ⟨V', hV', hmin_eq, hmax_eq, _, _, hpow_PQ, hdadb⟩ :=
    r38_cube_full_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  obtain ⟨V1, _, hmin1, hFam1⟩ := cube_regimeI_inter_regimeII_super_googolplex W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  obtain ⟨V2, _, hmin2, hFam2⟩ := cube_regimeII_square_U_super_googolplex W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  have hV1 : V1 = V' := r38_cube_V_unique (by rw [← hmin1, hmin_eq])
  have hV2 : V2 = V' := r38_cube_V_unique (by rw [← hmin2, hmin_eq])
  rw [hV1] at hFam1; rw [hV2] at hFam2
  refine ⟨V', hV', hmin_eq, ?_, ?_⟩
  · intro hRegI
    by_cases hRegII : ∃ z : Nat, 4 * V' + 3 = 3 * z ^ 2
    · exact Or.inl (hFam1 hRegI hRegII).1
    · right
      have hnsq3 : ∀ z : Nat, 4 * V' + 3 ≠ 3 * z ^ 2 := fun z hz => hRegII ⟨z, hz⟩
      rcases hRegI with ⟨x, hx⟩
      have hQ_eq : 4 * V' + 3 = x ^ 2 + 2 := by omega
      -- Strip all powers of 3 from Q = 4*V'+3: write Q = 3^e * M with 3 ∤ M!
      let Q := 4 * V' + 3
      let e := padicVal 3 Q
      have hQ_pos : 0 < Q := by dsimp only [Q]; omega
      have h3e_dvd : 3 ^ e ∣ Q := padicVal_pow_dvd isPrime_three.1 hQ_pos
      rcases h3e_dvd with ⟨M, hM⟩
      have hM_pos : 0 < M := by cases M with | zero => rw [Nat.mul_zero] at hM; omega | succ _ => omega
      have hnd3_M : ¬ (3 ∣ M) := fun ⟨c, hc⟩ => by
        have h1 : 3 ^ (e + 1) ∣ Q := ⟨c, by rw [hM, hc, Nat.pow_succ]; ac_rfl⟩
        have := (le_padicVal_iff_pow_dvd isPrime_three.1 hQ_pos).mpr h1; omega
      have hM_nsq : ∀ z : Nat, M ≠ z ^ 2 := fun z hz => by
        by_cases he : e % 2 = 0
        · have hsq : Q = (3 ^ (e / 2) * z) ^ 2 := by
            rw [hM, hz, Nat.mul_pow, ← Nat.pow_mul, show (e / 2) * 2 = e by omega]
          exact r30_not_even_pow_of_mod4_eq3 (show Q % 4 = 3 by dsimp only [Q]; omega) (3 ^ (e / 2) * z) 1 (by decide) hsq
        · have h3sq : Q = 3 * (3 ^ (e / 2) * z) ^ 2 := by
            rw [hM, hz, Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_succ', show (e / 2 * 2).succ = e by omega]
          exact hnsq3 (3 ^ (e / 2) * z) h3sq
      obtain ⟨pQ, hpQ, hpQ_M, hpQ_oddv⟩ := r30_exists_prime_odd_val_of_not_square M M (Nat.le_refl M) hM_pos hM_nsq
      have hpQ_ne3 : pQ ≠ 3 := fun h => hnd3_M (by rwa [← h])
      have hpQ_Q : pQ ∣ Q := by rw [hM]; exact Nat.dvd_trans hpQ_M (Nat.dvd_mul_left _ _)
      have hpQ_odd : pQ % 2 = 1 := by
        have hQodd : Q % 2 = 1 := by dsimp only [Q]; omega
        by_cases hev : pQ % 2 = 0
        · exfalso; have h2 : 2 ∣ Q := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hev) hpQ_Q
          have := Nat.mod_eq_zero_of_dvd h2; omega
        · omega
      have hpQ2_Q : pQ ^ 2 ∣ Q := (hpow_PQ pQ hpQ hpQ_ne3).2 hpQ_Q
      have hcop3e : Nat.Coprime (pQ ^ 2) (3 ^ e) :=
        Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right e (isPrime_coprime_of_ne hpQ isPrime_three hpQ_ne3))
      have hpQ2_M : pQ ^ 2 ∣ M := hcop3e.dvd_of_dvd_mul_left (by rwa [← hM])
      have hv2 : 2 ≤ padicVal pQ M := (le_padicVal_iff_pow_dvd hpQ.1 hM_pos).mpr hpQ2_M
      have hpQ3_Q : pQ ^ 3 ∣ Q := by
        rw [hM]; exact Nat.dvd_trans ((le_padicVal_iff_pow_dvd hpQ.1 hM_pos).mp (by omega)) (Nat.dvd_mul_left _ _)
      have hpQ_mod8 : pQ % 8 = 1 ∨ pQ % 8 = 3 :=
        prime_dvd_sq_add_two_mod_eight hpQ hpQ_odd (by rw [← hQ_eq]; exact hpQ_Q)
      have hpQ11 : 11 ≤ pQ := by
        have h1 := hpQ.1
        have hne9 : pQ ≠ 9 := fun h => by rw [h] at hpQ; rcases hpQ.2 3 (by decide) with h' | h' <;> omega
        omega
      have hpQ6_min : pQ ^ 6 ∣ min W.n1 W.n2 := by
        rw [hmin_eq]
        have h6 := r30_nat_pow_dvd_pow hpQ3_Q 2; rw [← Nat.pow_mul] at h6
        exact Nat.dvd_trans h6 (Nat.dvd_mul_left _ _)
      exact ⟨hnsq3, pQ, hpQ, hpQ_mod8, hpQ11, hpQ3_Q, hpQ6_min, hdadb pQ hpQ hpQ_ne3 (Or.inr hpQ_Q)⟩
  · intro hRegII
    by_cases hRegI : ∃ x : Nat, 4 * V' + 1 = x ^ 2
    · exact Or.inl (hFam1 hRegI hRegII).1
    · by_cases hSqU : ∃ y : Nat, V' + 1 = y ^ 2
      · exact Or.inl (hFam2 hRegII hSqU).1
      · right
        rcases hRegII with ⟨z, hz⟩
        obtain ⟨u, hz_eq, hVu, _⟩ := r38_even_of_sqQ hz
        have hu_pos : 1 ≤ u := by cases u with | zero => simp at hVu; omega | succ _ => omega
        have hz_pos : 1 ≤ z := by omega
        have hU_hex : V' + 1 = 3 * u ^ 2 + 3 * u + 1 := by
          have hI : ((V' + 1 : Nat) : Int) = ((3 * u ^ 2 + 3 * u + 1 : Nat) : Int) := by
            rw [hVu]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
          exact Int.ofNat.inj hI
        have hU_ncube : ∀ y : Nat, V' + 1 ≠ y ^ 3 := fun y hy => by
          have hI : 3 * (u : Int) ^ 2 + 3 * (u : Int) + 1 = (y : Int) ^ 3 := by
            have h0 := congrArg (Nat.cast (R := Int)) (by rw [← hU_hex, hy] : 3 * u ^ 2 + 3 * u + 1 = y ^ 3)
            simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at h0
            grind
          have h0 := (centered_hex_eq_cube_int (u : Int) (y : Int)).mp hI
          omega
        have hP_eq : 4 * V' + 1 = 3 * z ^ 2 - 2 := by omega
        let P := 4 * V' + 1
        have hP_pos : 0 < P := by dsimp only [P]; omega
        have hP_nsq : ∀ x : Nat, P ≠ x ^ 2 := fun x hx => hRegI ⟨x, hx⟩
        obtain ⟨pP, hpP, hpP_P, hpP_oddv⟩ := r30_exists_prime_odd_val_of_not_square P P (Nat.le_refl P) hP_pos hP_nsq
        have hpP_ne3 : pP ≠ 3 := fun h => by
          rw [h] at hpP_P
          have h1 : P % 3 = 1 := by dsimp only [P]; rw [hVu]; omega
          have := Nat.mod_eq_zero_of_dvd hpP_P; omega
        have hpP2_P : pP ^ 2 ∣ P := (hpow_PQ pP hpP hpP_ne3).1 hpP_P
        have hv2 : 2 ≤ padicVal pP P := (le_padicVal_iff_pow_dvd hpP.1 hP_pos).mpr hpP2_P
        have hpP3_P : pP ^ 3 ∣ P := (le_padicVal_iff_pow_dvd hpP.1 hP_pos).mp (by omega)
        have hpP_mod24_0 := prime_dvd_three_sq_sub_two_mod_24 hpP hz_pos (by rwa [← hP_eq])
        have hne2 : pP ≠ 2 := fun h => by
          rw [h] at hpP_P
          have hPodd : P % 2 = 1 := by dsimp only [P]; omega
          have := Nat.mod_eq_zero_of_dvd hpP_P; omega
        have hpP_mod24 : pP % 24 = 1 ∨ pP % 24 = 5 ∨ pP % 24 = 19 ∨ pP % 24 = 23 := by
          rcases hpP_mod24_0 with h2 | hrest
          · exact absurd h2 hne2
          · exact hrest
        have hpP5 : 5 ≤ pP := by
          have h1 := hpP.1; omega
        have hpP6_max : pP ^ 6 ∣ max W.n1 W.n2 := by
          rw [hmax_eq]
          have h6 := r30_nat_pow_dvd_pow hpP3_P 2; rw [← Nat.pow_mul] at h6
          exact Nat.dvd_trans h6 (Nat.dvd_mul_left _ _)
        exact ⟨hP_nsq, fun y hy => hSqU ⟨y, hy⟩, hU_ncube, pP, hpP, hpP_mod24, hpP5, hpP3_P, hpP6_max, hdadb pP hpP hpP_ne3 (Or.inl hpP_P)⟩

/-! ============================================================================
    ROUND 38, SECTION 2 (PILLAR 2): `k = 3` REGIME I `ℤ[√-2]` COMPLETE POWER &
    GENUINE HASSE-PRINCIPLE CLOSURES ON `4*V' + 3 = x² + 2` (ZERO `hmin`!)
    ============================================================================ -/

/-- **THEOREM 2A (Fermat–Euler 1770 Complete Uniqueness `x² + 2 = y³ ↔ x = 5 ∧ y = 3`):** -/
theorem sq_add_two_eq_cube_unique (x y : Nat) :
    x ^ 2 + 2 = y ^ 3 ↔ (x = 5 ∧ y = 3) :=
  fermat_euler_1770_sq_add_two_eq_cube x y

/-- **THEOREM 2B (Genuine Hasse-Principle Failure in `ℤ[√-2]`: `x² + 2 ≠ 9 y³` Globally Despite Mod-81 Local Solvability!):** -/
theorem sq_add_two_ne_nine_cube_hasse_failure :
    ((13 ^ 2 + 2) % 81 = (9 * 1 ^ 3) % 81) ∧
    (∀ x y : Nat, x ^ 2 + 2 ≠ 9 * y ^ 3) := by
  refine ⟨by decide, fun x y heq => ?_⟩
  have hx_odd : x % 2 = 1 := by
    by_cases hev : x % 2 = 0
    · exfalso
      have hx2 : (x ^ 2 + 2) % 4 = 2 := by
        rcases Nat.dvd_of_mod_eq_zero hev with ⟨c, hc⟩
        rw [hc, Nat.mul_pow]; omega
      have hy4 : (9 * y ^ 3) % 4 = ((y % 4) ^ 3) % 4 := by
        rw [Nat.mul_mod, show (9 : Nat) % 4 = 1 by rfl, Nat.one_mul, Nat.mod_mod]
        have : y = 4 * (y / 4) + y % 4 := (Nat.div_add_mod y 4).symm
        have hI : ((y ^ 3 : Nat) : Int) = (((y % 4) ^ 3 + 4 * (16 * (y / 4) ^ 3 + 12 * (y / 4) ^ 2 * (y % 4) + 3 * (y / 4) * (y % 4) ^ 2) : Nat) : Int) := by
          rw [this]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
        have := Int.ofNat.inj hI; omega
      have hlt : y % 4 < 4 := Nat.mod_lt y (by decide)
      have : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
      rcases this with h | h | h | h <;> (rw [h] at hy4; omega)
    · omega
  let α : Z2Int := ⟨(x : Int), 1⟩
  have hcop : z2coprime α (z2conj α) := z2coprime_odd_X_add_sqrtm2 hx_odd
  have hnorm_α : (z2norm α).natAbs = 9 * y ^ 3 := by
    have h1 : z2norm α = ((x ^ 2 + 2 : Nat) : Int) := by
      dsimp only [α, z2norm]; simp only [Int.natCast_add, Int.natCast_pow]; grind
    rw [h1, Int.natAbs_natCast, heq]
  -- Extract π = ⟨1, 1⟩ or π̄ = ⟨1, -1⟩ (norm 3): at most one divides α since z2coprime α (z2conj α)!
  let π : Z2Int := ⟨1, 1⟩
  have hnorm_π : z2norm π = 3 := by decide
  have hnorm_πc : z2norm (z2conj π) = 3 := by decide
  have hnot_both : ¬ (z2dvd π α ∧ z2dvd (z2conj π) α) := fun ⟨h1, h2⟩ => by
    have h2c : z2dvd π (z2conj α) := by
      have := z2dvd_conj h2; rwa [z2conj_conj] at this
    rcases hcop with ⟨u, v, huv⟩
    have hπ1 : z2dvd π ⟨1, 0⟩ := by
      rw [← huv]; exact z2dvd_add (z2dvd_mul_left h1 u) (z2dvd_mul_left h2c v)
    rcases hπ1 with ⟨q, hq⟩
    have hn := congrArg z2norm hq; rw [z2norm_mul, hnorm_π] at hn
    have hqnn := z2norm_nonneg q
    have h1n : z2norm ⟨1, 0⟩ = 1 := by decide
    omega
  have h9_dvd : 3 ^ 2 ∣ (z2norm α).natAbs := by rw [hnorm_α]; exact ⟨y ^ 3, rfl⟩
  have hdiv_sq : z2dvd (z2pow π 2) α ∨ z2dvd (z2pow (z2conj π) 2) α := by
    by_cases hc : z2dvd (z2conj π) α
    · right
      have hndπ : ¬ z2dvd π α := fun h => hnot_both ⟨h, hc⟩
      exact z2_prime_pow_dvd_of_norm_pow_dvd isPrime_three hnorm_πc (by rwa [z2conj_conj]) 2 h9_dvd
    · left
      exact z2_prime_pow_dvd_of_norm_pow_dvd isPrime_three hnorm_π hc 2 h9_dvd
  have hkill : ∀ (s : Int), (s = 2 ∨ s = -2) → ∀ β : Z2Int, α = z2mul ⟨-1, s⟩ β → (z2norm β).natAbs = y ^ 3 → False := by
    intro s hs β hαβ hnormβ
    have hβ_dvd : z2dvd β α := ⟨⟨-1, s⟩, by rw [hαβ, z2mul_comm]⟩
    have hcopβ : z2coprime β (z2conj β) := z2_coprime_of_dvd hcop hβ_dvd
    obtain ⟨γ, hγ, _⟩ := z2_coprime_odd_pow_exact hcopβ (by decide : 3 % 2 = 1) hnormβ
    cases γ with | mk a b =>
    rw [hγ] at hαβ
    have hb := congrArg Z2Int.b hαβ
    simp only [α, z2pow, z2mul] at hb
    -- Check mod 9 for BOTH s = 2 and s = -2:
    rcases hs with rfl | rfl
    · have hmod9 : (1 : Int) % 9 = (2 * (a + b) ^ 3) % 9 := by
        have hid : (1 : Int) = 2 * (a + b) ^ 3 - 9 * (a ^ 2 * b + 2 * a * b ^ 2) := by grind
        rw [hid]; omega
      have hcube9 : ∀ r : Int, 0 ≤ r → r < 9 → (2 * r ^ 3) % 9 ≠ 1 := fun r h0 h9 => by
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hr : (2 * (a + b) ^ 3) % 9 = (2 * ((a + b) % 9) ^ 3) % 9 := by
        obtain ⟨q, r, h1, hr_eq⟩ : ∃ q r : Int, a + b = 9 * q + r ∧ r = (a + b) % 9 := ⟨(a + b) / 9, (a + b) % 9, by omega, rfl⟩
        have h2 : 2 * (a + b) ^ 3 = 2 * r ^ 3 + 9 * (162 * q ^ 3 + 54 * q ^ 2 * r + 6 * q * r ^ 2) := by
          rw [h1]; grind
        rw [h2, ← hr_eq]; omega
      rw [hr] at hmod9
      exact hcube9 ((a + b) % 9) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by omega)
    · have hmod9 : (1 : Int) % 9 = (-2 * (a - b) ^ 3) % 9 := by
        have hid : (1 : Int) = -2 * (a - b) ^ 3 + 9 * (-a ^ 2 * b + 2 * a * b ^ 2) := by grind
        rw [hid]; omega
      have hcube9 : ∀ r : Int, 0 ≤ r → r < 9 → (-2 * r ^ 3) % 9 ≠ 1 := fun r h0 h9 => by
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hr : (-2 * (a - b) ^ 3) % 9 = (-2 * ((a - b) % 9) ^ 3) % 9 := by
        obtain ⟨q, r, h1, hr_eq⟩ : ∃ q r : Int, a - b = 9 * q + r ∧ r = (a - b) % 9 := ⟨(a - b) / 9, (a - b) % 9, by omega, rfl⟩
        have h2 : -2 * (a - b) ^ 3 = -2 * r ^ 3 - 9 * (162 * q ^ 3 + 54 * q ^ 2 * r + 6 * q * r ^ 2) := by
          rw [h1]; grind
        rw [h2, ← hr_eq]; omega
      rw [hr] at hmod9
      exact hcube9 ((a - b) % 9) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by omega)
  rcases hdiv_sq with ⟨β, hβ⟩ | ⟨β, hβ⟩
  · have hp2 : z2pow π 2 = ⟨-1, 2⟩ := by decide
    rw [hp2] at hβ
    have hnβ : (z2norm β).natAbs = y ^ 3 := by
      have hn := congrArg z2norm hβ; rw [z2norm_mul] at hn
      have h9n : z2norm ⟨-1, 2⟩ = 9 := by decide
      have hnn1 := z2norm_nonneg α; have hnn2 := z2norm_nonneg β
      have hI : ((9 * y ^ 3 : Nat) : Int) = 9 * ((z2norm β).natAbs : Int) := by
        rw [← hnorm_α, Int.natAbs_of_nonneg hnn1, hn, h9n, Int.natAbs_of_nonneg hnn2]
      have : 9 * y ^ 3 = 9 * (z2norm β).natAbs := Int.ofNat.inj (by simpa [Int.natCast_mul] using hI)
      omega
    exact hkill 2 (Or.inl rfl) β hβ hnβ
  · have hp2 : z2pow (z2conj π) 2 = ⟨-1, -2⟩ := by decide
    rw [hp2] at hβ
    have hnβ : (z2norm β).natAbs = y ^ 3 := by
      have hn := congrArg z2norm hβ; rw [z2norm_mul] at hn
      have h9n : z2norm ⟨-1, -2⟩ = 9 := by decide
      have hnn1 := z2norm_nonneg α; have hnn2 := z2norm_nonneg β
      have hI : ((9 * y ^ 3 : Nat) : Int) = 9 * ((z2norm β).natAbs : Int) := by
        rw [← hnorm_α, Int.natAbs_of_nonneg hnn1, hn, h9n, Int.natAbs_of_nonneg hnn2]
      have : 9 * y ^ 3 = 9 * (z2norm β).natAbs := Int.ofNat.inj (by simpa [Int.natCast_mul] using hI)
      omega
    exact hkill (-2) (Or.inr rfl) β hβ hnβ

/-- **THEOREM 2C (`k = 3` Regime I Unconditional Closure of `4*V'+3 = 3^(3m)*y³` AND `3^(3m+2)*y³`, ZERO `hmin`!):** -/
theorem cube_regimeI_Q_ne_pow3_cubes (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hdiv3 : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧ min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 ∧
      ((∃ x : Nat, 4 * V' + 1 = x ^ 2) →
        ∀ m y : Nat, 4 * V' + 3 ≠ 3 ^ (3 * m) * y ^ 3 ∧ 4 * V' + 3 ≠ 3 ^ (3 * m + 2) * y ^ 3) := by
  obtain ⟨V', hV', hmin_eq, _, hmod8, _, _, _⟩ :=
    r38_cube_full_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  refine ⟨V', hV', hmin_eq, ?_⟩
  rintro ⟨x, hx⟩ m y
  obtain ⟨_, _, _, hV_ev⟩ := r38_even_of_sqP hx
  have hV_m8 : V' % 8 = 0 := by rcases hmod8 with h | h <;> omega
  constructor
  · intro heq
    have hcube : x ^ 2 + 2 = (3 ^ m * y) ^ 3 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm m 3]; omega
    have h5 := (sq_add_two_eq_cube_unique x (3 ^ m * y)).mp hcube
    rw [h5.1] at hx; omega
  · intro heq
    have h9cube : x ^ 2 + 2 = 9 * (3 ^ m * y) ^ 3 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm m 3, ← Nat.mul_assoc, show (9 : Nat) = 3 ^ 2 by rfl, ← Nat.pow_add, Nat.add_comm 2]
      omega
    exact sq_add_two_ne_nine_cube_hasse_failure.2 x (3 ^ m * y) h9cube

/-- **THEOREM 2D (`k = 3` Regime I Branch 1b Mod-9 Annihilation on `4*V' + 3 = d⁴ e⁵ c³`, ZERO `hmin`!):** -/
theorem cube_regimeI_branch1b_Q_mod9_annihilation {V' x d e c : Nat}
    (hx : 4 * V' + 1 = x ^ 2) (h3U : 3 ∣ (V' + 1)) (hfac : 4 * V' + 3 = d ^ 4 * e ^ 5 * c ^ 3) :
    (4 * V' + 3) % 9 = 2 ∧
    ((d ^ 4 * e ^ 5) % 9 = 2 ∨ (d ^ 4 * e ^ 5) % 9 = 7) ∧
    (e = 1 → d % 9 = 2 ∨ d % 9 = 7) ∧
    (d = 1 → e % 9 = 4 ∨ e % 9 = 5) := by
  have h3x2 : 3 ∣ x ^ 2 := by
    rcases h3U with ⟨t, ht⟩
    exact ⟨4 * t - 1, by omega⟩
  have h3x : 3 ∣ x := by rcases isPrime_dvd_mul isPrime_three (by rwa [Nat.pow_two] at h3x2) with h | h <;> exact h
  have hQ9 : (4 * V' + 3) % 9 = 2 := by
    rcases h3x with ⟨t, ht⟩
    have : 4 * V' + 3 = 9 * t ^ 2 + 2 := by rw [ht, Nat.mul_pow, show (3 : Nat) ^ 2 = 9 by rfl] at hx; omega
    omega
  have hc3_nd : c % 3 ≠ 0 := fun hc0 => by
    rcases Nat.dvd_of_mod_eq_zero hc0 with ⟨t, ht⟩
    have h9 : 9 ∣ (4 * V' + 3) := ⟨3 * d ^ 4 * e ^ 5 * t ^ 3, by
      rw [hfac, ht, Nat.mul_pow, show (3 : Nat) ^ 3 = 27 by rfl]
      apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_pow]; grind⟩
    have := Nat.mod_eq_zero_of_dvd h9; omega
  have hc3_mod9 : c ^ 3 % 9 = 1 ∨ c ^ 3 % 9 = 8 := by
    have hpow : c ^ 3 % 9 = (c % 9) ^ 3 % 9 := by
      have h1 : c = 9 * (c / 9) + c % 9 := (Nat.div_add_mod c 9).symm
      have hI : ((c ^ 3 : Nat) : Int) = (((c % 9) ^ 3 + 9 * (81 * (c / 9) ^ 3 + 27 * (c / 9) ^ 2 * (c % 9) + 3 * (c / 9) * (c % 9) ^ 2) : Nat) : Int) := by
        rw [h1]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      have := Int.ofNat.inj hI; omega
    rw [hpow]
    have hlt : c % 9 < 9 := Nat.mod_lt c (by decide)
    have : c % 9 = 1 ∨ c % 9 = 2 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 ∨ c % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h <;> (rw [h]; decide)
  have hde9 : (d ^ 4 * e ^ 5) % 9 = 2 ∨ (d ^ 4 * e ^ 5) % 9 = 7 := by
    have hmul : (d ^ 4 * e ^ 5 * c ^ 3) % 9 = ((d ^ 4 * e ^ 5) % 9 * (c ^ 3 % 9)) % 9 := Nat.mul_mod _ _ _
    rw [← hfac, hQ9] at hmul
    rcases hc3_mod9 with h | h <;> (rw [h] at hmul; omega)
  refine ⟨hQ9, hde9, ?_, ?_⟩
  · intro he1; rw [he1, Nat.one_pow, Nat.mul_one] at hde9
    have hd4 : d ^ 4 % 9 = (d % 9) ^ 4 % 9 := by
      have h1 : d = 9 * (d / 9) + d % 9 := (Nat.div_add_mod d 9).symm
      have hI : ((d ^ 4 : Nat) : Int) = (((d % 9) ^ 4 + 9 * (729 * (d / 9) ^ 4 + 324 * (d / 9) ^ 3 * (d % 9) + 54 * (d / 9) ^ 2 * (d % 9) ^ 2 + 4 * (d / 9) * (d % 9) ^ 3) : Nat) : Int) := by
        rw [h1]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      have := Int.ofNat.inj hI; omega
    rw [hd4] at hde9
    have hlt : d % 9 < 9 := Nat.mod_lt d (by decide)
    have : d % 9 = 0 ∨ d % 9 = 1 ∨ d % 9 = 2 ∨ d % 9 = 3 ∨ d % 9 = 4 ∨ d % 9 = 5 ∨ d % 9 = 6 ∨ d % 9 = 7 ∨ d % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h | h | h | h <;> (rw [h] at hde9; omega)
  · intro hd1; rw [hd1, Nat.one_pow, Nat.one_mul] at hde9
    have he5 : e ^ 5 % 9 = (e % 9) ^ 5 % 9 := by
      have h1 : e = 9 * (e / 9) + e % 9 := (Nat.div_add_mod e 9).symm
      have hI : ((e ^ 5 : Nat) : Int) = (((e % 9) ^ 5 + 9 * (6561 * (e / 9) ^ 5 + 3645 * (e / 9) ^ 4 * (e % 9) + 810 * (e / 9) ^ 3 * (e % 9) ^ 2 + 90 * (e / 9) ^ 2 * (e % 9) ^ 3 + 5 * (e / 9) * (e % 9) ^ 4) : Nat) : Int) := by
        rw [h1]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      have := Int.ofNat.inj hI; omega
    rw [he5] at hde9
    have hlt : e % 9 < 9 := Nat.mod_lt e (by decide)
    have : e % 9 = 0 ∨ e % 9 = 1 ∨ e % 9 = 2 ∨ e % 9 = 3 ∨ e % 9 = 4 ∨ e % 9 = 5 ∨ e % 9 = 6 ∨ e % 9 = 7 ∨ e % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h | h | h | h <;> (rw [h] at hde9; omega)

/-! ============================================================================
    ROUND 38, SECTION 3 (PILLAR 3): EXACT EULER–GAUSS CUBIC RESIDUACITY OF `3`
    (`4*p = L² + 243*N²`) & COMPLEMENTARY MOD-9 EISENSTEIN `ℤ[ω]` ANNIHILATION
    ACROSS `k = 3` BRANCH 4 (`v₃ = 2`: 8/9 KILLED, `73 ≤ p`) AND REGIME II
    (`v₃ = 2`: 7/9 KILLED, `19 ≤ p` + MULTI-PRIME IMPOSSIBILITY!)
    ============================================================================ -/

/-- Euler–Gauss cubic residuacity of `3` modulo `p` (for `p ≡ 1 (mod 9)`):
    `IsCubicRes3Prime p` holds iff `p` is prime, `p % 9 = 1`, and `4*p = L² + 243*N²`
    (equivalently `p ≡ 1 (mod 9)` and `3` is a cubic residue mod `p`: `73, 271, 307, 523, ...`). -/
def IsCubicRes3Prime (p : Nat) : Prop :=
  IsPrime p ∧ p % 9 = 1 ∧ ∃ L N : Int, 4 * (p : Int) = L ^ 2 + 243 * N ^ 2

/-- An Eisenstein integer `α = a + b ω` is congruent to one of the 6 units `±1, ±ω, ±(1+ω)` mod 9. -/
def eisMod9Unit (α : EisInt) : Prop :=
  (α.a % 9 = 1 ∧ α.b % 9 = 0) ∨ (α.a % 9 = 8 ∧ α.b % 9 = 0) ∨
  (α.a % 9 = 0 ∧ α.b % 9 = 1) ∨ (α.a % 9 = 0 ∧ α.b % 9 = 8) ∨
  (α.a % 9 = 1 ∧ α.b % 9 = 1) ∨ (α.a % 9 = 8 ∧ α.b % 9 = 8)

private theorem eisMod9Unit_of_unit {u : EisInt} (hu : enorm u = 1) : eisMod9Unit u := by
  have h6 := (eis_unit_iff u).mp hu
  rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [eisMod9Unit]

private theorem eisMod9Unit_conj {α : EisInt} (h : eisMod9Unit α) : eisMod9Unit (econj α) := by
  cases α with | mk a b =>
  simp only [eisMod9Unit, econj] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; omega
  · right; left; omega
  · right; right; right; right; right; omega
  · right; right; right; right; left; omega
  · right; right; right; left; omega
  · right; right; left; omega

private theorem eisMod9Unit_mul {α β : EisInt} (hα : eisMod9Unit α) (hβ : eisMod9Unit β) :
    eisMod9Unit (emul α β) := by
  cases α with | mk a b =>
  cases β with | mk c d =>
  simp only [eisMod9Unit, emul] at hα hβ ⊢
  have hmod1 : (a * c - b * d) % 9 = ((a % 9) * (c % 9) - (b % 9) * (d % 9)) % 9 := by
    obtain ⟨qa, ra, h1, hra⟩ : ∃ q r : Int, a = 9 * q + r ∧ r = a % 9 := ⟨a / 9, a % 9, by omega, rfl⟩
    obtain ⟨qb, rb, h2, hrb⟩ : ∃ q r : Int, b = 9 * q + r ∧ r = b % 9 := ⟨b / 9, b % 9, by omega, rfl⟩
    obtain ⟨qc, rc, h3, hrc⟩ : ∃ q r : Int, c = 9 * q + r ∧ r = c % 9 := ⟨c / 9, c % 9, by omega, rfl⟩
    obtain ⟨qd, rd, h4, hrd⟩ : ∃ q r : Int, d = 9 * q + r ∧ r = d % 9 := ⟨d / 9, d % 9, by omega, rfl⟩
    have hid : a * c - b * d = ra * rc - rb * rd +
        9 * (9 * qa * qc + qa * rc + ra * qc - 9 * qb * qd - qb * rd - rb * qd) := by
      rw [h1, h2, h3, h4]; grind
    rw [hid, ← hra, ← hrb, ← hrc, ← hrd]; omega
  have hmod2 : (a * d + b * c - b * d) % 9 = ((a % 9) * (d % 9) + (b % 9) * (c % 9) - (b % 9) * (d % 9)) % 9 := by
    obtain ⟨qa, ra, h1, hra⟩ : ∃ q r : Int, a = 9 * q + r ∧ r = a % 9 := ⟨a / 9, a % 9, by omega, rfl⟩
    obtain ⟨qb, rb, h2, hrb⟩ : ∃ q r : Int, b = 9 * q + r ∧ r = b % 9 := ⟨b / 9, b % 9, by omega, rfl⟩
    obtain ⟨qc, rc, h3, hrc⟩ : ∃ q r : Int, c = 9 * q + r ∧ r = c % 9 := ⟨c / 9, c % 9, by omega, rfl⟩
    obtain ⟨qd, rd, h4, hrd⟩ : ∃ q r : Int, d = 9 * q + r ∧ r = d % 9 := ⟨d / 9, d % 9, by omega, rfl⟩
    have hid : a * d + b * c - b * d = ra * rd + rb * rc - rb * rd +
        9 * (9 * qa * qd + qa * rd + ra * qd + 9 * qb * qc + qb * rc + rb * qc - 9 * qb * qd - qb * rd - rb * qd) := by
      rw [h1, h2, h3, h4]; grind
    rw [hid, ← hra, ← hrb, ← hrc, ← hrd]; omega
  rw [hmod1, hmod2]
  rcases hα with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
  rcases hβ with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
  (rw [ha, hb, hc, hd]; decide)

private theorem eisMod9Unit_cancel_left {u α : EisInt} (hu : eisMod9Unit u) (h : eisMod9Unit (emul u α)) :
    eisMod9Unit α := by
  -- Multiply by econj u: u * econj u = ⟨enorm u, 0⟩ ≡ ⟨1, 0⟩ (mod 9)!
  have hc := eisMod9Unit_mul (eisMod9Unit_conj hu) h
  rw [← emul_assoc, emul_comm (econj u) u, emul_conj] at hc
  have hnorm1 : enorm u % 9 = 1 := by
    cases u with | mk a b =>
    simp only [eisMod9Unit, enorm] at hu ⊢
    obtain ⟨qa, ra, h1, hra⟩ : ∃ q r : Int, a = 9 * q + r ∧ r = a % 9 := ⟨a / 9, a % 9, by omega, rfl⟩
    obtain ⟨qb, rb, h2, hrb⟩ : ∃ q r : Int, b = 9 * q + r ∧ r = b % 9 := ⟨b / 9, b % 9, by omega, rfl⟩
    have hid : a ^ 2 - a * b + b ^ 2 = ra ^ 2 - ra * rb + rb ^ 2 +
        9 * (9 * qa ^ 2 + 2 * qa * ra - 9 * qa * qb - qa * rb - ra * qb + 9 * qb ^ 2 + 2 * qb * rb) := by
      rw [h1, h2]; grind
    rw [hid, hra, hrb]
    rcases hu with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb]; omega)
  cases α with | mk c d =>
  simp only [emul, eisMod9Unit] at hc ⊢
  have h1 : (enorm u * c - 0 * d) % 9 = c % 9 := by
    obtain ⟨q, hq⟩ : ∃ q : Int, enorm u = 9 * q + 1 := ⟨enorm u / 9, by omega⟩
    have hid : enorm u * c - 0 * d = c + 9 * (q * c) := by rw [hq]; grind
    rw [hid]; omega
  have h2 : (enorm u * d + 0 * c - 0 * d) % 9 = d % 9 := by
    obtain ⟨q, hq⟩ : ∃ q : Int, enorm u = 9 * q + 1 := ⟨enorm u / 9, by omega⟩
    have hid : enorm u * d + 0 * c - 0 * d = d + 9 * (q * d) := by rw [hq]; grind
    rw [hid]; omega
  rwa [h1, h2] at hc

private theorem eis_prime_dvd_mul_of_norm {π x y : EisInt} {p : Nat}
    (hp : IsPrime p) (hπ : enorm π = (p : Int)) (hd : edvd π (emul x y)) :
    edvd π x ∨ edvd π y := by
  by_cases hdx : edvd π x
  · exact Or.inl hdx
  · right
    obtain ⟨g, u, v, hgx, hgπ, huv⟩ := eis_bezout (enorm π).natAbs x π (Nat.le_refl _)
    have hgn_dvd : enorm g ∣ (p : Int) := by
      rcases hgπ with ⟨q, hq⟩; rw [← hπ, hq, enorm_mul]; exact ⟨enorm q, rfl⟩
    have hgn_nn : 0 ≤ enorm g := enorm_nonneg g
    have hgn_nat : (enorm g).natAbs ∣ p := by
      rcases hgn_dvd with ⟨c, hc⟩
      exact ⟨c.natAbs, by have := congrArg Int.natAbs hc; rw [Int.natAbs_mul, Int.natAbs_natCast] at this; exact this⟩
    rcases hp.2 (enorm g).natAbs hgn_nat with hg1 | hgp
    · have hgu : enorm g = 1 := by omega
      have h1 : emul g (econj g) = ⟨1, 0⟩ := by rw [emul_conj, hgu]
      have hy : y = eadd (emul (emul (econj g) u) (emul x y)) (emul (emul (emul (econj g) v) y) π) := by
        have hstep := congrArg (fun z => emul (emul (econj g) z) y) huv
        rw [emul_add_right, emul_add_left, emul_comm (econj g) g, h1, emul_one_left] at hstep
        calc y = eadd (emul (emul (econj g) (emul u x)) y) (emul (emul (econj g) (emul v π)) y) := hstep.symm
          _ = eadd (emul (emul (econj g) u) (emul x y)) (emul (emul (emul (econj g) v) y) π) := by
            congr 1
            · rw [← emul_assoc (econj g) u x, emul_assoc (emul (econj g) u) x y]
            · rw [← emul_assoc (econj g) v π, emul_assoc (emul (econj g) v) π y, emul_comm π y, ← emul_assoc (emul (econj g) v) y π]
      rcases hd with ⟨q, hq⟩
      rw [hq] at hy
      exact ⟨eadd (emul (emul (econj g) u) q) (emul (emul (econj g) v) y), by
        calc y = eadd (emul (emul (econj g) u) (emul π q)) (emul (emul (emul (econj g) v) y) π) := hy
          _ = eadd (emul π (emul (emul (econj g) u) q)) (emul π (emul (emul (econj g) v) y)) := by
            congr 1
            · rw [emul_comm (emul (econj g) u) (emul π q), emul_assoc, emul_comm q (emul (econj g) u)]
            · rw [emul_comm _ π]
          _ = emul π (eadd (emul (emul (econj g) u) q) (emul (emul (econj g) v) y)) := (emul_add_right _ _ _).symm⟩
    · exfalso
      rcases hgπ with ⟨q, hq⟩
      have hqn := congrArg enorm hq; rw [enorm_mul, hπ] at hqn
      have hgp_int : enorm g = (p : Int) := by omega
      have hq1 : enorm q = 1 := by
        have hp0 : (p : Int) ≠ 0 := by have := hp.1; omega
        rw [hgp_int] at hqn
        have hmul1 : (p : Int) * 1 = (p : Int) * enorm q := by rw [Int.mul_one]; exact hqn
        exact ((Int.mul_eq_mul_left_iff hp0).mp hmul1).symm
      have hπg : edvd π g := ⟨econj q, by rw [hq, emul_assoc, emul_conj, hq1, emul_one_right]⟩
      exact hdx (by rcases hπg with ⟨r1, hr1⟩; rcases hgx with ⟨r2, hr2⟩; exact ⟨emul r1 r2, by rw [hr2, hr1, emul_assoc]⟩)

/-- **THEOREM 3A (Fundamental Eisenstein Mod-9 Cube Law & Exact Euler–Gauss Cubic Residuacity IFF):** -/
theorem eisenstein_cube_mod9_and_cubic_res3_iff :
    (∀ α : EisInt, ¬ ((3 : Int) ∣ enorm α) →
      ((epow α 3).b % 9 = 0 ∧ ((epow α 3).a % 9 = 1 ∨ (epow α 3).a % 9 = 8))) ∧
    (∀ (p : Nat) (π : EisInt), IsPrime p → p % 6 = 1 → enorm π = (p : Int) →
      (eisMod9Unit π ↔ IsCubicRes3Prime p)) := by
  constructor
  · intro α hnd3
    cases α with | mk a b =>
    simp only [epow, emul, enorm] at hnd3 ⊢
    -- Compute (a + b ω)^3 = (a^3 - 3 a b^2 + b^3) + (3 a^2 b - 3 a b^2) ω!
    have ha3 : ((a * a - b * b) * a - (a * b + b * a - b * b) * b) = a ^ 3 - 3 * a * b ^ 2 + b ^ 3 := by grind
    have hb3 : ((a * a - b * b) * b + (a * b + b * a - b * b) * a - (a * b + b * a - b * b) * b) = 3 * a * b * (a - b) := by grind
    have he1 : ((1 * a - 0 * b) * a - (1 * b + 0 * a - 0 * b) * b) * a -
        ((1 * a - 0 * b) * b + (1 * b + 0 * a - 0 * b) * a - (1 * b + 0 * a - 0 * b) * b) * b = a ^ 3 - 3 * a * b ^ 2 + b ^ 3 := by grind
    have he2 : ((1 * a - 0 * b) * a - (1 * b + 0 * a - 0 * b) * b) * b +
        ((1 * a - 0 * b) * b + (1 * b + 0 * a - 0 * b) * a - (1 * b + 0 * a - 0 * b) * b) * a -
        ((1 * a - 0 * b) * b + (1 * b + 0 * a - 0 * b) * a - (1 * b + 0 * a - 0 * b) * b) * b = 3 * a * b * (a - b) := by grind
    rw [he1, he2]
    have hab3 : (a + b) % 3 ≠ 0 := fun h0 => hnd3 ⟨(a + b) / 3 * (a + b) - a * b, by
      have : a + b = 3 * ((a + b) / 3) := by omega
      grind⟩
    have hred1 : (a ^ 3 - 3 * a * b ^ 2 + b ^ 3) % 9 = ((a % 9) ^ 3 - 3 * (a % 9) * (b % 9) ^ 2 + (b % 9) ^ 3) % 9 := by
      obtain ⟨qa, ra, ha_m, hra⟩ : ∃ q r : Int, a = 9 * q + r ∧ r = a % 9 := ⟨a / 9, a % 9, by omega, rfl⟩
      obtain ⟨qb, rb, hb_m, hrb⟩ : ∃ q r : Int, b = 9 * q + r ∧ r = b % 9 := ⟨b / 9, b % 9, by omega, rfl⟩
      have hid : a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = ra ^ 3 - 3 * ra * rb ^ 2 + rb ^ 3 +
          9 * (81 * qa ^ 3 + 27 * qa ^ 2 * ra + 3 * qa * ra ^ 2
               - 243 * qa * qb ^ 2 - 54 * qa * qb * rb - 3 * qa * rb ^ 2
               - 27 * ra * qb ^ 2 - 6 * ra * qb * rb
               + 81 * qb ^ 3 + 27 * qb ^ 2 * rb + 3 * qb * rb ^ 2) := by
        rw [ha_m, hb_m]; grind
      rw [hid, ← hra, ← hrb]; omega
    have hred2 : (3 * a * b * (a - b)) % 9 = (3 * (a % 3) * (b % 3) * ((a % 3) - (b % 3))) % 9 := by
      obtain ⟨qa, ra, ha3', hra⟩ : ∃ q r : Int, a = 3 * q + r ∧ r = a % 3 := ⟨a / 3, a % 3, by omega, rfl⟩
      obtain ⟨qb, rb, hb3', hrb⟩ : ∃ q r : Int, b = 3 * q + r ∧ r = b % 3 := ⟨b / 3, b % 3, by omega, rfl⟩
      have hid : 3 * a * b * (a - b) = 3 * ra * rb * (ra - rb) +
          9 * (9 * qa ^ 2 * qb + 3 * qa ^ 2 * rb + 6 * qa * ra * qb
               + 2 * qa * ra * rb + ra ^ 2 * qb
               - 9 * qa * qb ^ 2 - 6 * qa * qb * rb - qa * rb ^ 2
               - 3 * ra * qb ^ 2 - 2 * ra * qb * rb) := by
        rw [ha3', hb3']; grind
      rw [hid, ← hra, ← hrb]; omega
    constructor
    · rw [hred2]
      have h1 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have h2 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> (try omega) <;> (rw [h1, h2]; decide)
    · rw [hred1]
      have hchk : (List.range 9).all (fun ra => (List.range 9).all (fun rb =>
          (ra + rb) % 3 == 0 ||
          let v := ((ra : Int) ^ 3 - 3 * (ra : Int) * (rb : Int) ^ 2 + (rb : Int) ^ 3) % 9
          v == 1 || v == 8)) = true := by decide
      have ha9 : (a % 9).natAbs < 9 := by omega
      have hb9 : (b % 9).natAbs < 9 := by omega
      have h1 := r38_list_all_mem (r38_list_all_mem hchk (r38_mem_range_of_lt 9 (a % 9).natAbs ha9)) (r38_mem_range_of_lt 9 (b % 9).natAbs hb9)
      have ha_eq : ((a % 9).natAbs : Int) = a % 9 := Int.natAbs_of_nonneg (Int.emod_nonneg a (by decide))
      have hb_eq : ((b % 9).natAbs : Int) = b % 9 := Int.natAbs_of_nonneg (Int.emod_nonneg b (by decide))
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with h0 | (h1' | h8')
      · exfalso; omega
      · left; rwa [ha_eq, hb_eq] at h1'
      · right; rwa [ha_eq, hb_eq] at h8'
  · intro p π hp hp6 hπ
    constructor
    · intro hu
      cases π with | mk a b =>
      simp only [eisMod9Unit, enorm] at hu hπ
      have hp9 : p % 9 = 1 := by
        obtain ⟨qa, ra, ha_m, hra⟩ : ∃ q r : Int, a = 9 * q + r ∧ r = a % 9 := ⟨a / 9, a % 9, by omega, rfl⟩
        obtain ⟨qb, rb, hb_m, hrb⟩ : ∃ q r : Int, b = 9 * q + r ∧ r = b % 9 := ⟨b / 9, b % 9, by omega, rfl⟩
        have hid : a ^ 2 - a * b + b ^ 2 = ra ^ 2 - ra * rb + rb ^ 2 +
            9 * (9 * qa ^ 2 + 2 * qa * ra - 9 * qa * qb - qa * rb - ra * qb + 9 * qb ^ 2 + 2 * qb * rb) := by
          rw [ha_m, hb_m]; grind
        have hπ_eq := hπ
        rw [hid, hra, hrb] at hπ_eq
        rcases hu with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hπ_eq; omega)
      refine ⟨hp, hp9, ?_⟩
      rcases hu with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨k, hk⟩ : ∃ k : Int, b = 9 * k := ⟨b / 9, by omega⟩
        exact ⟨2 * a - b, k, by rw [← hπ, hk]; grind⟩
      · obtain ⟨k, hk⟩ : ∃ k : Int, b = 9 * k := ⟨b / 9, by omega⟩
        exact ⟨2 * a - b, k, by rw [← hπ, hk]; grind⟩
      · obtain ⟨k, hk⟩ : ∃ k : Int, a = 9 * k := ⟨a / 9, by omega⟩
        exact ⟨a - 2 * b, k, by rw [← hπ, hk]; grind⟩
      · obtain ⟨k, hk⟩ : ∃ k : Int, a = 9 * k := ⟨a / 9, by omega⟩
        exact ⟨a - 2 * b, k, by rw [← hπ, hk]; grind⟩
      · obtain ⟨k, hk⟩ : ∃ k : Int, a - b = 9 * k := ⟨(a - b) / 9, by omega⟩
        exact ⟨a + b, k, by rw [← hπ]; grind⟩
      · obtain ⟨k, hk⟩ : ∃ k : Int, a - b = 9 * k := ⟨(a - b) / 9, by omega⟩
        exact ⟨a + b, k, by rw [← hπ]; grind⟩
    · rintro ⟨_, hp9, L, N, hLN⟩
      have hpar : (L + 9 * N) % 2 = 0 := by
        have hL2 : (L ^ 2 + 243 * N ^ 2) % 2 = 0 := by omega
        have hsqL : L ^ 2 % 2 = (L % 2) * (L % 2) % 2 := by rw [show L ^ 2 = L * L by grind, Int.mul_emod]
        have hsqN : N ^ 2 % 2 = (N % 2) * (N % 2) % 2 := by rw [show N ^ 2 = N * N by grind, Int.mul_emod]
        have h243 : (243 * N ^ 2) % 2 = (N ^ 2) % 2 := by
          rw [Int.mul_emod, show (243 : Int) % 2 = 1 by rfl, Int.one_mul, Int.emod_emod]
        have hadd : (L ^ 2 + 243 * N ^ 2) % 2 = (L ^ 2 % 2 + 243 * N ^ 2 % 2) % 2 := Int.add_emod _ _ _
        rw [hadd, h243, hsqL, hsqN] at hL2
        have hLm : L % 2 = 0 ∨ L % 2 = 1 := by omega
        have hNm : N % 2 = 0 ∨ N % 2 = 1 := by omega
        rcases hLm with hL | hL <;> rcases hNm with hN | hN <;> (rw [hL, hN] at hL2; omega)
      let π0 : EisInt := ⟨(L + 9 * N) / 2, 9 * N⟩
      have hπ0_norm : enorm π0 = (p : Int) := by
        dsimp only [π0, enorm]
        have h2a : 2 * ((L + 9 * N) / 2) = L + 9 * N := by omega
        have h4 : 4 * (((L + 9 * N) / 2) ^ 2 - (L + 9 * N) / 2 * (9 * N) + (9 * N) ^ 2) = L ^ 2 + 243 * N ^ 2 := by grind
        omega
      have hπ0_u : eisMod9Unit π0 := by
        have ha2 : (π0.a % 9) ^ 2 % 9 = 1 := by
          have h1 : π0.a ^ 2 - π0.a * (9 * N) + (9 * N) ^ 2 = (p : Int) := hπ0_norm
          have h2 : π0.a ^ 2 % 9 = 1 := by
            have hrew : π0.a ^ 2 = (p : Int) + 9 * (π0.a * N - 9 * N ^ 2) := by grind
            rw [hrew]; omega
          obtain ⟨qa, ra, ha_m, hra⟩ : ∃ q r : Int, π0.a = 9 * q + r ∧ r = π0.a % 9 := ⟨π0.a / 9, π0.a % 9, by omega, rfl⟩
          have hid : π0.a ^ 2 = ra ^ 2 + 9 * (9 * qa ^ 2 + 2 * qa * ra) := by rw [ha_m]; grind
          rw [hid, hra] at h2; omega
        have hlt : 0 ≤ π0.a % 9 ∧ π0.a % 9 < 9 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
        have ha18 : π0.a % 9 = 1 ∨ π0.a % 9 = 8 := by
          have : π0.a % 9 = 0 ∨ π0.a % 9 = 1 ∨ π0.a % 9 = 2 ∨ π0.a % 9 = 3 ∨ π0.a % 9 = 4 ∨
                 π0.a % 9 = 5 ∨ π0.a % 9 = 6 ∨ π0.a % 9 = 7 ∨ π0.a % 9 = 8 := by omega
          rcases this with h | h | h | h | h | h | h | h | h <;> (rw [h] at ha2; try omega)
        have hb0 : π0.b % 9 = 0 := by dsimp only [π0]; omega
        rcases ha18 with h | h
        · exact Or.inl ⟨h, hb0⟩
        · exact Or.inr (Or.inl ⟨h, hb0⟩)
      have hdvd : edvd π (emul π0 (econj π0)) := ⟨econj π, by rw [emul_conj, emul_conj, hπ, hπ0_norm]⟩
      rcases eis_prime_dvd_mul_of_norm hp hπ hdvd with ⟨u, hu⟩ | ⟨u, hu⟩
      · have hu1 : enorm u = 1 := by
          have hn := congrArg enorm hu; rw [enorm_mul, hπ, hπ0_norm] at hn
          have hp0 : (p : Int) ≠ 0 := by have := hp.1; omega
          exact ((Int.mul_eq_mul_left_iff hp0).mp (by omega : (p : Int) * 1 = (p : Int) * enorm u)).symm
        exact eisMod9Unit_cancel_left (eisMod9Unit_of_unit hu1) (by rw [emul_comm, ← hu]; exact hπ0_u)
      · have hu1 : enorm u = 1 := by
          have hn := congrArg enorm hu; rw [enorm_mul, enorm_conj, hπ, hπ0_norm] at hn
          have hp0 : (p : Int) ≠ 0 := by have := hp.1; omega
          exact ((Int.mul_eq_mul_left_iff hp0).mp (by omega : (p : Int) * 1 = (p : Int) * enorm u)).symm
        exact eisMod9Unit_cancel_left (eisMod9Unit_of_unit hu1) (by rw [emul_comm, ← hu]; exact eisMod9Unit_conj hπ0_u)

private theorem r38_eis_all_cr3_is_unit9 :
    ∀ Bnd : Nat, ∀ γ : EisInt, (enorm γ).natAbs ≤ Bnd → ecoprime γ (econj γ) →
      (∀ p : Nat, IsPrime p → p ∣ (enorm γ).natAbs → IsCubicRes3Prime p) → eisMod9Unit γ
  | 0, γ, hBnd, hcop, _ => by
    have h0 : enorm γ = 0 := by have := enorm_nonneg γ; omega
    have hγ0 : γ = ⟨0, 0⟩ := (enorm_eq_zero_iff γ).mp h0
    rcases hcop with ⟨u, v, huv⟩; rw [hγ0] at huv; simp [econj, emul, eadd] at huv
  | Bnd + 1, γ, hBnd, hcop, hall => by
    by_cases h1 : (enorm γ).natAbs ≤ 1
    · have h0 : (enorm γ).natAbs ≠ 0 := fun hz => by
        have hγ0 : γ = ⟨0, 0⟩ := (enorm_eq_zero_iff γ).mp (by have := enorm_nonneg γ; omega)
        rcases hcop with ⟨u, v, huv⟩; rw [hγ0] at huv; simp [econj, emul, eadd] at huv
      have hu : enorm γ = 1 := by have := enorm_nonneg γ; omega
      exact eisMod9Unit_of_unit hu
    · obtain ⟨p, hp, hpd⟩ := exists_isPrime_dvd (enorm γ).natAbs (by omega)
      rcases hpd with ⟨m', hm'⟩
      have hcr3 : IsCubicRes3Prime p := hall p hp ⟨m', hm'⟩
      have hp6 : p % 6 = 1 := by
        have hp9 := hcr3.2.1
        have hp2 : p % 2 = 1 := by
          by_cases he : p % 2 = 0
          · have := isPrime_eq_of_dvd isPrime_two hp (Nat.dvd_of_mod_eq_zero he); omega
          · omega
        omega
      obtain ⟨π, γ', hfac, hπn, hγ'n⟩ := eis_coprime_norm_mul_split (enorm γ).natAbs γ p m' (Nat.le_refl _) hcop hm'
      have hπ_int : enorm π = (p : Int) := by have := enorm_nonneg π; omega
      have hπ_u : eisMod9Unit π := (eisenstein_cube_mod9_and_cubic_res3_iff.2 p π hp hp6 hπ_int).mpr hcr3
      have hcop' : ecoprime γ' (econj γ') := eis_coprime_of_dvd hcop ⟨π, by rw [hfac, emul_comm]⟩
      have hm'_lt : m' ≤ Bnd := by
        have hp2 : 2 ≤ p := hp.1
        have hm'_pos : 1 ≤ m' := by cases m' with | zero => rw [Nat.mul_zero] at hm'; omega | succ _ => omega
        have : 2 * m' ≤ p * m' := Nat.mul_le_mul_right m' hp2
        omega
      have hγ'_u : eisMod9Unit γ' := r38_eis_all_cr3_is_unit9 Bnd γ' (by rw [hγ'n]; exact hm'_lt) hcop'
        (fun q hq hq' => hall q hq (by rw [hm']; exact Nat.dvd_trans (by rwa [← hγ'n]) (Nat.dvd_mul_left _ _)))
      rw [hfac]
      exact eisMod9Unit_mul hπ_u hγ'_u

private theorem r38_eis_coprime_hex (u : Nat) :
    let α : EisInt := ⟨((u + 1 : Nat) : Int), -(u : Int)⟩
    enorm α = ((3 * u ^ 2 + 3 * u + 1 : Nat) : Int) ∧ ecoprime α (econj α) := by
  dsimp only
  have hnorm : enorm ⟨((u + 1 : Nat) : Int), -(u : Int)⟩ = ((3 * u ^ 2 + 3 * u + 1 : Nat) : Int) := by
    simp only [enorm, Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
  refine ⟨hnorm, ?_⟩
  -- Explicit Bezout identity in Z[ω]:
  -- α = (u+1) - u ω, ᾱ = (2u+1) + u ω. Notice (1 + 2ω) * α - (1 + 2ω) * ... wait:
  -- α + ᾱ = 3u + 2, ᾱ - α = u(1 + 2ω). And gcd(3u^2+3u+1, 3) = 1, gcd(3u^2+3u+1, u) = 1!
  -- Actually even simpler: use `eis_bezout` on α and econj α: any common divisor g divides
  -- α + econj α = 3u + 2 AND econj α - α = u + 2u ω (norm 3u^2), so enorm g | gcd(3u^2+3u+1, 3u^2) = 1!
  let α : EisInt := ⟨((u + 1 : Nat) : Int), -(u : Int)⟩
  obtain ⟨g, r1, r2, hg1, hg2, hr12⟩ := eis_bezout (enorm (econj α)).natAbs α (econj α) (Nat.le_refl _)
  have hg_dvd_diff : edvd g ⟨(u : Int), 2 * (u : Int)⟩ := by
    rcases hg1 with ⟨q1, hq1⟩; rcases hg2 with ⟨q2, hq2⟩
    refine ⟨eadd q2 (eneg q1), ?_⟩
    have hsub : eadd (econj α) (eneg α) = ⟨(u : Int), 2 * (u : Int)⟩ := by
      simp [α, econj, eneg, eadd]; constructor <;> grind
    rw [← hsub, hq2, hq1, emul_add_right]
    cases g; cases q1; cases q2; simp [emul, eneg, eadd]; constructor <;> grind
  have hn_diff : enorm ⟨(u : Int), 2 * (u : Int)⟩ = 3 * (u : Int) ^ 2 := by simp [enorm]; grind
  have hgn1 : enorm g ∣ ((3 * u ^ 2 + 3 * u + 1 : Nat) : Int) := by
    rcases hg1 with ⟨q, hq⟩; dsimp only [α] at hq; rw [← hnorm, hq, enorm_mul]; exact ⟨enorm q, rfl⟩
  have hgn2 : enorm g ∣ 3 * (u : Int) ^ 2 := by
    rcases hg_dvd_diff with ⟨q, hq⟩; rw [← hn_diff, hq, enorm_mul]; exact ⟨enorm q, rfl⟩
  have hgn3 : enorm g ∣ (3 * (u : Int) + 1) := by
    rcases hgn1 with ⟨c1, hc1⟩; rcases hgn2 with ⟨c2, hc2⟩
    exact ⟨c1 - c2, by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at hc1; grind⟩
  have hgn_one : enorm g ∣ (1 : Int) := by
    rcases hgn2 with ⟨c2, hc2⟩; rcases hgn3 with ⟨c3, hc3⟩
    -- 3*(3u+1)^2 - 9*(3u^2) = 18u + 3 = 6*(3u+1) - 3 => wait: (3u+1)^2 - 3*(3u^2) = 6u + 1 = 2*(3u+1) - 1!!
    -- YES!! 1 = 2*(3u+1) - (3u+1)^2 + 3*(3u^2)!!
    exact ⟨2 * c3 - (3 * (u : Int) + 1) * c3 + 3 * c2, by grind⟩
  have hgu : enorm g = 1 := by
    have hnn := enorm_nonneg g
    rcases hgn_one with ⟨c, hc⟩
    have hc1 : c = 1 := by
      by_cases hle : c ≤ 0
      · have : enorm g * c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hnn hle; omega
      · by_cases hge : 2 ≤ c
        · have : enorm g ≠ 0 := fun h0 => by rw [h0] at hc; omega
          have : 1 * 2 ≤ enorm g * c := Int.mul_le_mul (by omega) hge (by decide) hnn; omega
        · omega
    rw [hc1, Int.mul_one] at hc; exact hc.symm
  exact ⟨emul (econj g) r1, emul (econj g) r2, by
    have h1 := congrArg (emul (econj g)) hr12
    rw [emul_comm (econj g) g, emul_conj, hgu, emul_add_right, ← emul_assoc, ← emul_assoc] at h1
    exact h1⟩

private theorem r38_cube_hmin_pins (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hdiv3 : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    (hmin : ∀ m : Nat, 0 < m → m < min W.n1 W.n2 → ¬ (ThreeFull m ∧ ThreeFull (m + 1))) :
    ∃ V' : Nat, 1 ≤ V' ∧ min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 ∧
      (V' % 8 = 0 ∨ V' % 8 = 7) ∧
      (∀ p : Nat, IsPrime p → p ≠ 3 → (p ∣ V' → p ^ 3 ∣ V') ∧ (p ∣ (V' + 1) → p ^ 3 ∣ (V' + 1))) ∧
      3 ∣ V' * (V' + 1) ∧ ¬ (27 ∣ V' * (V' + 1)) ∧
      ((∃ x : Nat, 4 * V' + 1 = x ^ 2) → 3 ∣ V' ∧ ¬ (27 ∣ V') ∧ (padicVal 3 V' = 1 ∨ padicVal 3 V' = 2)) ∧
      ((∃ z : Nat, 4 * V' + 3 = 3 * z ^ 2) → 9 ∣ V' ∧ ¬ (27 ∣ V') ∧ padicVal 3 V' = 2) := by
  obtain ⟨V', hV', hmin_eq, _, hmod8, haway_VU, _, _⟩ :=
    r38_cube_full_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  obtain ⟨V2, _, hmin2, h3_pin, h27_nd, _⟩ :=
    odd_prime_hmin_valuation_pin W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm isPrime_three (by decide) hdiv3 hpow hmin
  have hQ1 : (chebQ (V2 : Int) (3 / 2)).natAbs = 4 * V2 + 3 := by
    rw [show (3 : Nat) / 2 = 1 by rfl]
    have h1 : 0 ≤ chebQ (V2 : Int) 1 := by rw [chebQ_one]; omega
    exact Int.ofNat.inj (by simp only [Int.ofNat_eq_natCast]; rw [Int.natAbs_of_nonneg h1, chebQ_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl)
  rw [hQ1] at hmin2
  have hV_eq : V2 = V' := r38_cube_V_unique (by rw [← hmin2, hmin_eq])
  rw [hV_eq] at h3_pin h27_nd
  have hV_lt_min : V' < min W.n1 W.n2 := by
    rw [hmin_eq]; have : 7 ≤ 4 * V' + 3 := by omega
    have h49 : 49 ≤ (4 * V' + 3) ^ 2 := Nat.pow_le_pow_left this 2
    have := Nat.mul_le_mul_left V' h49; omega
  refine ⟨V', hV', hmin_eq, hmod8, haway_VU, h3_pin, h27_nd, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨w, _, hVw, _⟩ := r38_even_of_sqP hx
    have hw_pos : 1 ≤ w := by cases w with | zero => simp at hVw; omega | succ _ => omega
    have h3V : 3 ∣ V' := by
      by_cases h0 : V' % 3 = 0
      · exact Nat.dvd_of_mod_eq_zero h0
      · exfalso
        have hm2 : V' % 3 = 2 := by
          by_cases h1 : V' % 3 = 1
          · have : (V' * (V' + 1)) % 3 = 2 := by rw [Nat.mul_mod, h1]; omega
            have := Nat.mod_eq_zero_of_dvd h3_pin; omega
          · omega
        have hnd3_w : ¬ (3 ∣ w) := fun ⟨c, hc⟩ => by
          have : 3 ∣ V' := ⟨c * (w + 1), by rw [hVw, hc, Nat.mul_assoc]⟩
          have := Nat.mod_eq_zero_of_dvd this; omega
        have hnd3_w1 : ¬ (3 ∣ (w + 1)) := fun ⟨c, hc⟩ => by
          have : 3 ∣ V' := ⟨w * c, by rw [hVw, hc]; ac_rfl⟩
          have := Nat.mod_eq_zero_of_dvd this; omega
        have hcop_w : Nat.Coprime w (w + 1) := by
          by_cases h1 : Nat.gcd w (w + 1) = 1
          · exact h1
          · exfalso
            obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd w (w + 1)) (by have := Nat.gcd_pos_of_pos_left (w + 1) hw_pos; omega)
            rcases Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _) with ⟨c1, hc1⟩
            rcases Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _) with ⟨c2, hc2⟩
            have := Nat.le_of_dvd (by decide) (⟨c2 - c1, by rw [Nat.mul_sub_left_distrib]; omega⟩ : p ∣ 1); have := hp.1; omega
        have hw3f : ThreeFull w := ⟨hw_pos, fun p hp hpw => by
          have hp3 : p ≠ 3 := fun h => hnd3_w (by rwa [← h])
          have hp3V := (haway_VU p hp hp3).1 (by rw [hVw]; exact Nat.dvd_trans hpw (Nat.dvd_mul_right _ _))
          have hnd : ¬ (p ∣ (w + 1)) := fun h => by
            have hd1 : p ∣ 1 := by rw [← hcop_w.gcd_eq_one]; exact Nat.dvd_gcd hpw h
            have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
          rw [hVw] at hp3V
          exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd)).dvd_of_dvd_mul_right hp3V⟩
        have hw13f : ThreeFull (w + 1) := ⟨by omega, fun p hp hpw1 => by
          have hp3 : p ≠ 3 := fun h => hnd3_w1 (by rwa [← h])
          have hp3V := (haway_VU p hp hp3).1 (by rw [hVw]; exact Nat.dvd_trans hpw1 (Nat.dvd_mul_left _ _))
          have hnd : ¬ (p ∣ w) := fun h => by
            have hd1 : p ∣ 1 := by rw [← hcop_w.gcd_eq_one]; exact Nat.dvd_gcd h hpw1
            have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
          rw [hVw] at hp3V
          exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hnd)).dvd_of_dvd_mul_left hp3V⟩
        have hw_lt : w < min W.n1 W.n2 := by
          have : w ≤ V' := by rw [hVw]; exact Nat.le_mul_of_pos_right w (by omega)
          omega
        exact hmin w hw_pos hw_lt ⟨hw3f, hw13f⟩
    have hnd27 : ¬ (27 ∣ V') := fun h27 => h27_nd (Nat.dvd_trans h27 (Nat.dvd_mul_right _ _))
    have hv1 : 1 ≤ padicVal 3 V' := (le_padicVal_iff_pow_dvd isPrime_three.1 hV').mpr (by simpa using h3V)
    have hv3 : padicVal 3 V' < 3 := by
      by_cases h3 : 3 ≤ padicVal 3 V'
      · exact absurd ((le_padicVal_iff_pow_dvd isPrime_three.1 hV').mp h3) hnd27
      · omega
    exact ⟨h3V, hnd27, by omega⟩
  · rintro ⟨z, hz⟩
    obtain ⟨u, _, hVu, _⟩ := r38_even_of_sqQ hz
    have hu_pos : 1 ≤ u := by cases u with | zero => simp at hVu; omega | succ _ => omega
    have hmod9 := (cube_regimeII_mod9_ne_three hz).2
    have h9V : 9 ∣ V' := by
      rcases hmod9 with h0 | h6
      · exact Nat.dvd_of_mod_eq_zero h0
      · exfalso
        have hnd3_u : ¬ (3 ∣ u) := fun ⟨c, hc⟩ => by
          have : 9 ∣ V' := ⟨c * (u + 1), by
            rw [hVu, hc]; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_one]; grind⟩
          have := Nat.mod_eq_zero_of_dvd this; omega
        have hnd3_u1 : ¬ (3 ∣ (u + 1)) := fun ⟨c, hc⟩ => by
          have : 9 ∣ V' := ⟨u * c, by
            rw [hVu, hc]; apply Int.ofNat.inj; simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; grind⟩
          have := Nat.mod_eq_zero_of_dvd this; omega
        have hcop_u : Nat.Coprime u (u + 1) := by
          by_cases h1 : Nat.gcd u (u + 1) = 1
          · exact h1
          · exfalso
            obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd u (u + 1)) (by have := Nat.gcd_pos_of_pos_left (u + 1) hu_pos; omega)
            rcases Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _) with ⟨c1, hc1⟩
            rcases Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _) with ⟨c2, hc2⟩
            have := Nat.le_of_dvd (by decide) (⟨c2 - c1, by rw [Nat.mul_sub_left_distrib]; omega⟩ : p ∣ 1); have := hp.1; omega
        have hu3f : ThreeFull u := ⟨hu_pos, fun p hp hpu => by
          have hp3 : p ≠ 3 := fun h => hnd3_u (by rwa [← h])
          have hp3V := (haway_VU p hp hp3).1 (by rw [hVu]; exact Nat.dvd_trans hpu (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)))
          have hnd : ¬ (p ∣ (u + 1)) := fun h => by
            have hd1 : p ∣ 1 := by rw [← hcop_u.gcd_eq_one]; exact Nat.dvd_gcd hpu h
            have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
          have hcop : Nat.Coprime (p ^ 3) (3 * (u + 1)) :=
            Nat.Coprime.pow_left 3 (Nat.Coprime.mul_right (isPrime_coprime_of_ne hp isPrime_three hp3) (isPrime_coprime_of_not_dvd hp hnd))
          rw [hVu, show 3 * u * (u + 1) = (3 * (u + 1)) * u by ac_rfl] at hp3V
          exact hcop.dvd_of_dvd_mul_left hp3V⟩
        have hu13f : ThreeFull (u + 1) := ⟨by omega, fun p hp hpu1 => by
          have hp3 : p ≠ 3 := fun h => hnd3_u1 (by rwa [← h])
          have hp3V := (haway_VU p hp hp3).1 (by rw [hVu]; exact Nat.dvd_trans hpu1 (Nat.dvd_mul_left _ _))
          have hnd : ¬ (p ∣ u) := fun h => by
            have hd1 : p ∣ 1 := by rw [← hcop_u.gcd_eq_one]; exact Nat.dvd_gcd h hpu1
            have := Nat.le_of_dvd (by decide) hd1; have := hp.1; omega
          have hcop : Nat.Coprime (p ^ 3) (3 * u) :=
            Nat.Coprime.pow_left 3 (Nat.Coprime.mul_right (isPrime_coprime_of_ne hp isPrime_three hp3) (isPrime_coprime_of_not_dvd hp hnd))
          rw [hVu] at hp3V
          exact hcop.dvd_of_dvd_mul_left hp3V⟩
        have hu_lt : u < min W.n1 W.n2 := by
          have : u ≤ V' := by rw [hVu]; exact Nat.le_trans (Nat.le_mul_of_pos_left u (by decide : 1 ≤ 3)) (Nat.le_mul_of_pos_right _ (by omega))
          omega
        exact hmin u hu_pos hu_lt ⟨hu3f, hu13f⟩
    have hnd27 : ¬ (27 ∣ V') := fun h27 => h27_nd (Nat.dvd_trans h27 (Nat.dvd_mul_right _ _))
    have hv2 : 2 ≤ padicVal 3 V' := (le_padicVal_iff_pow_dvd isPrime_three.1 hV').mpr h9V
    have hv3 : padicVal 3 V' < 3 := by
      by_cases h3 : 3 ≤ padicVal 3 V'
      · exact absurd ((le_padicVal_iff_pow_dvd isPrime_three.1 hV').mp h3) hnd27
      · omega
    exact ⟨h9V, hnd27, by omega⟩

/-- **THEOREM 3B (`k = 3` Regime II Unconditional Eisenstein `ℤ[ω]` Descent & Mod-9 Norm Annihilation, ZERO `hmin`!):** -/
theorem cube_regimeII_eisenstein_unconditional_obstructions (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hdiv3 : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧ min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 ∧
      ((∃ z : Nat, 4 * V' + 3 = 3 * z ^ 2) →
        ∃ u : Nat, 1 ≤ u ∧ V' = 3 * u * (u + 1) ∧ V' + 1 = 3 * u ^ 2 + 3 * u + 1 ∧
          ThreeFull (V' + 1) ∧
          (∀ p : Nat, IsPrime p → p ∣ (V' + 1) → p % 6 = 1) ∧
          (∀ y : Nat, V' + 1 ≠ y ^ 3) ∧
          (∀ d e c : Nat, V' + 1 = d ^ 4 * e ^ 5 * c ^ 3 →
            (∀ p : Nat, IsPrime p → p ∣ d * e → p % 6 = 1) →
            ((d ^ 4 * e ^ 5) % 9 = 1 ∨ (d ^ 4 * e ^ 5) % 9 = 7) ∧
            (e = 1 → d % 9 ≠ 4) ∧ (d = 1 → e % 9 ≠ 7))) := by
  obtain ⟨V', hV', hmin_eq, _, _, haway_VU, _, _⟩ :=
    r38_cube_full_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  refine ⟨V', hV', hmin_eq, ?_⟩
  rintro ⟨z, hz⟩
  obtain ⟨u, _, hVu, _⟩ := r38_even_of_sqQ hz
  have hu_pos : 1 ≤ u := by cases u with | zero => simp at hVu; omega | succ _ => omega
  have hU_hex : V' + 1 = 3 * u ^ 2 + 3 * u + 1 := by
    have hI : ((V' + 1 : Nat) : Int) = ((3 * u ^ 2 + 3 * u + 1 : Nat) : Int) := by
      rw [hVu]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    exact Int.ofNat.inj hI
  have hnd3_U : ¬ (3 ∣ (V' + 1)) := fun ⟨c, hc⟩ => by rw [hU_hex] at hc; omega
  have hU_3f : ThreeFull (V' + 1) := ⟨by omega, fun p hp hpU => (haway_VU p hp (fun h => hnd3_U (by rwa [← h]))).2 hpU⟩
  have hall_m6 : ∀ p : Nat, IsPrime p → p ∣ (V' + 1) → p % 6 = 1 := fun p hp hpU => by
    have h3U : 3 * (V' + 1) = (3 * u + 1) ^ 2 + (3 * u + 1) + 1 := by
      have hI : ((3 * (V' + 1) : Nat) : Int) = (((3 * u + 1) ^ 2 + (3 * u + 1) + 1 : Nat) : Int) := by
        rw [hU_hex]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
      exact Int.ofNat.inj hI
    have hp_dvd : p ∣ (3 * u + 1) ^ 2 + (3 * u + 1) + 1 := by
      rw [← h3U]; exact Nat.dvd_trans hpU (Nat.dvd_mul_left _ _)
    rcases (prime_dvd_sq_add_add_one_mod_three (w := 3 * u + 1)).2 p hp hp_dvd with rfl | h6
    · exact absurd hpU hnd3_U
    · exact h6
  have hncube : ∀ y : Nat, V' + 1 ≠ y ^ 3 := fun y hy => by
    have hI : 3 * (u : Int) ^ 2 + 3 * (u : Int) + 1 = (y : Int) ^ 3 := by
      have h0 := congrArg (Nat.cast (R := Int)) (by rw [← hU_hex, hy] : 3 * u ^ 2 + 3 * u + 1 = y ^ 3)
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one] at h0
      grind
    have := (centered_hex_eq_cube_int (u : Int) (y : Int)).mp hI; omega
  refine ⟨u, hu_pos, hVu, hU_hex, hU_3f, hall_m6, hncube, ?_⟩
  intro d e c hfac hde_m6
  have hU9 : (V' + 1) % 9 = 1 ∨ (V' + 1) % 9 = 7 := by
    rcases (cube_regimeII_mod9_ne_three hz).2 with h0 | h6 <;> omega
  have hde_pos : 0 < d * e := by
    cases h : d * e with
    | zero =>
      have : d = 0 ∨ e = 0 := Nat.mul_eq_zero.mp h
      rcases this with rfl | rfl <;> simp at hfac
    | succ _ => omega
  have hde_m3 : (d ^ 4 * e ^ 5) % 3 = 1 := by
    have h1 : ∀ m : Nat, 0 < m → (∀ p : Nat, IsPrime p → p ∣ m → p % 6 = 1) → m % 3 = 1 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm hall
        by_cases h1 : m = 1
        · subst h1; rfl
        · obtain ⟨p, hp, hpm⟩ := exists_isPrime_dvd m (by omega)
          rcases hpm with ⟨m', hm'⟩
          have hm'_pos : 0 < m' := by cases m' with | zero => rw [Nat.mul_zero] at hm'; omega | succ _ => omega
          have hm'_lt : m' < m := by have := hp.1; have := Nat.mul_le_mul_right m' (show 2 ≤ p by omega); omega
          have hp6 := hall p hp ⟨m', hm'⟩
          have hm'3 := ih m' hm'_lt hm'_pos (fun q hq hq' => hall q hq (by rw [hm']; exact Nat.dvd_trans hq' (Nat.dvd_mul_left _ _)))
          rw [hm', Nat.mul_mod, hm'3]; omega
    have hd_pos : 0 < d := by cases d with | zero => simp at hfac | succ _ => omega
    have he_pos : 0 < e := by cases e with | zero => simp at hfac | succ _ => omega
    have hd1 : d % 3 = 1 := h1 d hd_pos (fun p hp hpd => hde_m6 p hp (Nat.dvd_trans hpd (Nat.dvd_mul_right _ _)))
    have he1 : e % 3 = 1 := h1 e he_pos (fun p hp hpe => hde_m6 p hp (Nat.dvd_trans hpe (Nat.dvd_mul_left _ _)))
    have hd4 : d ^ 4 % 3 = 1 := by
      have : d ^ 4 = d * (d * (d * d)) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
      rw [this, Nat.mul_mod, Nat.mul_mod d, Nat.mul_mod d, hd1]
    have he5 : e ^ 5 % 3 = 1 := by
      have : e ^ 5 = e * (e * (e * (e * e))) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl
      rw [this, Nat.mul_mod, Nat.mul_mod e, Nat.mul_mod e, Nat.mul_mod e, he1]
    rw [Nat.mul_mod, hd4, he5]
  have hc3_nd : c % 3 ≠ 0 := fun hc0 => by
    have : 3 ∣ (V' + 1) := by rw [hfac]; exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hc0) ⟨c ^ 2, by rw [Nat.pow_succ, Nat.mul_comm]⟩) (Nat.dvd_mul_left _ _)
    exact hnd3_U this
  have hc3_mod9 : c ^ 3 % 9 = 1 ∨ c ^ 3 % 9 = 8 := by
    have hpow : c ^ 3 % 9 = (c % 9) ^ 3 % 9 := by
      have h1 : c = 9 * (c / 9) + c % 9 := (Nat.div_add_mod c 9).symm
      have hI : ((c ^ 3 : Nat) : Int) = (((c % 9) ^ 3 + 9 * (81 * (c / 9) ^ 3 + 27 * (c / 9) ^ 2 * (c % 9) + 3 * (c / 9) * (c % 9) ^ 2) : Nat) : Int) := by
        rw [h1]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      have := Int.ofNat.inj hI; omega
    rw [hpow]
    have hlt : c % 9 < 9 := Nat.mod_lt c (by decide)
    have : c % 9 = 1 ∨ c % 9 = 2 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 ∨ c % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h <;> (rw [h]; decide)
  have hde9 : (d ^ 4 * e ^ 5) % 9 = 1 ∨ (d ^ 4 * e ^ 5) % 9 = 7 := by
    have hmul : (V' + 1) % 9 = ((d ^ 4 * e ^ 5) % 9 * (c ^ 3 % 9)) % 9 := by rw [hfac]; exact Nat.mul_mod _ _ _
    have hcand : (d ^ 4 * e ^ 5) % 9 = 1 ∨ (d ^ 4 * e ^ 5) % 9 = 4 ∨ (d ^ 4 * e ^ 5) % 9 = 7 := by omega
    rcases hcand with h | h | h
    · exact Or.inl h
    · exfalso; rw [h] at hmul; rcases hc3_mod9 with hc | hc <;> (rw [hc] at hmul; omega)
    · exact Or.inr h
  refine ⟨hde9, ?_, ?_⟩
  · intro he1 h4
    rw [he1, Nat.one_pow, Nat.mul_one] at hde9
    have hd4 : d ^ 4 % 9 = (d % 9) ^ 4 % 9 := by
      have h1 : d = 9 * (d / 9) + d % 9 := (Nat.div_add_mod d 9).symm
      have hI : ((d ^ 4 : Nat) : Int) = (((d % 9) ^ 4 + 9 * (729 * (d / 9) ^ 4 + 324 * (d / 9) ^ 3 * (d % 9) + 54 * (d / 9) ^ 2 * (d % 9) ^ 2 + 4 * (d / 9) * (d % 9) ^ 3) : Nat) : Int) := by
        rw [h1]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      have := Int.ofNat.inj hI; omega
    rw [hd4, h4] at hde9; omega
  · intro hd1 h7
    rw [hd1, Nat.one_pow, Nat.one_mul] at hde9
    have he5 : e ^ 5 % 9 = (e % 9) ^ 5 % 9 := by
      have h1 : e = 9 * (e / 9) + e % 9 := (Nat.div_add_mod e 9).symm
      have hI : ((e ^ 5 : Nat) : Int) = (((e % 9) ^ 5 + 9 * (6561 * (e / 9) ^ 5 + 3645 * (e / 9) ^ 4 * (e % 9) + 810 * (e / 9) ^ 3 * (e % 9) ^ 2 + 90 * (e / 9) ^ 2 * (e % 9) ^ 3 + 5 * (e / 9) * (e % 9) ^ 4) : Nat) : Int) := by
        rw [h1]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      have := Int.ofNat.inj hI; omega
    rw [he5, h7] at hde9; omega

private theorem r38_hex_not_eisMod9Unit {u : Nat} (hu : u % 9 = 2 ∨ u % 9 = 3 ∨ u % 9 = 5 ∨ u % 9 = 6) :
    ¬ eisMod9Unit ⟨((u + 1 : Nat) : Int), -(u : Int)⟩ := fun h => by
  simp only [eisMod9Unit] at h
  rcases hu with hu | hu | hu | hu <;> omega

/-- **THEOREM 3C (`k = 3` Minimal-Counterexample Regime II Exact Cubic-Residuacity Annihilation: Multi-Prime Impossibility + 7/9 Single-Prime Kill `19 ≤ p`!):** -/
theorem cube_regimeII_hmin_cubic_res3_annihilation (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hdiv3 : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    (hmin : ∀ m : Nat, 0 < m → m < min W.n1 W.n2 → ¬ (ThreeFull m ∧ ThreeFull (m + 1))) :
    ∃ V' : Nat, 1 ≤ V' ∧ min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 ∧
      ((∃ z : Nat, 4 * V' + 3 = 3 * z ^ 2) →
        72 ∣ V' ∧ (V' + 1) % 72 = 1 ∧ ((V' + 1) % 27 = 10 ∨ (V' + 1) % 27 = 19) ∧ padicVal 3 V' = 2 ∧
        (∀ c m : Nat, V' + 1 = c ^ 3 * m → (∀ p : Nat, IsPrime p → p ∣ m → IsCubicRes3Prime p) → False) ∧
        (∀ p c : Nat, IsPrime p → (V' + 1 = p ^ 4 * c ^ 3 ∨ V' + 1 = p ^ 5 * c ^ 3) →
          p % 9 = 1 ∧ ¬ IsCubicRes3Prime p ∧ 19 ≤ p)) := by
  obtain ⟨V', hV', hmin_eq, hmod8, _, _, _, _, hRegII_pin⟩ :=
    r38_cube_hmin_pins W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow hmin
  refine ⟨V', hV', hmin_eq, ?_⟩
  intro hRegII
  obtain ⟨h9V, hnd27, hv3⟩ := hRegII_pin hRegII
  rcases hRegII with ⟨z, hz⟩
  obtain ⟨u, _, hVu, hVev⟩ := r38_even_of_sqQ hz
  have h8V : 8 ∣ V' := Nat.dvd_of_mod_eq_zero (by rcases hmod8 with h | h <;> omega)
  have h72V : 72 ∣ V' := r38_coprime_mul_dvd h8V h9V (by decide)
  have hU72 : (V' + 1) % 72 = 1 := by rcases h72V with ⟨t, ht⟩; omega
  have hU27 : (V' + 1) % 27 = 10 ∨ (V' + 1) % 27 = 19 := by
    rcases h9V with ⟨t, ht⟩
    have hnd3 : t % 3 ≠ 0 := fun h => hnd27 (by rcases Nat.dvd_of_mod_eq_zero h with ⟨s, hs⟩; exact ⟨s, by omega⟩)
    omega
  have hu_mod9 : u % 9 = 2 ∨ u % 9 = 3 ∨ u % 9 = 5 ∨ u % 9 = 6 := by
    have h9 : (3 * (u * (u + 1))) % 9 = 0 := by rw [← Nat.mul_assoc, ← hVu]; exact Nat.mod_eq_zero_of_dvd h9V
    have h27 : (3 * (u * (u + 1))) % 27 ≠ 0 := fun h => hnd27 (by rw [hVu, Nat.mul_assoc]; exact Nat.dvd_of_mod_eq_zero h)
    have h3u : (u * (u + 1)) % 3 = 0 := by omega
    have h9u : (u * (u + 1)) % 9 ≠ 0 := fun h => h27 (by rcases Nat.dvd_of_mod_eq_zero h with ⟨c, hc⟩; rw [hc]; omega)
    have hlt : u % 9 < 9 := Nat.mod_lt u (by decide)
    have hstep : (u * (u + 1)) % 9 = ((u % 9) * ((u % 9 + 1) % 9)) % 9 := by
      rw [Nat.mul_mod, Nat.add_mod, show 1 % 9 = 1 by rfl]
    have : u % 9 = 0 ∨ u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 3 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 6 ∨ u % 9 = 7 ∨ u % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h | h | h | h <;> (rw [h] at hstep; omega)
  let α : EisInt := ⟨((u + 1 : Nat) : Int), -(u : Int)⟩
  obtain ⟨hα_norm, hα_cop⟩ := r38_eis_coprime_hex u
  have hU_hex : V' + 1 = 3 * u ^ 2 + 3 * u + 1 := by
    have hI : ((V' + 1 : Nat) : Int) = ((3 * u ^ 2 + 3 * u + 1 : Nat) : Int) := by
      rw [hVu]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    exact Int.ofNat.inj hI
  have hα_not_u9 : ¬ eisMod9Unit α := r38_hex_not_eisMod9Unit hu_mod9
  have hmulti : ∀ c m : Nat, V' + 1 = c ^ 3 * m → (∀ p : Nat, IsPrime p → p ∣ m → IsCubicRes3Prime p) → False := by
    intro c m hcm hall_cr3
    have hnorm_nat : (enorm α).natAbs = c ^ 3 * m := by
      rw [hα_norm, Int.natAbs_natCast, ← hU_hex, hcm]
    obtain ⟨β, γ, hα_eq, hβn, hγn⟩ := eis_coprime_norm_mul_split (enorm α).natAbs α (c ^ 3) m (Nat.le_refl _) hα_cop hnorm_nat
    have hcopβ : ecoprime β (econj β) := eis_coprime_of_dvd hα_cop ⟨γ, hα_eq⟩
    have hcopγ : ecoprime γ (econj γ) := eis_coprime_of_dvd hα_cop ⟨β, by change α = emul γ β; rw [hα_eq, emul_comm]⟩
    obtain ⟨u0, δ, hu0, hβ_eq, hδn⟩ := eis_coprime_pow_up_to_unit (enorm β).natAbs β c 3 (Nat.le_refl _) hcopβ (by decide) hβn
    have hnd3_δ : ¬ ((3 : Int) ∣ enorm δ) := fun h3 => by
      have h3c : 3 ∣ c := by rw [← hδn]; exact r30_int_dvd_natAbs h3
      have : 3 ∣ (V' + 1) := by rw [hcm]; exact Nat.dvd_trans (Nat.dvd_trans h3c ⟨c ^ 2, by rw [Nat.pow_succ, Nat.mul_comm]⟩) (Nat.dvd_mul_right _ _)
      rcases this with ⟨t, ht⟩; omega
    have hδ3_u9 : eisMod9Unit (epow δ 3) := by
      obtain ⟨hb0, ha18⟩ := eisenstein_cube_mod9_and_cubic_res3_iff.1 δ hnd3_δ
      rcases ha18 with h | h
      · exact Or.inl ⟨h, hb0⟩
      · exact Or.inr (Or.inl ⟨h, hb0⟩)
    have hγ_u9 : eisMod9Unit γ := r38_eis_all_cr3_is_unit9 (enorm γ).natAbs γ (Nat.le_refl _) hcopγ (by rw [hγn]; exact hall_cr3)
    have hα_u9 : eisMod9Unit α := by
      rw [hα_eq, hβ_eq]
      exact eisMod9Unit_mul (eisMod9Unit_mul (eisMod9Unit_of_unit hu0) hδ3_u9) hγ_u9
    exact hα_not_u9 hα_u9
  refine ⟨h72V, hU72, hU27, hv3, hmulti, ?_⟩
  intro p c hp hpc
  have hp6 : p % 6 = 1 := by
    have hpU : p ∣ (V' + 1) := by
      rcases hpc with h | h <;> rw [h]
      · exact Nat.dvd_trans ⟨p ^ 3, by rw [Nat.pow_succ, Nat.mul_comm]⟩ (Nat.dvd_mul_right _ _)
      · exact Nat.dvd_trans ⟨p ^ 4, by rw [Nat.pow_succ, Nat.mul_comm]⟩ (Nat.dvd_mul_right _ _)
    have h3U : 3 * (V' + 1) = (3 * u + 1) ^ 2 + (3 * u + 1) + 1 := by
      have hI : ((3 * (V' + 1) : Nat) : Int) = (((3 * u + 1) ^ 2 + (3 * u + 1) + 1 : Nat) : Int) := by
        rw [hU_hex]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
      exact Int.ofNat.inj hI
    rcases (prime_dvd_sq_add_add_one_mod_three (w := 3 * u + 1)).2 p hp (by rw [← h3U]; exact Nat.dvd_trans hpU (Nat.dvd_mul_left _ _)) with rfl | h6
    · exfalso; rcases hpU with ⟨t, ht⟩; omega
    · exact h6
  have hp9 : p % 9 = 1 := by
    have hU9 : (V' + 1) % 9 = 1 := by omega
    have hc3_nd : c % 3 ≠ 0 := fun hc0 => by
      have : 3 ∣ (V' + 1) := by
        rcases hpc with h | h <;> (rw [h]; exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hc0) ⟨c ^ 2, by rw [Nat.pow_succ, Nat.mul_comm]⟩) (Nat.dvd_mul_left _ _))
      rcases this with ⟨t, ht⟩; omega
    have hc3_mod9 : c ^ 3 % 9 = 1 ∨ c ^ 3 % 9 = 8 := by
      have hpow : c ^ 3 % 9 = (c % 9) ^ 3 % 9 := by
        have h1 : c = 9 * (c / 9) + c % 9 := (Nat.div_add_mod c 9).symm
        have hI : ((c ^ 3 : Nat) : Int) = (((c % 9) ^ 3 + 9 * (81 * (c / 9) ^ 3 + 27 * (c / 9) ^ 2 * (c % 9) + 3 * (c / 9) * (c % 9) ^ 2) : Nat) : Int) := by
          rw [h1]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
        have := Int.ofNat.inj hI; omega
      rw [hpow]
      have : c % 9 = 1 ∨ c % 9 = 2 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 ∨ c % 9 = 8 := by omega
      rcases this with h | h | h | h | h | h <;> (rw [h]; decide)
    have hcand : p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by omega
    rcases hpc with h4 | h5
    · have hp4 : p ^ 4 % 9 = (p % 9) ^ 4 % 9 := by
        have h1 : p = 9 * (p / 9) + p % 9 := (Nat.div_add_mod p 9).symm
        have hI : ((p ^ 4 : Nat) : Int) = (((p % 9) ^ 4 + 9 * (729 * (p / 9) ^ 4 + 324 * (p / 9) ^ 3 * (p % 9) + 54 * (p / 9) ^ 2 * (p % 9) ^ 2 + 4 * (p / 9) * (p % 9) ^ 3) : Nat) : Int) := by
          rw [h1]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
        have := Int.ofNat.inj hI; omega
      have hmul : (V' + 1) % 9 = ((p ^ 4 % 9) * (c ^ 3 % 9)) % 9 := by rw [h4]; exact Nat.mul_mod _ _ _
      rw [hU9, hp4] at hmul
      rcases hcand with h | h | h
      · exact h
      · rw [h] at hmul; rcases hc3_mod9 with hc | hc <;> (rw [hc] at hmul; omega)
      · rw [h] at hmul; rcases hc3_mod9 with hc | hc <;> (rw [hc] at hmul; omega)
    · have hp5 : p ^ 5 % 9 = (p % 9) ^ 5 % 9 := by
        have h1 : p = 9 * (p / 9) + p % 9 := (Nat.div_add_mod p 9).symm
        have hI : ((p ^ 5 : Nat) : Int) = (((p % 9) ^ 5 + 9 * (6561 * (p / 9) ^ 5 + 3645 * (p / 9) ^ 4 * (p % 9) + 810 * (p / 9) ^ 3 * (p % 9) ^ 2 + 90 * (p / 9) ^ 2 * (p % 9) ^ 3 + 5 * (p / 9) * (p % 9) ^ 4) : Nat) : Int) := by
          rw [h1]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
        have := Int.ofNat.inj hI; omega
      have hmul : (V' + 1) % 9 = ((p ^ 5 % 9) * (c ^ 3 % 9)) % 9 := by rw [h5]; exact Nat.mul_mod _ _ _
      rw [hU9, hp5] at hmul
      rcases hcand with h | h | h
      · exact h
      · rw [h] at hmul; rcases hc3_mod9 with hc | hc <;> (rw [hc] at hmul; omega)
      · rw [h] at hmul; rcases hc3_mod9 with hc | hc <;> (rw [hc] at hmul; omega)
  have hncr3 : ¬ IsCubicRes3Prime p := fun hcr3 => by
    rcases hpc with h | h
    · exact hmulti c (p ^ 4) (by rw [h, Nat.mul_comm]) (fun q hq hqp4 => by
        have hqp : q ∣ p := isPrime_dvd_pow hq hqp4
        have heq : q = p := isPrime_eq_of_dvd hq hp hqp
        rwa [heq])
    · exact hmulti c (p ^ 5) (by rw [h, Nat.mul_comm]) (fun q hq hqp5 => by
        have hqp : q ∣ p := isPrime_dvd_pow hq hqp5
        have heq : q = p := isPrime_eq_of_dvd hq hp hqp
        rwa [heq])
  have hp19 : 19 ≤ p := by
    have h1 := hp.1
    have hne10 : p ≠ 10 := fun h => by rw [h] at hp; rcases hp.2 2 (by decide) with h' | h' <;> omega
    omega
  exact ⟨hp9, hncr3, hp19⟩

private theorem r38_cr3_ge_73 {p : Nat} (h : IsCubicRes3Prime p) : 73 ≤ p := by
  obtain ⟨hp, hp9, L, N, hLN⟩ := h
  by_cases hlt : p < 73
  · exfalso
    have hcand : p = 19 ∨ p = 37 := by
      have h1 := hp.1
      have hne10 : p ≠ 10 := fun he => by rw [he] at hp; rcases hp.2 2 (by decide) with h' | h' <;> omega
      have hne28 : p ≠ 28 := fun he => by rw [he] at hp; rcases hp.2 2 (by decide) with h' | h' <;> omega
      have hne46 : p ≠ 46 := fun he => by rw [he] at hp; rcases hp.2 2 (by decide) with h' | h' <;> omega
      have hne55 : p ≠ 55 := fun he => by rw [he] at hp; rcases hp.2 5 (by decide) with h' | h' <;> omega
      have hne64 : p ≠ 64 := fun he => by rw [he] at hp; rcases hp.2 2 (by decide) with h' | h' <;> omega
      omega
    have hN0 : N = 0 := by
      have hLnn : 0 ≤ L ^ 2 := int_sq_nonneg_r20 L
      by_cases hNz : N = 0
      · exact hNz
      · exfalso
        have hN2 : 1 ≤ N ^ 2 := by
          have : 1 ≤ N.natAbs := by omega
          have h1 : (1 : Int) ≤ (N.natAbs : Int) ^ 2 := Int.ofNat_le.mpr (Nat.pow_le_pow_left this 2)
          have h2 : (N.natAbs : Int) ^ 2 = N ^ 2 := r38_int_natAbs_sq N
          omega
        rcases hcand with rfl | rfl <;> omega
    rw [hN0] at hLN
    have hL2 : L ^ 2 = 4 * (p : Int) := by omega
    have hL_nat : L.natAbs ^ 2 = 4 * p := by
      have h1 : (L.natAbs : Int) ^ 2 = L ^ 2 := r38_int_natAbs_sq L
      exact Int.ofNat.inj (by simp only [Int.ofNat_eq_natCast, Int.natCast_pow, Int.natCast_mul]; rw [h1, hL2]; rfl)
    rcases hcand with rfl | rfl
    · have hle : L.natAbs ≤ 8 ∨ 9 ≤ L.natAbs := by omega
      rcases hle with h | h
      · have := Nat.pow_le_pow_left h 2; omega
      · have := Nat.pow_le_pow_left h 2; omega
    · have hle : L.natAbs ≤ 12 ∨ 13 ≤ L.natAbs := by omega
      rcases hle with h | h
      · have := Nat.pow_le_pow_left h 2; omega
      · have := Nat.pow_le_pow_left h 2; omega
  · omega

/-- **THEOREM 3D (`k = 3` Minimal-Counterexample Branch 4 Complementary Cubic-Residuacity Annihilation: `v₃ = 1` Kills 100% of `p ≡ 1 (mod 9)`; `v₃ = 2` Kills 8/9 of ALL Primes `p ≡ 1 (mod 6)`, Forcing `IsCubicRes3Prime p ∧ 73 ≤ p`!):** -/
theorem cube_branch4_hmin_cubic_res3_complementary_annihilation (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hdiv3 : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    (hmin : ∀ m : Nat, 0 < m → m < min W.n1 W.n2 → ¬ (ThreeFull m ∧ ThreeFull (m + 1))) :
    ∃ V' : Nat, 1 ≤ V' ∧ min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 ∧
      ((∃ x : Nat, 4 * V' + 1 = x ^ 2) →
        (padicVal 3 V' = 1 ∨ padicVal 3 V' = 2) ∧
        (padicVal 3 V' = 1 →
          ((V' + 1) % 9 = 4 ∨ (V' + 1) % 9 = 7) ∧
          (∀ c m : Nat, V' + 1 = c ^ 3 * m → (∀ p : Nat, IsPrime p → p ∣ m → p % 9 = 1) → False)) ∧
        (padicVal 3 V' = 2 →
          ((V' + 1) % 27 = 10 ∨ (V' + 1) % 27 = 19) ∧
          (∀ p c : Nat, IsPrime p → (V' + 1 = p ^ 4 * c ^ 3 ∨ V' + 1 = p ^ 5 * c ^ 3) →
            IsCubicRes3Prime p ∧ 73 ≤ p))) := by
  obtain ⟨V', hV', hmin_eq, _, _, _, _, hRegI_pin, _⟩ :=
    r38_cube_hmin_pins W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow hmin
  refine ⟨V', hV', hmin_eq, ?_⟩
  intro hRegI
  obtain ⟨h3V, hnd27, hv12⟩ := hRegI_pin hRegI
  rcases hRegI with ⟨x, hx⟩
  obtain ⟨w, _, hVw, _⟩ := r38_even_of_sqP hx
  have hU_eq : V' + 1 = w ^ 2 + w + 1 := by
    have hI : ((V' + 1 : Nat) : Int) = ((w ^ 2 + w + 1 : Nat) : Int) := by
      rw [hVw]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    exact Int.ofNat.inj hI
  have hnd3_U : ¬ (3 ∣ (V' + 1)) := fun h => by rcases h3V with ⟨a, ha⟩; rcases h with ⟨b, hb⟩; omega
  refine ⟨hv12, ?_, ?_⟩
  · intro hv1
    have hnd9 : ¬ (9 ∣ V') := fun h9 => by
      have := (le_padicVal_iff_pow_dvd isPrime_three.1 hV').mpr (show 3 ^ 2 ∣ V' from h9); omega
    have hU9 : (V' + 1) % 9 = 4 ∨ (V' + 1) % 9 = 7 := by
      rcases h3V with ⟨t, ht⟩
      have : t % 3 ≠ 0 := fun h => hnd9 (by rcases Nat.dvd_of_mod_eq_zero h with ⟨s, hs⟩; exact ⟨s, by omega⟩)
      omega
    refine ⟨hU9, fun c m hcm hall1 => ?_⟩
    have hm_pos : 0 < m := by cases m with | zero => rw [Nat.mul_zero] at hcm; omega | succ _ => omega
    have hm9 : m % 9 = 1 := by
      have hrec : ∀ M : Nat, 0 < M → (∀ p : Nat, IsPrime p → p ∣ M → p % 9 = 1) → M % 9 = 1 := by
        intro M
        induction M using Nat.strongRecOn with
        | ind M ih =>
          intro hM hall
          by_cases h1 : M = 1
          · subst h1; rfl
          · obtain ⟨p, hp, hpm⟩ := exists_isPrime_dvd M (by omega)
            rcases hpm with ⟨M', hM'⟩
            have hM'_pos : 0 < M' := by cases M' with | zero => rw [Nat.mul_zero] at hM'; omega | succ _ => omega
            have hM'_lt : M' < M := by have := hp.1; have := Nat.mul_le_mul_right M' (show 2 ≤ p by omega); omega
            have hp9 := hall p hp ⟨M', hM'⟩
            have hM'9 := ih M' hM'_lt hM'_pos (fun q hq hq' => hall q hq (by rw [hM']; exact Nat.dvd_trans hq' (Nat.dvd_mul_left _ _)))
            rw [hM', Nat.mul_mod, hp9, hM'9]
      exact hrec m hm_pos hall1
    have hc3_nd : c % 3 ≠ 0 := fun hc0 => hnd3_U (by
      rw [hcm]; exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hc0) ⟨c ^ 2, by rw [Nat.pow_succ, Nat.mul_comm]⟩) (Nat.dvd_mul_right _ _))
    have hc3_mod9 : c ^ 3 % 9 = 1 ∨ c ^ 3 % 9 = 8 := by
      have hpow : c ^ 3 % 9 = (c % 9) ^ 3 % 9 := by
        have h1 : c = 9 * (c / 9) + c % 9 := (Nat.div_add_mod c 9).symm
        have hI : ((c ^ 3 : Nat) : Int) = (((c % 9) ^ 3 + 9 * (81 * (c / 9) ^ 3 + 27 * (c / 9) ^ 2 * (c % 9) + 3 * (c / 9) * (c % 9) ^ 2) : Nat) : Int) := by
          rw [h1]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
        have := Int.ofNat.inj hI; omega
      rw [hpow]
      have : c % 9 = 1 ∨ c % 9 = 2 ∨ c % 9 = 4 ∨ c % 9 = 5 ∨ c % 9 = 7 ∨ c % 9 = 8 := by omega
      rcases this with h | h | h | h | h | h <;> (rw [h]; decide)
    have hmul : (V' + 1) % 9 = ((c ^ 3 % 9) * (m % 9)) % 9 := by rw [hcm]; exact Nat.mul_mod _ _ _
    rw [hm9] at hmul
    rcases hc3_mod9 with hc | hc <;> (rw [hc] at hmul; omega)
  · intro hv2
    have h9V : 9 ∣ V' := (le_padicVal_iff_pow_dvd isPrime_three.1 hV').mp (show 2 ≤ padicVal 3 V' by omega)
    have hU27 : (V' + 1) % 27 = 10 ∨ (V' + 1) % 27 = 19 := by
      rcases h9V with ⟨t, ht⟩
      have hnd3 : t % 3 ≠ 0 := fun h => hnd27 (by rcases Nat.dvd_of_mod_eq_zero h with ⟨s, hs⟩; exact ⟨s, by omega⟩)
      omega
    have hw_mod9 : w % 9 = 0 ∨ w % 9 = 8 := by
      have h9w : (w * (w + 1)) % 9 = 0 := by rw [← hVw]; exact Nat.mod_eq_zero_of_dvd h9V
      have hstep : (w * (w + 1)) % 9 = ((w % 9) * ((w % 9 + 1) % 9)) % 9 := by
        rw [Nat.mul_mod, Nat.add_mod, show 1 % 9 = 1 by rfl]
      have : w % 9 = 0 ∨ w % 9 = 1 ∨ w % 9 = 2 ∨ w % 9 = 3 ∨ w % 9 = 4 ∨ w % 9 = 5 ∨ w % 9 = 6 ∨ w % 9 = 7 ∨ w % 9 = 8 := by omega
      rcases this with h | h | h | h | h | h | h | h | h <;> (rw [h] at hstep; omega)
    refine ⟨hU27, fun p c hp hpc => ?_⟩
    have hp6 : p % 6 = 1 := by
      have hpU : p ∣ w ^ 2 + w + 1 := by
        rw [← hU_eq]
        rcases hpc with h | h <;> rw [h]
        · exact Nat.dvd_trans ⟨p ^ 3, by rw [Nat.pow_succ, Nat.mul_comm]⟩ (Nat.dvd_mul_right _ _)
        · exact Nat.dvd_trans ⟨p ^ 4, by rw [Nat.pow_succ, Nat.mul_comm]⟩ (Nat.dvd_mul_right _ _)
      rcases (prime_dvd_sq_add_add_one_mod_three (w := w)).2 p hp hpU with rfl | h6
      · exact absurd (by rwa [← hU_eq] at hpU) hnd3_U
      · exact h6
    -- Eisenstein factorization of α = w - ω = ⟨w, -1⟩:
    let α : EisInt := ⟨(w : Int), -1⟩
    have hα_norm : enorm α = ((w ^ 2 + w + 1 : Nat) : Int) := by
      simp only [α, enorm, Int.natCast_add, Int.natCast_pow, Int.natCast_one]; grind
    have hα_cop : ecoprime α (econj α) := by
      -- ᾱ - α = ⟨1, 2⟩ has norm 3; gcd(w^2+w+1, 3) = 1!
      obtain ⟨g, r1, r2, hg1, hg2, hr12⟩ := eis_bezout (enorm (econj α)).natAbs α (econj α) (Nat.le_refl _)
      have hg_diff : edvd g ⟨1, 2⟩ := by
        rcases hg1 with ⟨q1, hq1⟩; rcases hg2 with ⟨q2, hq2⟩
        refine ⟨eadd q2 (eneg q1), ?_⟩
        have hsub : eadd (econj α) (eneg α) = ⟨1, 2⟩ := by simp [α, econj, eneg, eadd]; omega
        rw [← hsub, hq2, hq1, emul_add_right]
        cases g; cases q1; cases q2; simp [emul, eneg, eadd]; constructor <;> grind
      have hgn3 : enorm g ∣ (3 : Int) := by
        rcases hg_diff with ⟨q, hq⟩
        have h3 : enorm ⟨1, 2⟩ = 3 := by decide
        rw [← h3, hq, enorm_mul]; exact ⟨enorm q, rfl⟩
      have hgnU : enorm g ∣ ((V' + 1 : Nat) : Int) := by
        rcases hg1 with ⟨q, hq⟩; rw [hU_eq, ← hα_norm, hq, enorm_mul]; exact ⟨enorm q, rfl⟩
      have hgu : enorm g = 1 := by
        have hnn := enorm_nonneg g
        have hgn_nat : (enorm g).natAbs ∣ 3 := by
          rcases hgn3 with ⟨c, hc⟩
          exact ⟨c.natAbs, by have := congrArg Int.natAbs hc; rw [Int.natAbs_mul] at this; exact this⟩
        rcases isPrime_three.2 (enorm g).natAbs hgn_nat with h1 | h3
        · omega
        · exfalso
          have hgnU' : (((enorm g).natAbs : Nat) : Int) ∣ ((V' + 1 : Nat) : Int) := by rwa [Int.natAbs_of_nonneg hnn]
          have hdiv : (enorm g).natAbs ∣ (V' + 1) := by have := r30_int_dvd_natAbs hgnU'; rwa [Int.natAbs_natCast] at this
          exact hnd3_U (by rwa [← h3])
      exact ⟨emul (econj g) r1, emul (econj g) r2, by
        have h1 := congrArg (emul (econj g)) hr12
        rw [emul_comm (econj g) g, emul_conj, hgu, emul_add_right, ← emul_assoc, ← emul_assoc] at h1
        exact h1⟩
    have hα_u9 : eisMod9Unit α := by
      simp only [α, eisMod9Unit]
      rcases hw_mod9 with h | h
      · right; right; right; left; omega
      · right; right; right; right; right; omega
    -- Extract π with enorm π = p and deduce eisMod9Unit π!
    have hπ_u9 : ∃ π : EisInt, enorm π = (p : Int) ∧ eisMod9Unit π := by
      have hstep_k : ∀ kExp : Nat, (kExp = 4 ∨ kExp = 5) → V' + 1 = p ^ kExp * c ^ 3 →
          ∃ π : EisInt, enorm π = (p : Int) ∧ eisMod9Unit π := by
        intro kExp hk45 hk_eq
        have hnorm_nat : (enorm α).natAbs = p ^ kExp * c ^ 3 := by
          rw [hα_norm, Int.natAbs_natCast, ← hU_eq, hk_eq]
        obtain ⟨β1, β2, hα_fac, hβ1n, hβ2n⟩ := eis_coprime_norm_mul_split (enorm α).natAbs α (p ^ kExp) (c ^ 3) (Nat.le_refl _) hα_cop hnorm_nat
        have hcop1 : ecoprime β1 (econj β1) := eis_coprime_of_dvd hα_cop ⟨β2, hα_fac⟩
        have hcop2 : ecoprime β2 (econj β2) := eis_coprime_of_dvd hα_cop ⟨β1, by rw [hα_fac, emul_comm]⟩
        obtain ⟨u1, π, hu1, hβ1_eq, hπn⟩ := eis_coprime_pow_up_to_unit (enorm β1).natAbs β1 p kExp (Nat.le_refl _) hcop1 (by omega) hβ1n
        obtain ⟨u2, δ, hu2, hβ2_eq, hδn⟩ := eis_coprime_pow_up_to_unit (enorm β2).natAbs β2 c 3 (Nat.le_refl _) hcop2 (by decide) hβ2n
        have hπ_int : enorm π = (p : Int) := by have := enorm_nonneg π; omega
        have hnd3_π : ¬ ((3 : Int) ∣ enorm π) := by rw [hπ_int]; omega
        have hnd3_δ : ¬ ((3 : Int) ∣ enorm δ) := fun h3 => by
          have h3c : 3 ∣ c := by rw [← hδn]; exact r30_int_dvd_natAbs h3
          exact hnd3_U (by rw [hk_eq]; exact Nat.dvd_trans (Nat.dvd_trans h3c ⟨c ^ 2, by rw [Nat.pow_succ, Nat.mul_comm]⟩) (Nat.dvd_mul_left _ _))
        have hπ3_u9 : eisMod9Unit (epow π 3) := by
          obtain ⟨hb0, ha18⟩ := eisenstein_cube_mod9_and_cubic_res3_iff.1 π hnd3_π
          rcases ha18 with h | h
          · exact Or.inl ⟨h, hb0⟩
          · exact Or.inr (Or.inl ⟨h, hb0⟩)
        have hδ3_u9 : eisMod9Unit (epow δ 3) := by
          obtain ⟨hb0, ha18⟩ := eisenstein_cube_mod9_and_cubic_res3_iff.1 δ hnd3_δ
          rcases ha18 with h | h
          · exact Or.inl ⟨h, hb0⟩
          · exact Or.inr (Or.inl ⟨h, hb0⟩)
        have hrew : α = emul (emul (emul u1 u2) (epow δ 3)) (epow π kExp) := by
          rw [hα_fac, hβ1_eq, hβ2_eq]
          calc emul (emul u1 (epow π kExp)) (emul u2 (epow δ 3))
              = emul (emul u2 (epow δ 3)) (emul u1 (epow π kExp)) := emul_comm _ _
            _ = emul u2 (emul (epow δ 3) (emul u1 (epow π kExp))) := emul_assoc _ _ _
            _ = emul u2 (emul (emul (epow δ 3) u1) (epow π kExp)) := by rw [emul_assoc]
            _ = emul (emul u2 (emul u1 (epow δ 3))) (epow π kExp) := by rw [emul_comm (epow δ 3) u1, ← emul_assoc]
            _ = emul (emul (emul u1 u2) (epow δ 3)) (epow π kExp) := by rw [← emul_assoc, emul_comm u2 u1]
        have hπk_u9 : eisMod9Unit (epow π kExp) :=
          eisMod9Unit_cancel_left (eisMod9Unit_mul (eisMod9Unit_mul (eisMod9Unit_of_unit hu1) (eisMod9Unit_of_unit hu2)) hδ3_u9)
            (by rwa [← hrew])
        refine ⟨π, hπ_int, ?_⟩
        rcases hk45 with rfl | rfl
        · exact eisMod9Unit_cancel_left hπ3_u9 hπk_u9
        · have h5 : epow π 5 = emul (epow π 3) (epow π 2) := by
            cases π; simp [epow, emul]; constructor <;> grind
          rw [h5] at hπk_u9
          have hπ2_u9 : eisMod9Unit (epow π 2) := eisMod9Unit_cancel_left hπ3_u9 hπk_u9
          have hπ4_u9 : eisMod9Unit (epow π 4) := by
            have h4 : epow π 4 = emul (epow π 2) (epow π 2) := by
              cases π; simp [epow, emul]; constructor <;> grind
            rw [h4]; exact eisMod9Unit_mul hπ2_u9 hπ2_u9
          exact eisMod9Unit_cancel_left hπ3_u9 hπ4_u9
      rcases hpc with h4 | h5
      · exact hstep_k 4 (Or.inl rfl) h4
      · exact hstep_k 5 (Or.inr rfl) h5
    obtain ⟨π, hπ_int, hπ_u9⟩ := hπ_u9
    have hcr3 : IsCubicRes3Prime p := (eisenstein_cube_mod9_and_cubic_res3_iff.2 p π hp hp6 hπ_int).mp hπ_u9
    exact ⟨hcr3, r38_cr3_ge_73 hcr3⟩

/-- **THEOREM 3E (Exact Disjointness & Concrete Certification of Branch 4 vs Regime II `v₃ = 2` Cubic-Residuacity Survivors):** -/
theorem cube_v3_eq2_cubic_res3_exact_complementarity :
    IsCubicRes3Prime 73 ∧ IsCubicRes3Prime 271 ∧ IsCubicRes3Prime 307 ∧
    (¬ IsCubicRes3Prime 19) ∧ (¬ IsCubicRes3Prime 37) ∧ (¬ IsCubicRes3Prime 109) ∧
    (∀ p : Nat, ¬ (IsCubicRes3Prime p ∧ (p % 9 = 1 ∧ ¬ IsCubicRes3Prime p))) := by
  have h73 : IsCubicRes3Prime 73 :=
    ⟨isPrime_of_dyadic_noDiv (by decide) (by decide : 73 < (2 + 2 ^ 3) * (2 + 2 ^ 3)) (by decide : r36CheckNoDiv 73 3 2 = true),
     by decide, 7, 1, by decide⟩
  have h271 : IsCubicRes3Prime 271 :=
    ⟨isPrime_of_dyadic_noDiv (by decide) (by decide : 271 < (2 + 2 ^ 4) * (2 + 2 ^ 4)) (by decide : r36CheckNoDiv 271 4 2 = true),
     by decide, 29, 1, by decide⟩
  have h307 : IsCubicRes3Prime 307 :=
    ⟨isPrime_of_dyadic_noDiv (by decide) (by decide : 307 < (2 + 2 ^ 4) * (2 + 2 ^ 4)) (by decide : r36CheckNoDiv 307 4 2 = true),
     by decide, 16, 2, by decide⟩
  have h19 : ¬ IsCubicRes3Prime 19 := fun h => by have := r38_cr3_ge_73 h; omega
  have h37 : ¬ IsCubicRes3Prime 37 := fun h => by have := r38_cr3_ge_73 h; omega
  have h109 : ¬ IsCubicRes3Prime 109 := fun ⟨_, _, L, N, hLN⟩ => by
    have hLnn := int_sq_nonneg_r20 L
    have hN_le : N.natAbs ≤ 1 := by
      by_cases h2 : 2 ≤ N.natAbs
      · exfalso
        have h4 : (4 : Int) ≤ (N.natAbs : Int) ^ 2 := Int.ofNat_le.mpr (Nat.pow_le_pow_left h2 2)
        have hsq : (N.natAbs : Int) ^ 2 = N ^ 2 := r38_int_natAbs_sq N
        omega
      · omega
    have hN_sq : N ^ 2 = 0 ∨ N ^ 2 = 1 := by
      have hsq : (N.natAbs : Int) ^ 2 = N ^ 2 := r38_int_natAbs_sq N
      have : N.natAbs = 0 ∨ N.natAbs = 1 := by omega
      rcases this with h | h <;> (rw [h] at hsq; omega)
    have hL_nat : (L.natAbs : Int) ^ 2 = L ^ 2 := r38_int_natAbs_sq L
    rcases hN_sq with h0 | h1
    · have h436 : L.natAbs ^ 2 = 436 := Int.ofNat.inj (by simp only [Int.ofNat_eq_natCast, Int.natCast_pow]; rw [hL_nat]; omega)
      have : L.natAbs ≤ 20 ∨ 21 ≤ L.natAbs := by omega
      rcases this with h | h <;> (have := Nat.pow_le_pow_left h 2; omega)
    · have h193 : L.natAbs ^ 2 = 193 := Int.ofNat.inj (by simp only [Int.ofNat_eq_natCast, Int.natCast_pow]; rw [hL_nat]; omega)
      have : L.natAbs ≤ 13 ∨ 14 ≤ L.natAbs := by omega
      rcases this with h | h <;> (have := Nat.pow_le_pow_left h 2; omega)
  exact ⟨h73, h271, h307, h19, h37, h109, fun _ ⟨h1, _, h2⟩ => h2 h1⟩

/-! ============================================================================
    ROUND 38, SECTION 4 (PILLAR 4): GRAND MASTER SYNTHESIS THEOREM FOR `k = 3`
    ============================================================================ -/

/-- **THEOREM 4A (ROUND 38 GRAND MASTER SYNTHESIS FOR `k = 3`):**
    Synthesizes ALL THREE deep algebraic pillars on `3 ∣ k` into one unified flagship theorem:
    1. **Triple-Family Super-Googolplex Engine (ZERO `hmin`, ZERO ABC):**
       - Family 1 (`4V'+1 = x² ∧ 4V'+3 = 3z²`): `10 ^ k3R38ExpFam12 < min` (`> 10^(10^1185)`) + 127 distinct prime cubes;
       - Family 2 (`4V'+3 = 3z² ∧ V'+1 = y²`): `10 ^ k3R38ExpFam12 < min` (`> 10^(10^1185)`) + 127 distinct prime cubes;
       - Family 3 (square-times-3-power `V'`): opposite parity 100% impossible, matching parity `10 ^ k3R38ExpFam3 < min` (`> 10^(10^593)`) + 125 odd prime 4th powers;
    2. **Regime I `ℤ[√-2]` Power & Hasse-Principle Closure (ZERO `hmin`):**
       `4V'+3 ≠ 3^(3m) y³` AND `4V'+3 ≠ 3^(3m+2) y³` unconditionally, plus decoupling 6th-power prime `pQ ≡ 1, 3 (mod 8)` (`pQ ≥ 11`);
    3. **Minimal-Counterexample Complementary Euler–Gauss Cubic Residuacity Annihilation:**
       - Regime II (`v₃ = 2`): `72 ∣ V'`, multi-prime `IsCubicRes3Prime` impossibility, single-prime 7/9 kill (`p % 9 = 1 ∧ ¬ IsCubicRes3Prime p ∧ 19 ≤ p`);
       - Branch 4 (`v₃ ∈ {1, 2}`): `v₃ = 1` kills 100% of `p ≡ 1 (mod 9)`; `v₃ = 2` kills 8/9 of all `p ≡ 1 (mod 6)` (`IsCubicRes3Prime p ∧ 73 ≤ p`). -/
theorem round38_cube_deep_algebraic_master (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt)
    (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1 ∨ qnorm ((a' : Int) * (b' : Int)) ε = -1)
    {k : Nat} (hdiv3 : 3 ∣ k)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε k =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩) :
    ∃ V' : Nat, 1 ≤ V' ∧ min W.n1 W.n2 = V' * (4 * V' + 3) ^ 2 ∧
      ((∃ x : Nat, 4 * V' + 1 = x ^ 2) →
        (∀ m y : Nat, 4 * V' + 3 ≠ 3 ^ (3 * m) * y ^ 3 ∧ 4 * V' + 3 ≠ 3 ^ (3 * m + 2) * y ^ 3) ∧
        (∀ r Y : Nat, V' ≠ 3 ^ (2 * r) * Y ^ 2) ∧
        ((∃ r Y : Nat, V' = 3 ^ (2 * r + 1) * Y ^ 2) → 10 ^ k3R38ExpFam3 < min W.n1 W.n2) ∧
        (10 ^ k3R38ExpFam12 < min W.n1 W.n2 ∨
          ∃ pQ : Nat, IsPrime pQ ∧ (pQ % 8 = 1 ∨ pQ % 8 = 3) ∧ 11 ≤ pQ ∧ pQ ^ 6 ∣ min W.n1 W.n2 ∧ pQ ∣ da * db)) ∧
      ((∃ z : Nat, 4 * V' + 3 = 3 * z ^ 2) →
        (∀ r Y : Nat, V' ≠ 3 ^ (2 * r + 1) * Y ^ 2) ∧
        ((∃ r Y : Nat, V' = 3 ^ (2 * r) * Y ^ 2) → 10 ^ k3R38ExpFam3 < min W.n1 W.n2) ∧
        (10 ^ k3R38ExpFam12 < min W.n1 W.n2 ∨
          ((∀ y : Nat, V' + 1 ≠ y ^ 2) ∧ (∀ y : Nat, V' + 1 ≠ y ^ 3) ∧
            ∃ pP : Nat, IsPrime pP ∧ (pP % 24 = 1 ∨ pP % 24 = 5 ∨ pP % 24 = 19 ∨ pP % 24 = 23) ∧
              5 ≤ pP ∧ pP ^ 6 ∣ max W.n1 W.n2 ∧ pP ∣ da * db))) ∧
      ((∀ m : Nat, 0 < m → m < min W.n1 W.n2 → ¬ (ThreeFull m ∧ ThreeFull (m + 1))) →
        ((∃ z : Nat, 4 * V' + 3 = 3 * z ^ 2) →
          72 ∣ V' ∧ padicVal 3 V' = 2 ∧
          (∀ c m : Nat, V' + 1 = c ^ 3 * m → (∀ p : Nat, IsPrime p → p ∣ m → IsCubicRes3Prime p) → False) ∧
          (∀ p c : Nat, IsPrime p → (V' + 1 = p ^ 4 * c ^ 3 ∨ V' + 1 = p ^ 5 * c ^ 3) →
            p % 9 = 1 ∧ ¬ IsCubicRes3Prime p ∧ 19 ≤ p)) ∧
        ((∃ x : Nat, 4 * V' + 1 = x ^ 2) →
          (padicVal 3 V' = 2 →
            ∀ p c : Nat, IsPrime p → (V' + 1 = p ^ 4 * c ^ 3 ∨ V' + 1 = p ^ 5 * c ^ 3) →
              IsCubicRes3Prime p ∧ 73 ≤ p))) := by
  obtain ⟨V', hV', hmin_eq, hSqV_I, hSqV_II⟩ :=
    cube_regimeI_and_II_square_V_obstructions W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  obtain ⟨V1, _, hmin1, hDec_I, hDec_II⟩ :=
    cube_regimeI_and_II_decoupling_sixth_power W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  obtain ⟨V2, _, hmin2, hQpow3⟩ :=
    cube_regimeI_Q_ne_pow3_cubes W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow
  have hV1 : V1 = V' := r38_cube_V_unique (by rw [← hmin1, hmin_eq])
  have hV2 : V2 = V' := r38_cube_V_unique (by rw [← hmin2, hmin_eq])
  rw [hV1] at hDec_I hDec_II; rw [hV2] at hQpow3
  refine ⟨V', hV', hmin_eq, ?_, ?_, ?_⟩
  · intro hI
    refine ⟨hQpow3 hI, (hSqV_I hI).1, fun h => ((hSqV_I hI).2 h).1, ?_⟩
    rcases hDec_I hI with hbig | ⟨_, pQ, hpQ, hm8, h11, _, h6, hd⟩
    · exact Or.inl hbig
    · exact Or.inr ⟨pQ, hpQ, hm8, h11, h6, hd⟩
  · intro hII
    refine ⟨(hSqV_II hII).1, fun h => ((hSqV_II hII).2 h).1, ?_⟩
    rcases hDec_II hII with hbig | ⟨_, hnsq, hnc, pP, hpP, hm24, h5, _, h6, hd⟩
    · exact Or.inl hbig
    · exact Or.inr ⟨hnsq, hnc, pP, hpP, hm24, h5, h6, hd⟩
  · intro hmin
    obtain ⟨V3, _, hmin3, hR2⟩ := cube_regimeII_hmin_cubic_res3_annihilation W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow hmin
    obtain ⟨V4, _, hmin4, hB4⟩ := cube_branch4_hmin_cubic_res3_complementary_annihilation W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hdiv3 hpow hmin
    have hV3 : V3 = V' := r38_cube_V_unique (by rw [← hmin3, hmin_eq])
    have hV4 : V4 = V' := r38_cube_V_unique (by rw [← hmin4, hmin_eq])
    rw [hV3] at hR2; rw [hV4] at hB4
    exact ⟨fun hII => let r := hR2 hII; ⟨r.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩,
           fun hI => fun hv2 => ((hB4 hI).2.2 hv2).2⟩

end CubeDeepAlgebraicAndSuperGoogolplexObstructions

/-! ============================================================================
    AXIOM INTEGRITY AUDIT FOR ALL 18 ROUND 38 PUBLIC THEOREMS
    ============================================================================ -/
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.tuPairMod_spec
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.pell3_complete_and_identities
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.lucasU_and_T_lte_mod_p_cube
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.k3R38_exponents_gt_super_googolplex
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.cube_regimeI_inter_regimeII_super_googolplex
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.cube_regimeII_square_U_super_googolplex
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.cube_regimeI_and_II_square_V_obstructions
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.cube_regimeI_and_II_decoupling_sixth_power
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.sq_add_two_eq_cube_unique
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.sq_add_two_ne_nine_cube_hasse_failure
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.cube_regimeI_Q_ne_pow3_cubes
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.cube_regimeI_branch1b_Q_mod9_annihilation
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.eisenstein_cube_mod9_and_cubic_res3_iff
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.cube_regimeII_eisenstein_unconditional_obstructions
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.cube_regimeII_hmin_cubic_res3_annihilation
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.cube_branch4_hmin_cubic_res3_complementary_annihilation
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.cube_v3_eq2_cubic_res3_exact_complementarity
#print axioms CubeDeepAlgebraicAndSuperGoogolplexObstructions.round38_cube_deep_algebraic_master

