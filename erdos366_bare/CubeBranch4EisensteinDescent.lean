import Lean

/-!
# Round 23: k = 3 Branch 4 Deep Eisenstein & Z[sqrt(-2)] Descent, 2-adic Ramanujan-Nagell
# (X^2 + 2 = 3^k), Fermat-Euler 1770 (X^2 + 2 = y^3), Universal p ≡ 5,7 (mod 8) Exclusion,
# Two-Sided Exact Conductor Prime Transfer, Pure-Cube w^2+w+1 = y^3 Rigidity,
# and Pure-Kernel Cube-Root Certification to w >= 10^9 (max(n1,n2) > 1.6 × 10^55)

Strict Honesty & Four-Layer Verification Boundary:
- Target open conjecture Erdos366.erdos_366.variants.weaker remains genuinely OPEN (sorry untouched).
- This standalone file focuses specifically on k = 3 Branch 4 (24 ∣ V', V' = w*(w+1), V'+1 = w^2+w+1,
  4*V'+1 = (2*w+1)^2, 4*V'+3 = (2*w+1)^2 + 2), verified in bare Lean 4.33.1 (import Lean ONLY,
  zero Mathlib, zero Real.sqrt, zero nlinarith, zero native_decide, zero set_option, zero sorry,
  zero custom axioms, standard axioms [propext, Classical.choice, Quot.sound] only).
-/

namespace CubeBranch4EisensteinDescent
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

private theorem z2mul_comm (x y : Z2Int) : z2mul x y = z2mul y x := by
  cases x; cases y; simp [z2mul]; constructor <;> grind

private theorem z2mul_assoc (x y z : Z2Int) : z2mul (z2mul x y) z = z2mul x (z2mul y z) := by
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

private theorem z2norm_mul (x y : Z2Int) : z2norm (z2mul x y) = z2norm x * z2norm y := by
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

private theorem z2norm_nonneg (x : Z2Int) : 0 ≤ z2norm x := by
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

private theorem z2_coprime_of_dvd {α β : Z2Int} (hcop : z2coprime α (z2conj α)) (hd : z2dvd β α) :
    z2coprime β (z2conj β) := by
  rcases hcop with ⟨u, v, huv⟩; rcases hd with ⟨q, rfl⟩
  refine ⟨z2mul u q, z2mul v (z2conj q), ?_⟩
  rw [z2conj_mul] at huv
  rw [z2mul_assoc u q β, z2mul_comm q β, z2mul_assoc v (z2conj q) (z2conj β), z2mul_comm (z2conj q) (z2conj β)]
  exact huv

private theorem z2_coprime_prime_extract {α : Z2Int} {p : Nat}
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

private theorem z2_coprime_odd_pow_exact {α : Z2Int} {y m : Nat}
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

private theorem z2modEq_refl (M : Int) (x : Z2Int) : z2modEq M x x :=
  ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩

private theorem z2modEq_trans {M : Int} {x y z : Z2Int}
    (h1 : z2modEq M x y) (h2 : z2modEq M y z) : z2modEq M x z := by
  rcases h1 with ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩; rcases h2 with ⟨⟨k3, hk3⟩, ⟨k4, hk4⟩⟩
  exact ⟨⟨k1 + k3, by grind⟩, ⟨k2 + k4, by grind⟩⟩

private theorem z2modEq_mul {M : Int} {x1 y1 x2 y2 : Z2Int}
    (h1 : z2modEq M x1 y1) (h2 : z2modEq M x2 y2) :
    z2modEq M (z2mul x1 x2) (z2mul y1 y2) := by
  rcases h1 with ⟨⟨ka1, hka1⟩, ⟨kb1, hkb1⟩⟩
  rcases h2 with ⟨⟨ka2, hka2⟩, ⟨kb2, hkb2⟩⟩
  constructor
  · refine ⟨ka1 * x2.a + y1.a * ka2 - 2 * kb1 * x2.b - 2 * y1.b * kb2, ?_⟩
    simp only [z2mul]
    have ha1 : x1.a = y1.a + M * ka1 := by omega
    have hb1 : x1.b = y1.b + M * kb1 := by omega
    have ha2 : x2.a = y2.a + M * ka2 := by omega
    have hb2 : x2.b = y2.b + M * kb2 := by omega
    rw [ha1, hb1, ha2, hb2]; grind
  · refine ⟨ka1 * x2.b + y1.a * kb2 + kb1 * x2.a + y1.b * ka2, ?_⟩
    simp only [z2mul]
    have ha1 : x1.a = y1.a + M * ka1 := by omega
    have hb1 : x1.b = y1.b + M * kb1 := by omega
    have ha2 : x2.a = y2.a + M * ka2 := by omega
    have hb2 : x2.b = y2.b + M * kb2 := by omega
    rw [ha1, hb1, ha2, hb2]; grind

private theorem z2modEq_pow {M : Int} {x y : Z2Int} (h : z2modEq M x y) :
    ∀ n : Nat, z2modEq M (z2pow x n) (z2pow y n)
  | 0 => z2modEq_refl M ⟨1, 0⟩
  | n + 1 => z2modEq_mul (z2modEq_pow h n) h

private theorem z2pow_one_modEq {M : Int} {x : Z2Int} (h : z2modEq M x ⟨1, 0⟩) :
    ∀ n : Nat, z2modEq M (z2pow x n) ⟨1, 0⟩
  | 0 => z2modEq_refl M ⟨1, 0⟩
  | n + 1 => by
    have ih := z2pow_one_modEq h n
    have hm := z2modEq_mul ih h
    rwa [z2mul_one_right] at hm

private theorem z2pow_odd_extract_b_one {X y m : Nat} (hm3 : 3 ≤ m) (hm_odd : m % 2 = 1)
    (heq : X ^ 2 + 2 = y ^ m) :
    ∃ a : Int, Int.emod a 2 = 1 ∧ ⟨(X : Int), 1⟩ = z2pow ⟨a, 1⟩ m ∧ (z2norm ⟨a, 1⟩).natAbs = y := by
  have hX_odd : X % 2 = 1 := sq_add_two_odd_of_pow_ge3 hm3 heq
  have hcop := z2coprime_odd_X_add_sqrtm2 hX_odd
  have hnorm_eq : (z2norm ⟨(X : Int), 1⟩).natAbs = y ^ m := by
    have h1 : z2norm ⟨(X : Int), 1⟩ = ((X ^ 2 + 2 : Nat) : Int) := by
      simp only [z2norm, Int.natCast_add, Int.natCast_pow]; grind
    rw [h1, Int.natAbs_natCast, heq]
  obtain ⟨γ, hγ, hgnγ⟩ := z2_coprime_odd_pow_exact hcop hm_odd hnorm_eq
  rcases γ with ⟨a, b⟩
  have hbdvd : b ∣ 1 := by
    have := z2pow_b_dvd a b m
    have hb1 : (z2pow ⟨a, b⟩ m).b = 1 := by rw [← hγ]
    rwa [hb1] at this
  rcases hbdvd with ⟨c, hc⟩
  have hb_pm : b = 1 ∨ b = -1 := int_eq_one_mul_left hc
  have ha_odd : Int.emod a 2 = 1 := by
    have hnn : 0 ≤ Int.emod a 2 := Int.emod_nonneg a (by omega : (2 : Int) ≠ 0)
    have hlt : Int.emod a 2 < 2 := Int.emod_lt_of_pos a (by omega : (0 : Int) < 2)
    by_cases h0 : Int.emod a 2 = 0
    · exfalso
      have hdiv_a : 2 * Int.ediv a 2 + Int.emod a 2 = a := Int.mul_ediv_add_emod a 2
      have ha2 : a = 2 * Int.ediv a 2 := by omega
      have h2n : (2 : Int) ∣ z2norm ⟨a, b⟩ := ⟨2 * (Int.ediv a 2) ^ 2 + b ^ 2, by dsimp only [z2norm]; rw [ha2]; grind⟩
      have h2y : 2 ∣ y := by rw [← hgnγ]; exact int_dvd_iff_natAbs_dvd.mp h2n
      have h2ym : 2 ∣ X ^ 2 + 2 := by
        rw [heq]
        exact Nat.dvd_trans h2y ⟨y ^ (m - 1), by conv => lhs; rw [show m = (m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
      rcases h2ym with ⟨k, hk⟩
      have hX1 : X = 2 * (X / 2) + 1 := by omega
      have hI : ((X ^ 2 + 2 : Nat) : Int) = 2 * ((2 * (X / 2) ^ 2 + 2 * (X / 2) + 1 : Nat) : Int) + 1 := by
        conv => lhs; rw [hX1]
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
      omega
    · omega
  -- Prove z2pow ⟨a, b⟩ 4 ≡ ⟨1, 0⟩ (mod 4), hence (z2pow ⟨a, b⟩ m).b ≡ b (mod 4) for all odd m ⇒ b = 1!
  have hb2 : b ^ 2 = 1 := by rcases hb_pm with rfl | rfl <;> decide
  have ha2_mod4 : ∃ t : Int, a ^ 2 = 4 * t + 1 := by
    let ka := Int.ediv a 2
    have hdiv_a : 2 * ka + Int.emod a 2 = a := Int.mul_ediv_add_emod a 2
    have ha_eq : a = 2 * ka + 1 := by omega
    exact ⟨ka ^ 2 + ka, by rw [ha_eq]; grind⟩
  rcases ha2_mod4 with ⟨ta, hta⟩
  have hsq_mod4 : z2modEq 4 (z2pow ⟨a, b⟩ 2) ⟨-1, 2⟩ := by
    constructor
    · refine ⟨ta, ?_⟩; simp only [z2pow, z2mul]
      have haa : a * a = a ^ 2 := by rw [Int.pow_succ, Int.pow_one]
      have hbb : b * b = b ^ 2 := by rw [Int.pow_succ, Int.pow_one]
      grind
    · let ka := Int.ediv a 2
      have hdiv_a : 2 * ka + Int.emod a 2 = a := Int.mul_ediv_add_emod a 2
      have ha_eq : a = 2 * ka + 1 := by omega
      rcases hb_pm with rfl | rfl
      · refine ⟨ka, ?_⟩; simp only [z2pow, z2mul]; rw [ha_eq]; grind
      · refine ⟨-ka - 1, ?_⟩; simp only [z2pow, z2mul]; rw [ha_eq]; grind
  have h4_mod4 : z2modEq 4 (z2pow ⟨a, b⟩ 4) ⟨1, 0⟩ := by
    have h22 : z2pow ⟨a, b⟩ 4 = z2mul (z2pow ⟨a, b⟩ 2) (z2pow ⟨a, b⟩ 2) := by
      rw [show (4 : Nat) = 2 + 2 by decide, z2pow_add]
    rw [h22]
    exact z2modEq_trans (z2modEq_mul hsq_mod4 hsq_mod4) ⟨⟨-2, by decide⟩, ⟨-1, by decide⟩⟩
  have hq4 : z2modEq 4 (z2pow ⟨a, b⟩ (4 * (m / 4))) ⟨1, 0⟩ := by
    rw [← z2pow_mul_exp]; exact z2pow_one_modEq h4_mod4 (m / 4)
  have hb_mod4 : (4 : Int) ∣ 1 - b := by
    have hrem : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases hrem with h1 | h3
    · have hm_eq : m = 4 * (m / 4) + 1 := by omega
      have hpow_m : z2pow ⟨a, b⟩ m = z2mul (z2pow ⟨a, b⟩ (4 * (m / 4))) ⟨a, b⟩ := by
        conv => lhs; rw [hm_eq]
        rw [z2pow_add]; simp [z2pow, z2mul_one_left]
      have hmod := z2modEq_mul hq4 (z2modEq_refl 4 ⟨a, b⟩)
      rw [← hpow_m, ← hγ, z2mul_one_left] at hmod
      exact hmod.2
    · have hm_eq : m = 4 * (m / 4) + 3 := by omega
      have hpow_m : z2pow ⟨a, b⟩ m = z2mul (z2pow ⟨a, b⟩ (4 * (m / 4))) (z2mul (z2pow ⟨a, b⟩ 2) ⟨a, b⟩) := by
        conv => lhs; rw [hm_eq]
        rw [z2pow_add]; rfl
      have hmod3 := z2modEq_mul hsq_mod4 (z2modEq_refl 4 ⟨a, b⟩)
      have hmod := z2modEq_mul hq4 hmod3
      rw [← hpow_m, ← hγ, z2mul_one_left] at hmod
      rcases hmod.2 with ⟨k, hk⟩
      simp only [z2mul] at hk
      let ka := Int.ediv a 2
      have hdiv_a : 2 * ka + Int.emod a 2 = a := Int.mul_ediv_add_emod a 2
      have ha_eq : a = 2 * ka + 1 := by omega
      rcases hb_pm with rfl | rfl
      · exact ⟨0, by omega⟩
      · refine ⟨k + ka + 1, ?_⟩; rw [ha_eq] at hk; grind
  have hb1 : b = 1 := by
    rcases hb_pm with rfl | rfl
    · rfl
    · exfalso; rcases hb_mod4 with ⟨k, hk⟩; omega
  subst hb1
  exact ⟨a, ha_odd, hγ, hgnγ⟩

private theorem z2pow_11_mod5_ne1 :
    ∀ r : Nat, r < 5 → Int.emod (z2pow ⟨(r : Int), 1⟩ 11).b 5 ≠ 1 := by decide
private theorem z2pow_17_mod13_ne1 :
    ∀ r : Nat, r < 13 → Int.emod (z2pow ⟨(r : Int), 1⟩ 17).b 13 ≠ 1 := by decide
private theorem z2pow_19_mod11_ne1 :
    ∀ r : Nat, r < 11 → Int.emod (z2pow ⟨(r : Int), 1⟩ 19).b 11 ≠ 1 := by decide

/-- **THEOREM 2C (Universal Exclusion for `X² + 2 = y^m` — ALL Even Powers, ALL `m ≡ 5, 7 (mod 8)`, & `m ∈ {11, 17, 19}`):**
    For ALL `X y : Nat`:
    1. `∀ r ≥ 1, X² + 2 ≠ y^(2*r)`;
    2. `∀ m, (m % 8 = 5 ∨ m % 8 = 7) → X² + 2 ≠ y^m` (even composite `m`, via `Z[√-2]` mod 8!);
    3. `X² + 2 ≠ y^11 ∧ X² + 2 ≠ y^17 ∧ X² + 2 ≠ y^19`! -/
theorem sq_add_two_ne_prime_pow_mod8_and_small (X y : Nat) :
    (∀ r : Nat, 1 ≤ r → X ^ 2 + 2 ≠ y ^ (2 * r)) ∧
    (∀ m : Nat, (m % 8 = 5 ∨ m % 8 = 7) → X ^ 2 + 2 ≠ y ^ m) ∧
    X ^ 2 + 2 ≠ y ^ 11 ∧ X ^ 2 + 2 ≠ y ^ 17 ∧ X ^ 2 + 2 ≠ y ^ 19 := by
  have heven : ∀ r : Nat, 1 ≤ r → X ^ 2 + 2 ≠ y ^ (2 * r) := fun r hr heq => by
    let Y := y ^ r
    have hYsq : X ^ 2 + 2 = Y ^ 2 := by
      dsimp only [Y]; rw [← Nat.pow_mul, Nat.mul_comm r 2]; exact heq
    have hlt : X < Y := by
      by_cases hle : Y ≤ X
      · have := Nat.pow_le_pow_left hle 2; omega
      · omega
    have hge : (X + 1) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hexp : (X + 1) ^ 2 = X ^ 2 + 2 * X + 1 := by
      have hI : (((X + 1) ^ 2 : Nat) : Int) = ((X ^ 2 + 2 * X + 1 : Nat) : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      exact Int.ofNat.inj hI
    have hX0 : X = 0 := by omega
    rw [hX0] at hYsq
    have hY1 : Y ≤ 1 ∨ 2 ≤ Y := by omega
    rcases hY1 with h1 | h2
    · have : Y ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left h1 2; omega
    · have : 2 ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left h2 2; omega
  have hmod8 : ∀ m : Nat, (m % 8 = 5 ∨ m % 8 = 7) → X ^ 2 + 2 ≠ y ^ m := fun m hm heq => by
    obtain ⟨a, ha_odd, hγ, _⟩ := z2pow_odd_extract_b_one (by omega) (by omega) heq
    -- Since a is odd, a^2 ≡ 1 (mod 8), so α^4 ≡ ⟨1, 4⟩ (mod 8) and α^8 ≡ ⟨1, 0⟩ (mod 8)!
    let ka := Int.ediv a 2
    have hdiv_a : 2 * ka + Int.emod a 2 = a := Int.mul_ediv_add_emod a 2
    have ha_eq : a = 2 * ka + 1 := by omega
    let qa := Int.ediv ka 2
    let sa := Int.emod ka 2
    have hsa_nn : 0 ≤ sa := Int.emod_nonneg ka (by omega)
    have hsa_lt : sa < 2 := Int.emod_lt_of_pos ka (by omega)
    have hka_eq : 2 * qa + sa = ka := Int.mul_ediv_add_emod ka 2
    have ha2_mod8 : ∃ M : Int, a ^ 2 = 8 * M + 1 := by
      have hs01 : sa = 0 ∨ sa = 1 := by omega
      rcases hs01 with hs0 | hs1
      · refine ⟨2 * qa ^ 2 + qa, ?_⟩
        have : a = 4 * qa + 1 := by omega
        rw [this]; grind
      · refine ⟨2 * qa ^ 2 + 3 * qa + 1, ?_⟩
        have : a = 4 * qa + 3 := by omega
        rw [this]; grind
    rcases ha2_mod8 with ⟨Ma, hMa⟩
    have hsq8 : z2modEq 8 (z2pow ⟨a, 1⟩ 2) ⟨-1, 2 * a⟩ := by
      constructor
      · refine ⟨Ma, ?_⟩; simp only [z2pow, z2mul]
        have haa : a * a = a ^ 2 := by rw [Int.pow_succ, Int.pow_one]
        grind
      · refine ⟨0, ?_⟩; simp only [z2pow, z2mul]; grind
    have h4_8 : z2modEq 8 (z2pow ⟨a, 1⟩ 4) ⟨1, 4⟩ := by
      have h22 : z2pow ⟨a, 1⟩ 4 = z2mul (z2pow ⟨a, 1⟩ 2) (z2pow ⟨a, 1⟩ 2) := by
        rw [show (4 : Nat) = 2 + 2 by decide, z2pow_add]
      rw [h22]
      refine z2modEq_trans (z2modEq_mul hsq8 hsq8) ?_
      constructor
      · refine ⟨-a ^ 2, ?_⟩; simp only [z2mul]; grind
      · refine ⟨-ka - 1, ?_⟩; simp only [z2mul]; rw [ha_eq]; grind
    have h8_8 : z2modEq 8 (z2pow ⟨a, 1⟩ 8) ⟨1, 0⟩ := by
      have h44 : z2pow ⟨a, 1⟩ 8 = z2mul (z2pow ⟨a, 1⟩ 4) (z2pow ⟨a, 1⟩ 4) := by
        rw [show (8 : Nat) = 4 + 4 by decide, z2pow_add]
      rw [h44]
      exact z2modEq_trans (z2modEq_mul h4_8 h4_8) ⟨⟨-4, by decide⟩, ⟨1, by decide⟩⟩
    have hq8 : z2modEq 8 (z2pow ⟨a, 1⟩ (8 * (m / 8))) ⟨1, 0⟩ := by
      rw [← z2pow_mul_exp]; exact z2pow_one_modEq h8_8 (m / 8)
    rcases hm with h5 | h7
    · have hm_eq : m = 8 * (m / 8) + 4 + 1 := by omega
      have hpow_m : z2pow ⟨a, 1⟩ m = z2mul (z2mul (z2pow ⟨a, 1⟩ (8 * (m / 8))) (z2pow ⟨a, 1⟩ 4)) ⟨a, 1⟩ := by
        conv => lhs; rw [hm_eq]
        rw [z2pow_add, z2pow_add]; simp [z2pow, z2mul_one_left]
      have hmod := z2modEq_mul (z2modEq_mul hq8 h4_8) (z2modEq_refl 8 ⟨a, 1⟩)
      rw [← hpow_m, ← hγ, z2mul_one_left] at hmod
      rcases hmod.2 with ⟨k, hk⟩
      simp only [z2mul] at hk; rw [ha_eq] at hk; omega
    · have hm_eq : m = 8 * (m / 8) + 4 + 2 + 1 := by omega
      have hpow_m : z2pow ⟨a, 1⟩ m = z2mul (z2mul (z2mul (z2pow ⟨a, 1⟩ (8 * (m / 8))) (z2pow ⟨a, 1⟩ 4)) (z2pow ⟨a, 1⟩ 2)) ⟨a, 1⟩ := by
        conv => lhs; rw [hm_eq]
        rw [z2pow_add, z2pow_add, z2pow_add]; simp [z2pow, z2mul_one_left]
      have hmod := z2modEq_mul (z2modEq_mul (z2modEq_mul hq8 h4_8) hsq8) (z2modEq_refl 8 ⟨a, 1⟩)
      rw [← hpow_m, ← hγ, z2mul_one_left] at hmod
      rcases hmod.2 with ⟨k, hk⟩
      simp only [z2mul] at hk
      have h12 : (1 : Int) - ((1 * -1 - 2 * 4 * (2 * a)) * 1 + (1 * (2 * a) + 4 * -1) * a) = 8 * k := hk
      have hsimp : (1 * -1 - 2 * 4 * (2 * a)) * 1 + (1 * (2 * a) + 4 * -1) * a = 2 * a ^ 2 - 20 * a - 1 := by grind
      rw [hsimp, hMa, ha_eq] at h12; omega
  have hsmall_mod : ∀ (p M : Nat), 3 ≤ p → p % 2 = 1 → 2 ≤ M →
      (∀ r : Nat, r < M → Int.emod (z2pow ⟨(r : Int), 1⟩ p).b (M : Int) ≠ 1) →
      X ^ 2 + 2 ≠ y ^ p := by
    intro p M hp3 hp_odd hM2 hchk heq
    obtain ⟨a, _, hγ, _⟩ := z2pow_odd_extract_b_one hp3 hp_odd heq
    let rI := Int.emod a (M : Int)
    have hrI_nn : 0 ≤ rI := Int.emod_nonneg a (by omega)
    have hrI_lt : rI < (M : Int) := Int.emod_lt_of_pos a (by omega)
    let r := rI.natAbs
    have hr_cast : (r : Int) = rI := Int.natAbs_of_nonneg hrI_nn
    have hr_lt : r < M := by omega
    have hbase : z2modEq (M : Int) ⟨a, 1⟩ ⟨(r : Int), 1⟩ := by
      constructor
      · refine ⟨Int.ediv a (M : Int), ?_⟩
        have hdiv : (M : Int) * Int.ediv a (M : Int) + rI = a := Int.mul_ediv_add_emod a (M : Int)
        dsimp only; omega
      · exact ⟨0, by simp⟩
    have hpow_mod := z2modEq_pow hbase p
    rw [← hγ] at hpow_mod
    rcases hpow_mod.2 with ⟨k, hk⟩
    dsimp only at hk
    have h1eq : (z2pow ⟨(r : Int), 1⟩ p).b = 1 - (M : Int) * k := by omega
    have hmod_eq : Int.emod (z2pow ⟨(r : Int), 1⟩ p).b (M : Int) = Int.emod (1 : Int) (M : Int) := by
      rw [h1eq]
      have hsub : 1 - (M : Int) * k = (1 : Int) + (M : Int) * (-k) := by grind
      rw [hsub]
      change ((1 : Int) + (M : Int) * (-k)) % (M : Int) = (1 : Int) % (M : Int)
      rw [Int.add_mul_emod_self_left]
    have h1mod : Int.emod (1 : Int) (M : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1mod] at hmod_eq
    exact hchk r hr_lt hmod_eq
  exact ⟨heven, hmod8,
    hsmall_mod 11 5 (by decide) (by decide) (by decide) z2pow_11_mod5_ne1,
    hsmall_mod 17 13 (by decide) (by decide) (by decide) z2pow_17_mod13_ne1,
    hsmall_mod 19 11 (by decide) (by decide) (by decide) z2pow_19_mod11_ne1⟩

private theorem z2pow_one_one_two_pow :
    ∀ m : Nat, 2 ≤ m →
      ∃ A B : Int, z2pow ⟨1, 1⟩ (2 ^ m) =
        ⟨1 + ((2 ^ (m + 1) : Nat) : Int) * A, ((2 ^ m : Nat) : Int) * (2 * B + 1)⟩ := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : 2 ≤ k
    · obtain ⟨A, B, hAB⟩ := ih hk2
      let T : Int := ((2 ^ k : Nat) : Int)
      have h4T : ∃ T' : Int, T = 4 * T' := by
        refine ⟨((2 ^ (k - 2) : Nat) : Int), ?_⟩
        dsimp only [T]
        have hk_eq : k = (k - 2) + 2 := by omega
        conv => lhs; rw [hk_eq, Nat.pow_add]
        simp only [Int.natCast_mul]; grind
      rcases h4T with ⟨T', hT'⟩
      have hpow_step : z2pow ⟨1, 1⟩ (2 ^ (k + 1)) = z2mul (z2pow ⟨1, 1⟩ (2 ^ k)) (z2pow ⟨1, 1⟩ (2 ^ k)) := by
        rw [Nat.pow_succ, Nat.mul_two, z2pow_add]
      have hT1 : ((2 ^ (k + 1) : Nat) : Int) = 2 * T := by
        dsimp only [T]; rw [Nat.pow_succ, Int.natCast_mul]; grind
      have hT2 : ((2 ^ (k + 1 + 1) : Nat) : Int) = 4 * T := by
        dsimp only [T]; rw [Nat.pow_succ, Nat.pow_succ, Int.natCast_mul, Int.natCast_mul]; grind
      rw [hpow_step, hAB, hT1, hT2]
      refine ⟨A + T * A ^ 2 - 2 * T' * (2 * B + 1) ^ 2, B + T * A * (2 * B + 1), ?_⟩
      simp only [z2mul]; congr 1
      · have h2TT : 2 * T * T = 4 * T * (2 * T') := by rw [hT']; grind
        dsimp only [T] at h2TT ⊢; grind
      · dsimp only [T]; grind
    · have hk1 : k = 1 := by omega
      subst hk1
      exact ⟨-1, -1, by decide⟩

private theorem z2pow_two_adic_even (T A B : Int) :
    ∀ s : Nat, ∃ U V : Int,
      z2pow ⟨1 + 2 * T * A, T * (2 * B + 1)⟩ (2 * s) = ⟨1 + 2 * T * U, 2 * T * V⟩
  | 0 => ⟨0, 0, by simp [z2pow]⟩
  | s + 1 => by
    obtain ⟨U, V, hUV⟩ := z2pow_two_adic_even T A B s
    have hstep : z2pow ⟨1 + 2 * T * A, T * (2 * B + 1)⟩ (2 * (s + 1))
        = z2mul (z2pow ⟨1 + 2 * T * A, T * (2 * B + 1)⟩ (2 * s))
                (z2pow ⟨1 + 2 * T * A, T * (2 * B + 1)⟩ 2) := by
      rw [show 2 * (s + 1) = 2 * s + 2 by omega, z2pow_add]
    have hsq : ∃ A2 B2 : Int, z2pow ⟨1 + 2 * T * A, T * (2 * B + 1)⟩ 2 = ⟨1 + 2 * T * A2, 2 * T * B2⟩ := by
      refine ⟨2 * A + 2 * T * A ^ 2 - T * (2 * B + 1) ^ 2, (1 + 2 * T * A) * (2 * B + 1), ?_⟩
      simp only [z2pow, z2mul]; congr 1 <;> grind
    rcases hsq with ⟨A2, B2, hA2B2⟩
    rw [hstep, hUV, hA2B2]
    refine ⟨U + A2 + 2 * T * U * A2 - 4 * T * V * B2, V + B2 + 2 * T * (U * B2 + V * A2), ?_⟩
    simp only [z2mul]; congr 1 <;> grind

private theorem z2pow_two_adic_odd (T A B : Int) (s : Nat) :
    ∃ A' B' : Int,
      z2pow ⟨1 + 2 * T * A, T * (2 * B + 1)⟩ (2 * s + 1) = ⟨1 + 2 * T * A', T * (2 * B' + 1)⟩ := by
  obtain ⟨U, V, hUV⟩ := z2pow_two_adic_even T A B s
  rw [z2pow, hUV]
  refine ⟨U + A + 2 * T * U * A - 2 * T * V * (2 * B + 1),
          B + T * U * (2 * B + 1) + V * (1 + 2 * T * A), ?_⟩
  simp only [z2mul]; congr 1 <;> grind

private theorem z2pow_neg_odd (x : Z2Int) :
    ∀ k : Nat, z2pow (z2neg x) (2 * k + 1) = z2neg (z2pow x (2 * k + 1))
  | 0 => by cases x; simp [z2pow, z2neg, z2mul]
  | k + 1 => by
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
        z2pow_add (z2neg x) (2 * k + 1) 2, z2pow_add x (2 * k + 1) 2, z2pow_neg_odd x k]
    have hsq : z2pow (z2neg x) 2 = z2pow x 2 := by cases x; simp [z2pow, z2neg, z2mul]; constructor <;> grind
    rw [hsq]; cases z2pow x (2 * k + 1); cases z2pow x 2; simp [z2neg, z2mul]; constructor <;> grind

/-- **THEOREM 2D (Complete Elementary 2-adic Ramanujan–Nagell Theorem `X² + 2 = 3^k`):**
    For ALL `X k : Nat`: **`X ^ 2 + 2 = 3 ^ k ↔ (X = 1 ∧ k = 1) ∨ (X = 5 ∧ k = 3)`**! -/
theorem ramanujan_nagell_sq_add_two_eq_three_pow (X k : Nat) :
    X ^ 2 + 2 = 3 ^ k ↔ (X = 1 ∧ k = 1) ∨ (X = 5 ∧ k = 3) := by
  constructor
  · intro heq
    by_cases hk5 : k < 5
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · simp at heq
      · simp at heq
        have hX1 : X = 1 := by
          by_cases h0 : X = 0
          · subst h0; simp at heq
          · by_cases h2 : 2 ≤ X
            · have := Nat.pow_le_pow_left h2 2; omega
            · omega
        exact Or.inl ⟨hX1, rfl⟩
      · exfalso; simp at heq
        by_cases h3 : 3 ≤ X
        · have := Nat.pow_le_pow_left h3 2; omega
        · have : X ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      · simp at heq
        have hX5 : X = 5 := by
          by_cases h5 : X < 5
          · have : X ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
          · by_cases h6 : 6 ≤ X
            · have := Nat.pow_le_pow_left h6 2; omega
            · omega
        exact Or.inr ⟨hX5, rfl⟩
      · exfalso; simp at heq
        by_cases h9 : 9 ≤ X
        · have := Nat.pow_le_pow_left h9 2; omega
        · have : X ^ 2 ≤ 8 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
    · exfalso
      by_cases hkev : k % 2 = 0
      · have hk_eq : k = 2 * (k / 2) := by omega
        rw [hk_eq] at heq
        exact (sq_add_two_ne_prime_pow_mod8_and_small X 3).1 (k / 2) (by omega) heq
      · have hk_odd : k % 2 = 1 := by omega
        have hX_odd : X % 2 = 1 := sq_add_two_odd_of_pow_ge3 (by omega) heq
        have hcop := z2coprime_odd_X_add_sqrtm2 hX_odd
        have hnorm_eq : (z2norm ⟨(X : Int), 1⟩).natAbs = 3 ^ k := by
          have h1 : z2norm ⟨(X : Int), 1⟩ = ((X ^ 2 + 2 : Nat) : Int) := by
            simp only [z2norm, Int.natCast_add, Int.natCast_pow]; grind
          rw [h1, Int.natAbs_natCast, heq]
        obtain ⟨γ, hγ, hgnγ⟩ := z2_coprime_odd_pow_exact hcop hk_odd hnorm_eq
        rcases γ with ⟨a, b⟩
        have hnorm3 : a ^ 2 + 2 * b ^ 2 = 3 := by
          have hnn := z2norm_nonneg ⟨a, b⟩; dsimp only [z2norm] at hnn hgnγ; omega
        have hb_pm : b = 1 ∨ b = -1 := by
          by_cases hb0 : b = 0
          · exfalso; rw [hb0] at hnorm3
            by_cases ha2 : 2 ≤ a.natAbs
            · have hsq : (a ^ 2).natAbs = a.natAbs ^ 2 := by rw [Int.pow_succ, Int.pow_one, Int.natAbs_mul, Nat.pow_succ, Nat.pow_one]
              have := Nat.pow_le_pow_left ha2 2; omega
            · have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
              rcases this with rfl | rfl | rfl <;> omega
          · by_cases hb2 : 2 ≤ b.natAbs
            · exfalso
              have hsq : (b ^ 2).natAbs = b.natAbs ^ 2 := by rw [Int.pow_succ, Int.pow_one, Int.natAbs_mul, Nat.pow_succ, Nat.pow_one]
              have hnn1 := int_sq_nonneg_r20 a; have hnn2 := int_sq_nonneg_r20 b
              have := Nat.pow_le_pow_left hb2 2; omega
            · have : b.natAbs = 1 := by omega
              omega
        have ha_pm : a = 1 ∨ a = -1 := by
          have hb2 : b ^ 2 = 1 := by rcases hb_pm with rfl | rfl <;> decide
          have ha2 : a ^ 2 = 1 := by omega
          exact int_eq_one_mul_left (by rw [← ha2, Int.pow_succ, Int.pow_one])
        have hpow_b_pm : (z2pow ⟨1, 1⟩ k).b = 1 ∨ (z2pow ⟨1, 1⟩ k).b = -1 := by
          have hk_2 : k = 2 * (k / 2) + 1 := by omega
          rcases ha_pm with rfl | rfl <;> rcases hb_pm with rfl | rfl
          · left; rw [← hγ]
          · right
            have hc : z2conj ⟨1, 1⟩ = ⟨1, -1⟩ := rfl
            rw [← hc, ← z2pow_conj] at hγ
            have := congrArg Z2Int.b hγ; simp only [z2conj] at this; omega
          · left
            have hc : z2neg (z2conj ⟨1, 1⟩) = ⟨-1, 1⟩ := rfl
            rw [← hc, hk_2, z2pow_neg_odd, ← z2pow_conj] at hγ
            have := congrArg Z2Int.b hγ; simp only [z2neg, z2conj] at this; rw [hk_2]; omega
          · right
            have hc : z2neg ⟨1, 1⟩ = ⟨-1, -1⟩ := rfl
            rw [← hc, hk_2, z2pow_neg_odd] at hγ
            have := congrArg Z2Int.b hγ; simp only [z2neg] at this; rw [hk_2]; omega
        -- Now kill BOTH k % 4 = 1 and k % 4 = 3 via 2-adic lifting!
        have h2adic_kill : ∀ (d : Nat), 4 ≤ d → 4 ∣ d →
            ∀ (c0 : Z2Int), (c0 = ⟨1, 1⟩ ∨ c0 = ⟨-5, 1⟩) →
            (z2mul c0 (z2pow ⟨1, 1⟩ d)).b ≠ 1 ∧ (z2mul c0 (z2pow ⟨1, 1⟩ d)).b ≠ -1 := by
          intro d hd4 h4d c0 hc0
          let m := padicVal 2 d
          have hm2 : 2 ≤ m := (le_padicVal_iff_pow_dvd (by decide) (by omega)).mpr h4d
          have h2m_dvd : 2 ^ m ∣ d := padicVal_pow_dvd (by decide) (by omega)
          let q := d / 2 ^ m
          have hd_eq : d = 2 ^ m * q := (Nat.mul_div_cancel' h2m_dvd).symm
          have hq_odd : q % 2 = 1 := by
            have hnd2 : ¬ (2 ∣ q) := not_dvd_div_padicVal (by decide) (by omega)
            by_cases he : q % 2 = 0
            · exact absurd ⟨q / 2, by omega⟩ hnd2
            · omega
          have hq_eq : q = 2 * (q / 2) + 1 := by omega
          obtain ⟨A, B, hAB⟩ := z2pow_one_one_two_pow m hm2
          have h2m_ge4 : 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm2
          have h4_2m : (4 : Int) ∣ ((2 ^ m : Nat) : Int) := by
            have hd4' : 2 ^ 2 ∣ 2 ^ m := Nat.pow_dvd_pow 2 hm2
            rcases hd4' with ⟨c, hc⟩; refine ⟨(c : Int), ?_⟩
            have := congrArg (Nat.cast (R := Int)) hc; simp only [Int.natCast_mul] at this; exact this
          have hpow_d : z2pow ⟨1, 1⟩ d = z2pow (z2pow ⟨1, 1⟩ (2 ^ m)) (2 * (q / 2) + 1) := by
            rw [z2pow_mul_exp, ← hq_eq, ← hd_eq]
          rw [hpow_d, hAB, show ((2 ^ (m + 1) : Nat) : Int) = 2 * ((2 ^ m : Nat) : Int) by
            rw [Nat.pow_succ, Int.natCast_mul]; grind]
          obtain ⟨A', B', hA'B'⟩ := z2pow_two_adic_odd ((2 ^ m : Nat) : Int) A B (q / 2)
          rw [hA'B']
          let T : Int := ((2 ^ m : Nat) : Int)
          have hT_pos : 4 ≤ T := by dsimp only [T]; omega
          rcases h4_2m with ⟨T', hT'⟩
          rcases hc0 with rfl | rfl
          · simp only [z2mul]
            constructor
            · intro h1
              have hfac : T * (2 * (A' + B') + 1) = 0 := by dsimp only [T]; grind
              rcases Int.mul_eq_zero.mp hfac with h0 | h0 <;> omega
            · intro hm1
              have h4 : (2 : Int) + T * (2 * (A' + B') + 1) = 0 := by dsimp only [T]; grind
              dsimp only [T] at h4; rw [hT', Int.mul_assoc] at h4; omega
          · simp only [z2mul]
            constructor
            · intro h1
              have hfac : T * (2 * (A' - 5 * B' - 3) + 1) = 0 := by dsimp only [T]; grind
              rcases Int.mul_eq_zero.mp hfac with h0 | h0 <;> omega
            · intro hm1
              have h4 : (2 : Int) + T * (2 * (A' - 5 * B' - 3) + 1) = 0 := by dsimp only [T]; grind
              dsimp only [T] at h4; rw [hT', Int.mul_assoc] at h4; omega
        have hk_mod4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
        rcases hk_mod4 with h1 | h3
        · have hk_eq : k = 1 + (k - 1) := by omega
          have hpow_k : z2pow ⟨1, 1⟩ k = z2mul ⟨1, 1⟩ (z2pow ⟨1, 1⟩ (k - 1)) := by
            conv => lhs; rw [hk_eq, z2pow_add]
            rfl
          have ⟨h1', hm1'⟩ := h2adic_kill (k - 1) (by omega) ⟨(k - 1) / 4, by omega⟩ ⟨1, 1⟩ (Or.inl rfl)
          rw [← hpow_k] at h1' hm1'
          rcases hpow_b_pm with hb | hb <;> contradiction
        · have hk_ge7 : 7 ≤ k := by omega
          have hk_eq : k = 3 + (k - 3) := by omega
          have h3eq : z2pow ⟨1, 1⟩ 3 = ⟨-5, 1⟩ := by decide
          have hpow_k : z2pow ⟨1, 1⟩ k = z2mul ⟨-5, 1⟩ (z2pow ⟨1, 1⟩ (k - 3)) := by
            conv => lhs; rw [hk_eq, z2pow_add]
            rw [h3eq]
          have ⟨h1', hm1'⟩ := h2adic_kill (k - 3) (by omega) ⟨(k - 3) / 4, by omega⟩ ⟨-5, 1⟩ (Or.inr rfl)
          rw [← hpow_k] at h1' hm1'
          rcases hpow_b_pm with hb | hb <;> contradiction
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **THEOREM 2E (`k = 3` Branch 4 Min-Side Forced Prime `p ≥ 11`, `p ≡ 1, 3 (mod 8)` — ZERO Minimality!):**
    In Branch 4 of `k = 3`:
    1. `∀ k, 4*V' + 3 ≠ 3^k` (Ramanujan–Nagell obstruction!);
    2. `4*V' + 3` is NEVER an even power, NEVER a cube, NEVER a `m`-th power (`m % 8 ∈ {5, 7}`), NEVER an `11, 17, 19`-th power;
    3. **`∃ p, IsPrime p ∧ p ∣ (4*V' + 3) ∧ p ≠ 3 ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧ 11 ≤ p ∧ p ^ 2 ∣ (4*V' + 3)`**! -/
theorem branch4_Q1_not_power_and_forced_prime_ge11 (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (hVw : V' = w * (w + 1)) (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2) :
    (∀ k : Nat, 4 * V' + 3 ≠ 3 ^ k) ∧
    (∀ y : Nat,
      (∀ r : Nat, 1 ≤ r → 4 * V' + 3 ≠ y ^ (2 * r)) ∧
      4 * V' + 3 ≠ y ^ 3 ∧
      (∀ m : Nat, (m % 8 = 5 ∨ m % 8 = 7) → 4 * V' + 3 ≠ y ^ m) ∧
      4 * V' + 3 ≠ y ^ 11 ∧ 4 * V' + 3 ≠ y ^ 17 ∧ 4 * V' + 3 ≠ y ^ 19) ∧
    (∃ p : Nat, IsPrime p ∧ p ∣ (4 * V' + 3) ∧ p ≠ 3 ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧ 11 ≤ p ∧ p ^ 2 ∣ (4 * V' + 3)) := by
  have ⟨_, _, _, hw23, _⟩ :=
    cube_branch4_eisenstein_3full_and_thue W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨hQ_eq, _, _, hmod8, h2full⟩ :=
    branch4_Q1_2full_away3_and_mod8_primes W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V h4V1
  have hnot3k : ∀ k : Nat, 4 * V' + 3 ≠ 3 ^ k := fun k hk => by
    rw [hQ_eq] at hk
    rcases (ramanujan_nagell_sq_add_two_eq_three_pow (2 * w + 1) k).mp hk with ⟨h1, _⟩ | ⟨h5, _⟩ <;> omega
  have hnotpow : ∀ y : Nat,
      (∀ r : Nat, 1 ≤ r → 4 * V' + 3 ≠ y ^ (2 * r)) ∧
      4 * V' + 3 ≠ y ^ 3 ∧
      (∀ m : Nat, (m % 8 = 5 ∨ m % 8 = 7) → 4 * V' + 3 ≠ y ^ m) ∧
      4 * V' + 3 ≠ y ^ 11 ∧ 4 * V' + 3 ≠ y ^ 17 ∧ 4 * V' + 3 ≠ y ^ 19 := fun y => by
    have ⟨hev, hm8, h11, h17, h19⟩ := sq_add_two_ne_prime_pow_mod8_and_small (2 * w + 1) y
    refine ⟨fun r hr h => hev r hr (by rwa [← hQ_eq]),
            fun h => by
              rw [hQ_eq] at h
              have ⟨h5, _⟩ := (fermat_euler_1770_sq_add_two_eq_cube (2 * w + 1) y).mp h
              omega,
            fun m hm h => hm8 m hm (by rwa [← hQ_eq]),
            fun h => h11 (by rwa [← hQ_eq]),
            fun h => h17 (by rwa [← hQ_eq]),
            fun h => h19 (by rwa [← hQ_eq])⟩
  refine ⟨hnot3k, hnotpow, ?_⟩
  let e := padicVal 3 (4 * V' + 3)
  have h3e_dvd : 3 ^ e ∣ (4 * V' + 3) := padicVal_pow_dvd (by decide) (by omega)
  let M := (4 * V' + 3) / 3 ^ e
  have hQ_fac : 4 * V' + 3 = 3 ^ e * M := (Nat.mul_div_cancel' h3e_dvd).symm
  have hnd3M : ¬ (3 ∣ M) := not_dvd_div_padicVal (by decide) (by omega)
  have hM_ge2 : 2 ≤ M := by
    by_cases hM1 : M ≤ 1
    · exfalso
      by_cases hM0 : M = 0
      · rw [hM0, Nat.mul_zero] at hQ_fac; omega
      · have hM_eq1 : M = 1 := Nat.le_antisymm hM1 (Nat.pos_of_ne_zero hM0)
        rw [hM_eq1, Nat.mul_one] at hQ_fac
        exact hnot3k e hQ_fac
    · omega
  obtain ⟨p, hp, hpM⟩ := exists_isPrime_dvd M hM_ge2
  have hp_ne3 : p ≠ 3 := fun h3 => hnd3M (by rwa [← h3])
  have hpQ : p ∣ (4 * V' + 3) := by rw [hQ_fac]; exact Nat.dvd_trans hpM (Nat.dvd_mul_left _ _)
  have ⟨hp2, hp11⟩ := h2full p hp hpQ hp_ne3
  exact ⟨p, hp, hpQ, hp_ne3, hmod8 p hp hpQ, hp11, hp2⟩

/-! ## Round 23, Section 3: Exact Two-Sided Conductor Prime Transfer & Unconditional Bounds — ZERO Minimality! (Theorems 3A–3C) -/

private theorem branch4_max_side_engine {w a g i a_s d_s m_s : Nat}
    (hw23 : 23 ≤ w) (hnd3U : ¬ (3 ∣ (w ^ 2 + w + 1)))
    (hp_mod6 : ∀ p : Nat, IsPrime p → p ∣ w ^ 2 + w + 1 → p % 6 = 1)
    (hcopUP : ∀ p : Nat, IsPrime p → p ∣ (w ^ 2 + w + 1) → p ∣ (2 * w + 1) → False)
    (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hcop : Nat.Coprime g i)
    (ha_s : 0 < a_s) (hd_s : 0 < d_s) (hm_s : 0 < m_s)
    (hgu : a_s * d_s ^ 2 = g * (a * g * i))
    (hUeq : w ^ 2 + w + 1 = a_s * m_s ^ 2)
    (hn_eq : a ^ 3 * g ^ 4 * i ^ 5 = (w ^ 2 + w + 1) * ((2 * w + 1) ^ 2) ^ 2) :
    rad (2 * w + 1) ∣ d_s ∧
    (∀ p : Nat, IsPrime p → p ∣ (2 * w + 1) →
      p ∣ d_s ∧ padicVal p (Nat.gcd g d_s) + 2 * padicVal p (2 * w + 1) = 3 * padicVal p d_s + padicVal p (Nat.gcd i d_s)) ∧
    (Squarefree a_s → ∀ p : Nat, IsPrime p → p ∣ (w ^ 2 + w + 1) →
      (padicVal p (w ^ 2 + w + 1) = 4 ∨ 6 ≤ padicVal p (w ^ 2 + w + 1)) →
      p ∣ d_s ∧ ¬ (p ∣ (2 * w + 1)) ∧ p % 6 = 1 ∧ 7 ≤ p ∧ 49 * (2 * w + 1) ≤ d_s ^ 2) := by
  have hU_pos : 0 < w ^ 2 + w + 1 := by omega
  have hP_pos : 0 < (2 * w + 1) ^ 2 := Nat.pow_pos (by omega)
  have hpadic_P : ∀ p : Nat, IsPrime p → p ∣ (2 * w + 1) →
      p ∣ d_s ∧ padicVal p (Nat.gcd g d_s) + 2 * padicVal p (2 * w + 1) = 3 * padicVal p d_s + padicVal p (Nat.gcd i d_s) := by
    intro p hp hp2w
    have hndU : ¬ (p ∣ (w ^ 2 + w + 1)) := fun hpU => hcopUP p hp hpU hp2w
    have hex := cheb_side_padic_exact_of_not_dvd hp ha hg hi hcop ha_s hd_s hm_s hU_pos hP_pos hgu hUeq hn_eq hndU
    have hpP : p ∣ (2 * w + 1) ^ 2 := Nat.dvd_trans hp2w ⟨2 * w + 1, by rw [Nat.pow_succ, Nat.pow_one]⟩
    have hpd := hex.2.2 hpP
    have hval := hex.1
    rw [padicVal_pow hp (by omega) 2] at hval
    exact ⟨hpd, hval⟩
  have hrad_dvd : rad (2 * w + 1) ∣ d_s := by
    have hR := rad_basic_props (by omega : 0 < 2 * w + 1)
    apply dvd_of_forall_padicVal_le _ _ hR.1 hd_s
    intro p hp
    rw [hR.2.2.2.2 p hp]
    by_cases hp2w : p ∣ (2 * w + 1)
    · rw [if_pos hp2w]
      exact (padicVal_pos_iff_dvd hp.1 hd_s).mpr (hpadic_P p hp hp2w).1
    · rw [if_neg hp2w]; omega
  refine ⟨hrad_dvd, hpadic_P, ?_⟩
  intro has_sf p hp hpU hE
  have hnd2w : ¬ (p ∣ (2 * w + 1)) := fun hp2w => hcopUP p hp hpU hp2w
  have hndP : ¬ (p ∣ (2 * w + 1) ^ 2) := fun hpP => hnd2w (isPrime_dvd_pow hp hpP)
  have hE_eq : padicVal p (w ^ 2 + w + 1) = 3 * padicVal p a + 4 * padicVal p g + 5 * padicVal p i := by
    have hL : padicVal p (a ^ 3 * g ^ 4 * i ^ 5) = 3 * padicVal p a + 4 * padicVal p g + 5 * padicVal p i := by
      rw [padicVal_mul hp (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hg.1)) (Nat.pow_pos hi.1),
          padicVal_mul hp (Nat.pow_pos ha) (Nat.pow_pos hg.1),
          padicVal_pow hp ha 3, padicVal_pow hp hg.1 4, padicVal_pow hp hi.1 5]
    have hR : padicVal p ((w ^ 2 + w + 1) * ((2 * w + 1) ^ 2) ^ 2) = padicVal p (w ^ 2 + w + 1) := by
      rw [padicVal_mul hp hU_pos (Nat.pow_pos hP_pos), padicVal_pow hp hP_pos 2, padicVal_eq_zero_of_not_dvd hndP]; omega
    rw [← hR, ← hn_eq, hL]
  have hU_m : padicVal p (w ^ 2 + w + 1) = padicVal p a_s + 2 * padicVal p m_s := by
    rw [hUeq, padicVal_mul hp ha_s (Nat.pow_pos hm_s), padicVal_pow hp hm_s 2]
  have hgu_v : padicVal p a_s + 2 * padicVal p d_s = padicVal p a + 2 * padicVal p g + padicVal p i := by
    have hL : padicVal p (a_s * d_s ^ 2) = padicVal p a_s + 2 * padicVal p d_s := by
      rw [padicVal_mul hp ha_s (Nat.pow_pos hd_s), padicVal_pow hp hd_s 2]
    have hR : padicVal p (g * (a * g * i)) = padicVal p a + 2 * padicVal p g + padicVal p i := by
      rw [padicVal_mul hp hg.1 (Nat.mul_pos (Nat.mul_pos ha hg.1) hi.1),
          padicVal_mul hp (Nat.mul_pos ha hg.1) hi.1, padicVal_mul hp ha hg.1]; omega
    rw [← hL, hgu, hR]
  have hvg : padicVal p g ≤ 1 := squarefree_padicVal_le_one hg hp
  have hvi : padicVal p i ≤ 1 := squarefree_padicVal_le_one hi hp
  have hvas : padicVal p a_s ≤ 1 := squarefree_padicVal_le_one has_sf hp
  have hgi0 : padicVal p g = 0 ∨ padicVal p i = 0 := coprime_padicVal_zero hcop hp
  have hvd1 : 1 ≤ padicVal p d_s := by
    rcases hE with h4 | h6 <;> rcases hgi0 with hg0 | hi0 <;> omega
  have hpd : p ∣ d_s := (padicVal_pos_iff_dvd hp.1 hd_s).mp hvd1
  have hp6 : p % 6 = 1 := hp_mod6 p hp hpU
  have hp7 : 7 ≤ p := by have := hp.1; omega
  -- Prove p^4 * (2*w + 1)^2 ∣ d_s^4 ⇒ p^2 * (2*w + 1) ≤ d_s^2 ⇒ 49 * (2*w + 1) ≤ d_s^2!
  have hdvd4 : p ^ 4 * (2 * w + 1) ^ 2 ∣ d_s ^ 4 := by
    apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos (Nat.pow_pos (isPrime_pos hp)) hP_pos) (Nat.pow_pos hd_s)
    intro q hq
    rw [padicVal_mul hq (Nat.pow_pos (isPrime_pos hp)) hP_pos,
        padicVal_pow hq (isPrime_pos hp) 4, padicVal_pow hq (by omega) 2, padicVal_pow hq hd_s 4]
    by_cases hqp : q = p
    · subst hqp
      rw [padicVal_self hp.1, padicVal_eq_zero_of_not_dvd hnd2w]; omega
    · have hvp0 : padicVal q p = 0 := padicVal_eq_zero_of_not_dvd (fun h => hqp (isPrime_eq_of_dvd hq hp h))
      rw [hvp0]
      by_cases hq2w : q ∣ (2 * w + 1)
      · have hval := (hpadic_P q hq hq2w).2
        have hqi : padicVal q (Nat.gcd i d_s) ≤ padicVal q d_s := padicVal_le_of_dvd hq.1 (Nat.gcd_pos_of_pos_left d_s hi.1) hd_s (Nat.gcd_dvd_right i d_s)
        omega
      · rw [padicVal_eq_zero_of_not_dvd hq2w]; omega
  have hle4 : (p ^ 2 * (2 * w + 1)) ^ 2 ≤ (d_s ^ 2) ^ 2 := by
    have hL : (p ^ 2 * (2 * w + 1)) ^ 2 = p ^ 4 * (2 * w + 1) ^ 2 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have hR : (d_s ^ 2) ^ 2 = d_s ^ 4 := by rw [← Nat.pow_mul]
    rw [hL, hR]; exact Nat.le_of_dvd (Nat.pow_pos hd_s) hdvd4
  have hp2_le : p ^ 2 * (2 * w + 1) ≤ d_s ^ 2 := by
    by_cases hgt : d_s ^ 2 < p ^ 2 * (2 * w + 1)
    · have := Nat.pow_lt_pow_left hgt (by omega : 2 ≠ 0); omega
    · omega
  have h49_le : 49 * (2 * w + 1) ≤ d_s ^ 2 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp7 2)) hp2_le
  exact ⟨hpd, hnd2w, hp6, hp7, h49_le⟩

/-- **THEOREM 3A (`k = 3` Branch 4 Max-Side Exact `p`-adic Transfer & 7× Maximal-Order Conductor Boost — ZERO Minimality!):**
    1. `rad (2*w + 1) ∣ d_max`, and for every prime `p ∣ (2*w + 1)`:
       `p ∣ d_max` and `v_p(g_max1) + 2*v_p(2*w + 1) = 3*v_p(d_max) + v_p(i_max1)`;
    2. Whenever `a_max` is squarefree and `∃ p ∣ (w²+w+1)` with `v_p(w²+w+1) = 4 ∨ 6 ≤ v_p(w²+w+1)`:
       `p ∣ d_max ∧ ¬(p ∣ 2*w+1) ∧ p % 6 = 1 ∧ 7 ≤ p` AND **`49 * (2*w + 1) ≤ d_max²`** (exact 7× boost!!)! -/
theorem branch4_max_side_exact_padic_and_new_prime_transfer (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (hVw : V' = w * (w + 1)) (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2) :
    (W.σ = 1 →
      rad (2 * w + 1) ∣ da ∧
      (∀ p : Nat, IsPrime p → p ∣ (2 * w + 1) →
        p ∣ da ∧ padicVal p (Nat.gcd W.g da) + 2 * padicVal p (2 * w + 1) = 3 * padicVal p da + padicVal p (Nat.gcd W.i da)) ∧
      (Squarefree a' → ∀ p : Nat, IsPrime p → p ∣ (w ^ 2 + w + 1) →
        (padicVal p (w ^ 2 + w + 1) = 4 ∨ 6 ≤ padicVal p (w ^ 2 + w + 1)) →
        p ∣ da ∧ ¬ (p ∣ (2 * w + 1)) ∧ p % 6 = 1 ∧ 7 ≤ p ∧ 49 * (2 * w + 1) ≤ da ^ 2)) ∧
    (W.σ = -1 →
      rad (2 * w + 1) ∣ db ∧
      (∀ p : Nat, IsPrime p → p ∣ (2 * w + 1) →
        p ∣ db ∧ padicVal p (Nat.gcd W.h db) + 2 * padicVal p (2 * w + 1) = 3 * padicVal p db + padicVal p (Nat.gcd W.j db)) ∧
      (Squarefree b' → ∀ p : Nat, IsPrime p → p ∣ (w ^ 2 + w + 1) →
        (padicVal p (w ^ 2 + w + 1) = 4 ∨ 6 ≤ padicVal p (w ^ 2 + w + 1)) →
        p ∣ db ∧ ¬ (p ∣ (2 * w + 1)) ∧ p % 6 = 1 ∧ 7 ≤ p ∧ 49 * (2 * w + 1) ≤ db ^ 2)) := by
  have ⟨_, hp_mod6, _, hw23, _⟩ :=
    cube_branch4_eisenstein_3full_and_thue W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  obtain ⟨V1, m, l, hV1, hm, hl, hε1, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; dsimp only at hεx; omega
  subst hV_eq
  have hP1 : (chebP (V1 : Int) 1).natAbs = 4 * V1 + 1 := by
    have hI : (((chebP (V1 : Int) 1).natAbs : Nat) : Int) = ((4 * V1 + 1 : Nat) : Int) := by
      rw [chebP_natAbs_eq hV1 1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hI
  rw [hP1] at hdata
  have hU_eq : V1 + 1 = w ^ 2 + w + 1 := by
    rw [hVw]; have hI : ((w * (w + 1) + 1 : Nat) : Int) = ((w ^ 2 + w + 1 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    exact Int.ofNat.inj hI
  have h3V : 3 ∣ V1 := Nat.dvd_trans (by decide : 3 ∣ 24) h24V
  have hnd3U : ¬ (3 ∣ (w ^ 2 + w + 1)) := fun h3U => by
    rw [← hU_eq] at h3U; rcases h3V with ⟨c1, hc1⟩; rcases h3U with ⟨c2, hc2⟩; omega
  have hcopUP : ∀ p : Nat, IsPrime p → p ∣ (w ^ 2 + w + 1) → p ∣ (2 * w + 1) → False := by
    intro p hp hpU hp2w
    have hpP : p ∣ (4 * V1 + 1) := by rw [h4V1]; exact Nat.dvd_trans hp2w ⟨2 * w + 1, by rw [Nat.pow_succ, Nat.pow_one]⟩
    have hp3 : p ∣ 3 := by rw [← hP1] at hpP; rw [← hU_eq] at hpU; exact chebP_gcd_dvd hV1 hpU hpP
    have hp_eq3 : p = 3 := isPrime_eq_of_dvd hp isPrime_three hp3
    rw [hp_eq3] at hpU; exact hnd3U hpU
  constructor
  · intro hσ1
    rcases hdata with ⟨_, hU, _, hn1, _⟩ | ⟨hσm1, _, _, _, _⟩
    · rw [hU_eq] at hU; rw [hU_eq, h4V1] at hn1
      exact branch4_max_side_engine hw23 hnd3U hp_mod6 hcopUP W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm ha'_eq hU hn1
    · omega
  · intro hσm1
    rcases hdata with ⟨hσ1, _, _, _, _⟩ | ⟨_, hU, _, hn2, _⟩
    · omega
    · rw [hU_eq] at hU; rw [hU_eq, h4V1] at hn2
      exact branch4_max_side_engine hw23 hnd3U hp_mod6 hcopUP W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl hb'_eq hU hn2

private theorem branch4_min_side_engine {V' a h j b_s d_s l_s : Nat}
    (hV' : 1 ≤ V') (h3V : 3 ∣ V')
    (hcopVQ : ∀ p : Nat, IsPrime p → p ∣ V' → p ∣ (4 * V' + 3) → p = 3)
    (hforced : ∃ p : Nat, IsPrime p ∧ p ∣ (4 * V' + 3) ∧ p ≠ 3 ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧ 11 ≤ p ∧ p ^ 2 ∣ (4 * V' + 3))
    (ha : 0 < a) (hh : Squarefree h) (hj : Squarefree j) (hcop : Nat.Coprime h j)
    (hb_s : 0 < b_s) (hd_s : 0 < d_s) (hl_s : 0 < l_s)
    (hhv : b_s * d_s ^ 2 = h * (a * h * j))
    (hVeq : V' = b_s * l_s ^ 2)
    (hn_eq : a ^ 3 * h ^ 4 * j ^ 5 = V' * (4 * V' + 3) ^ 2) :
    let h1 := Nat.gcd h d_s
    let j1 := Nat.gcd j d_s
    h1 * (4 * V' + 3) ∣ 9 * j1 * d_s ^ 3 ∧
    ((9 ∣ V' ∨ ¬ (9 ∣ (4 * V' + 3))) → h1 * (4 * V' + 3) ∣ 3 * j1 * d_s ^ 3) ∧
    (∀ p : Nat, IsPrime p → p ∣ (4 * V' + 3) → p ≠ 3 →
      p ∣ d_s ∧ padicVal p h1 + padicVal p (4 * V' + 3) = 3 * padicVal p d_s + padicVal p j1) ∧
    (∃ p : Nat, IsPrime p ∧ p ∣ (4 * V' + 3) ∧ p ≠ 3 ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧ 11 ≤ p ∧ p ∣ d_s) ∧
    11 ≤ d_s ∧
    4 * V' + 3 ≤ 9 * d_s ^ 4 ∧
    4 * h1 ^ 4 * (a * h * j) ^ 3 < 729 * d_s ^ 10 ∧
    ((9 ∣ V' ∨ ¬ (9 ∣ (4 * V' + 3))) →
      4 * V' + 3 ≤ 3 * d_s ^ 4 ∧ 4 * h1 ^ 4 * (a * h * j) ^ 3 < 27 * d_s ^ 10) ∧
    (Squarefree b_s → ∀ p : Nat, IsPrime p → p ∣ V' → p ≠ 3 →
      (padicVal p V' = 4 ∨ 6 ≤ padicVal p V') → p ∣ d_s ∧ ¬ (p ∣ (4 * V' + 3))) := by
  intro h1 j1
  have hQ_pos : 0 < 4 * V' + 3 := by omega
  have hh1_pos : 0 < h1 := Nat.gcd_pos_of_pos_left d_s hh.1
  have hj1_pos : 0 < j1 := Nat.gcd_pos_of_pos_left d_s hj.1
  have hhj_le : h1 * j1 ≤ d_s :=
    Nat.le_of_dvd hd_s (side_g1_i1_g2_props ha hh hj hcop hb_s hd_s hhv).2.2.2.2.1
  have hpadic_ne3 : ∀ p : Nat, IsPrime p → p ∣ (4 * V' + 3) → p ≠ 3 →
      p ∣ d_s ∧ padicVal p h1 + padicVal p (4 * V' + 3) = 3 * padicVal p d_s + padicVal p j1 := by
    intro p hp hpQ hp_ne3
    have hndV : ¬ (p ∣ V') := fun hpV => hp_ne3 (hcopVQ p hp hpV hpQ)
    have hex := cheb_side_padic_exact_of_not_dvd hp ha hh hj hcop hb_s hd_s hl_s (by omega) hQ_pos hhv hVeq hn_eq hndV
    exact ⟨hex.2.2 hpQ, hex.1⟩
  -- Exact 3-adic valuation analysis at p = 3!
  have h3_ineq : padicVal 3 h1 + padicVal 3 (4 * V' + 3) ≤ 3 * padicVal 3 d_s + padicVal 3 j1 + 2 ∧
      ((9 ∣ V' ∨ ¬ (9 ∣ (4 * V' + 3))) →
        padicVal 3 h1 + padicVal 3 (4 * V' + 3) ≤ 3 * padicVal 3 d_s + padicVal 3 j1 + 1) := by
    have hv3_h1_le : padicVal 3 h1 ≤ padicVal 3 d_s := padicVal_le_of_dvd (by decide) hh1_pos hd_s (Nat.gcd_dvd_right h d_s)
    have hv3_Q_of_9V : 9 ∣ V' → padicVal 3 (4 * V' + 3) = 1 := fun ⟨c, hc⟩ => by
      have h3Q : 3 ∣ (4 * V' + 3) := ⟨12 * c + 1, by omega⟩
      have hnd9Q : ¬ (9 ∣ (4 * V' + 3)) := fun ⟨k, hk⟩ => by omega
      have hge1 : 1 ≤ padicVal 3 (4 * V' + 3) := (padicVal_pos_iff_dvd (by decide) hQ_pos).mpr h3Q
      have hlt2 : ¬ (2 ≤ padicVal 3 (4 * V' + 3)) := fun h2 => hnd9Q ((le_padicVal_iff_pow_dvd (by decide) hQ_pos).mp h2)
      omega
    have hv3_Q_of_nd9 : ¬ (9 ∣ (4 * V' + 3)) → padicVal 3 (4 * V' + 3) ≤ 1 := fun hnd9 => by
      by_cases h2 : 2 ≤ padicVal 3 (4 * V' + 3)
      · exact absurd ((le_padicVal_iff_pow_dvd (by decide) hQ_pos).mp h2) hnd9
      · omega
    have hsharp1 : (9 ∣ V' ∨ ¬ (9 ∣ (4 * V' + 3))) →
        padicVal 3 h1 + padicVal 3 (4 * V' + 3) ≤ 3 * padicVal 3 d_s + padicVal 3 j1 + 1 := by
      rintro (h9V | hnd9Q)
      · have := hv3_Q_of_9V h9V; omega
      · have := hv3_Q_of_nd9 hnd9Q; omega
    refine ⟨?_, hsharp1⟩
    by_cases h9V : 9 ∣ V'
    · have := hsharp1 (Or.inl h9V); omega
    · -- v3(V') = 1 ⇒ v3(b_s) = 1, l_s coprime to 3, and 2*v3(Q) = 6*v3(d_s) + 2 - 2*v3(h) + 2*v3(j)!
      have hv3V : padicVal 3 V' = 1 := by
        have h1 : 1 ≤ padicVal 3 V' := (padicVal_pos_iff_dvd (by decide) (by omega)).mpr h3V
        have hlt2 : ¬ (2 ≤ padicVal 3 V') := fun h2 => h9V ((le_padicVal_iff_pow_dvd (by decide) (by omega)).mp h2)
        omega
      have hv3_bs_eq : padicVal 3 V' = padicVal 3 b_s + 2 * padicVal 3 l_s := by
        rw [hVeq, padicVal_mul isPrime_three hb_s (Nat.pow_pos hl_s), padicVal_pow isPrime_three hl_s 2]
      have hv3_bs : padicVal 3 b_s = 1 := by omega
      have hE1 : padicVal 3 V' + 2 * padicVal 3 (4 * V' + 3) = 3 * padicVal 3 a + 4 * padicVal 3 h + 5 * padicVal 3 j := by
        have hL : padicVal 3 (a ^ 3 * h ^ 4 * j ^ 5) = 3 * padicVal 3 a + 4 * padicVal 3 h + 5 * padicVal 3 j := by
          rw [padicVal_mul isPrime_three (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hh.1)) (Nat.pow_pos hj.1),
              padicVal_mul isPrime_three (Nat.pow_pos ha) (Nat.pow_pos hh.1),
              padicVal_pow isPrime_three ha 3, padicVal_pow isPrime_three hh.1 4, padicVal_pow isPrime_three hj.1 5]
        have hR : padicVal 3 (V' * (4 * V' + 3) ^ 2) = padicVal 3 V' + 2 * padicVal 3 (4 * V' + 3) := by
          rw [padicVal_mul isPrime_three (by omega) (Nat.pow_pos hQ_pos), padicVal_pow isPrime_three hQ_pos 2]
        rw [← hR, ← hn_eq, hL]
      have hE2 : padicVal 3 b_s + 2 * padicVal 3 d_s = padicVal 3 a + 2 * padicVal 3 h + padicVal 3 j := by
        have hL : padicVal 3 (b_s * d_s ^ 2) = padicVal 3 b_s + 2 * padicVal 3 d_s := by
          rw [padicVal_mul isPrime_three hb_s (Nat.pow_pos hd_s), padicVal_pow isPrime_three hd_s 2]
        have hR : padicVal 3 (h * (a * h * j)) = padicVal 3 a + 2 * padicVal 3 h + padicVal 3 j := by
          rw [padicVal_mul isPrime_three hh.1 (Nat.mul_pos (Nat.mul_pos ha hh.1) hj.1),
              padicVal_mul isPrime_three (Nat.mul_pos ha hh.1) hj.1, padicVal_mul isPrime_three ha hh.1]; omega
        rw [← hL, hhv, hR]
      have hvh : padicVal 3 h ≤ 1 := squarefree_padicVal_le_one hh isPrime_three
      have hvj : padicVal 3 j ≤ 1 := squarefree_padicVal_le_one hj isPrime_three
      have hvh1 : padicVal 3 h1 = min (padicVal 3 h) (padicVal 3 d_s) := padicVal_gcd (by decide) hh.1 hd_s
      have hvj1 : padicVal 3 j1 = min (padicVal 3 j) (padicVal 3 d_s) := padicVal_gcd (by decide) hj.1 hd_s
      omega
  have hdiv_of_c3 : ∀ c : Nat, padicVal 3 h1 + padicVal 3 (4 * V' + 3) ≤ 3 * padicVal 3 d_s + padicVal 3 j1 + c →
      h1 * (4 * V' + 3) ∣ (3 ^ c) * j1 * d_s ^ 3 := by
    intro c hc
    apply dvd_of_forall_padicVal_le _ _ (Nat.mul_pos hh1_pos hQ_pos)
      (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega : 0 < 3)) hj1_pos) (Nat.pow_pos hd_s))
    intro p hp
    rw [padicVal_mul hp hh1_pos hQ_pos,
        padicVal_mul hp (Nat.mul_pos (Nat.pow_pos (by omega : 0 < 3)) hj1_pos) (Nat.pow_pos hd_s),
        padicVal_mul hp (Nat.pow_pos (by omega : 0 < 3)) hj1_pos,
        padicVal_pow hp (by omega : 0 < 3) c, padicVal_pow hp hd_s 3]
    by_cases hp3 : p = 3
    · subst hp3; rw [padicVal_self (by decide)]; omega
    · by_cases hpQ : p ∣ (4 * V' + 3)
      · have hval := (hpadic_ne3 p hp hpQ hp3).2; omega
      · rw [padicVal_eq_zero_of_not_dvd hpQ]
        have hh1_d := padicVal_le_of_dvd hp.1 hh1_pos hd_s (Nat.gcd_dvd_right h d_s)
        omega
  have hdvd9 : h1 * (4 * V' + 3) ∣ 9 * j1 * d_s ^ 3 := hdiv_of_c3 2 h3_ineq.1
  have hdvd3 : (9 ∣ V' ∨ ¬ (9 ∣ (4 * V' + 3))) → h1 * (4 * V' + 3) ∣ 3 * j1 * d_s ^ 3 := fun hc => by
    have := hdiv_of_c3 1 (h3_ineq.2 hc); simpa only [Nat.pow_one] using this
  have hbounds_of_dvd : ∀ c3 : Nat, 0 < c3 → h1 * (4 * V' + 3) ∣ c3 * j1 * d_s ^ 3 →
      4 * V' + 3 ≤ c3 * d_s ^ 4 ∧ 4 * h1 ^ 4 * (a * h * j) ^ 3 < c3 ^ 3 * d_s ^ 10 := by
    intro c3 hc3 hdvd
    have hle : h1 * (4 * V' + 3) ≤ c3 * j1 * d_s ^ 3 :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hc3 hj1_pos) (Nat.pow_pos hd_s)) hdvd
    have hj1_d : j1 ≤ d_s := Nat.le_of_dvd hd_s (Nat.gcd_dvd_right j d_s)
    have hQ_le : 4 * V' + 3 ≤ c3 * d_s ^ 4 := by
      calc 4 * V' + 3 = 1 * (4 * V' + 3) := (Nat.one_mul _).symm
        _ ≤ h1 * (4 * V' + 3) := Nat.mul_le_mul_right _ hh1_pos
        _ ≤ c3 * j1 * d_s ^ 3 := hle
        _ ≤ c3 * d_s * d_s ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c3 hj1_d)
        _ = c3 * d_s ^ 4 := by rw [Nat.mul_assoc, Nat.pow_succ d_s 3, Nat.mul_comm d_s (d_s ^ 3)]
    have h6 : h1 ^ 4 * (4 * V' + 3) ^ 3 ≤ c3 ^ 3 * j1 ^ 2 * d_s ^ 10 := by
      have h3 := Nat.pow_le_pow_left hle 3
      rw [Nat.mul_pow h1 (4 * V' + 3) 3, Nat.mul_pow (c3 * j1) (d_s ^ 3) 3,
          Nat.mul_pow c3 j1 3, ← Nat.pow_mul d_s 3 3] at h3
      have hmul := Nat.mul_le_mul_left h1 h3
      have hh4 : h1 * h1 ^ 3 = h1 ^ 4 := by rw [Nat.pow_succ h1 3, Nat.mul_comm]
      have hj3 : j1 ^ 3 = j1 ^ 2 * j1 := by rw [Nat.pow_succ j1 2]
      have hd10 : d_s * d_s ^ 9 = d_s ^ 10 := by rw [Nat.pow_succ d_s 9, Nat.mul_comm]
      calc h1 ^ 4 * (4 * V' + 3) ^ 3 = h1 * (h1 ^ 3 * (4 * V' + 3) ^ 3) := by rw [← Nat.mul_assoc, hh4]
        _ ≤ h1 * (c3 ^ 3 * j1 ^ 3 * d_s ^ 9) := hmul
        _ = c3 ^ 3 * j1 ^ 2 * ((h1 * j1) * d_s ^ 9) := by rw [hj3]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ c3 ^ 3 * j1 ^ 2 * (d_s * d_s ^ 9) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hhj_le)
        _ = c3 ^ 3 * j1 ^ 2 * d_s ^ 10 := by rw [hd10]
    have hj2v3 : j1 ^ 2 * (a * h * j) ^ 3 ≤ V' * (4 * V' + 3) ^ 2 := by
      have hj_le : j1 ≤ j := Nat.le_of_dvd hj.1 (Nat.gcd_dvd_left j d_s)
      have hn_ge : j ^ 2 * (a * h * j) ^ 3 ≤ a ^ 3 * h ^ 4 * j ^ 5 := by
        have h1' : j ^ 2 * (a * h * j) ^ 3 * 1 ≤ j ^ 2 * (a * h * j) ^ 3 * h := Nat.mul_le_mul_left _ hh.1
        have hEq : j ^ 2 * (a * h * j) ^ 3 * h = a ^ 3 * h ^ 4 * j ^ 5 := by
          have hI : ((j ^ 2 * (a * h * j) ^ 3 * h : Nat) : Int) = ((a ^ 3 * h ^ 4 * j ^ 5 : Nat) : Int) := by
            simp only [Int.natCast_mul, Int.natCast_pow]; grind
          exact Int.ofNat.inj hI
        omega
      calc j1 ^ 2 * (a * h * j) ^ 3 ≤ j ^ 2 * (a * h * j) ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hj_le 2)
        _ ≤ a ^ 3 * h ^ 4 * j ^ 5 := hn_ge
        _ = V' * (4 * V' + 3) ^ 2 := hn_eq
    have hlt10 : 4 * h1 ^ 4 * (a * h * j) ^ 3 < c3 ^ 3 * d_s ^ 10 := by
      have hsc : j1 ^ 2 * (4 * h1 ^ 4 * (a * h * j) ^ 3) < j1 ^ 2 * (c3 ^ 3 * d_s ^ 10) := by
        have hstrict : h1 ^ 4 * ((4 * V') * (4 * V' + 3) ^ 2) < h1 ^ 4 * ((4 * V' + 3) * (4 * V' + 3) ^ 2) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hQ_pos)) (Nat.pow_pos hh1_pos)
        have hcube : (4 * V' + 3) * (4 * V' + 3) ^ 2 = (4 * V' + 3) ^ 3 := by
          rw [Nat.pow_succ (4 * V' + 3) 2, Nat.mul_comm]
        rw [hcube] at hstrict
        calc j1 ^ 2 * (4 * h1 ^ 4 * (a * h * j) ^ 3)
            = h1 ^ 4 * (4 * (j1 ^ 2 * (a * h * j) ^ 3)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ h1 ^ 4 * (4 * (V' * (4 * V' + 3) ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hj2v3)
          _ = h1 ^ 4 * ((4 * V') * (4 * V' + 3) ^ 2) := by rw [Nat.mul_assoc 4]
          _ < h1 ^ 4 * (4 * V' + 3) ^ 3 := hstrict
          _ ≤ c3 ^ 3 * j1 ^ 2 * d_s ^ 10 := h6
          _ = j1 ^ 2 * (c3 ^ 3 * d_s ^ 10) := by simp only [Nat.mul_assoc, Nat.mul_comm]
      exact Nat.lt_of_mul_lt_mul_left hsc
    exact ⟨hQ_le, hlt10⟩
  have ⟨p0, hp0, hp0Q, hp0_ne3, hp0m8, hp0_11, _⟩ := hforced
  have hp0d : p0 ∣ d_s := (hpadic_ne3 p0 hp0 hp0Q hp0_ne3).1
  have hd11 : 11 ≤ d_s := Nat.le_trans hp0_11 (Nat.le_of_dvd hd_s hp0d)
  have ⟨hQ9, h10_9⟩ := hbounds_of_dvd 9 (by decide) hdvd9
  refine ⟨hdvd9, hdvd3, hpadic_ne3, ⟨p0, hp0, hp0Q, hp0_ne3, hp0m8, hp0_11, hp0d⟩, hd11, hQ9, h10_9, ?_, ?_⟩
  · intro hcond
    have ⟨hQ3, h10_3⟩ := hbounds_of_dvd 3 (by decide) (hdvd3 hcond)
    exact ⟨hQ3, h10_3⟩
  · intro hbs_sf p hp hpV hp_ne3 hE
    have hndQ : ¬ (p ∣ (4 * V' + 3)) := fun hpQ => hp_ne3 (hcopVQ p hp hpV hpQ)
    have hE_eq : padicVal p V' = 3 * padicVal p a + 4 * padicVal p h + 5 * padicVal p j := by
      have hL : padicVal p (a ^ 3 * h ^ 4 * j ^ 5) = 3 * padicVal p a + 4 * padicVal p h + 5 * padicVal p j := by
        rw [padicVal_mul hp (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hh.1)) (Nat.pow_pos hj.1),
            padicVal_mul hp (Nat.pow_pos ha) (Nat.pow_pos hh.1),
            padicVal_pow hp ha 3, padicVal_pow hp hh.1 4, padicVal_pow hp hj.1 5]
      have hR : padicVal p (V' * (4 * V' + 3) ^ 2) = padicVal p V' := by
        rw [padicVal_mul hp (by omega) (Nat.pow_pos hQ_pos), padicVal_pow hp hQ_pos 2, padicVal_eq_zero_of_not_dvd hndQ]; omega
      rw [← hR, ← hn_eq, hL]
    have hV_l : padicVal p V' = padicVal p b_s + 2 * padicVal p l_s := by
      rw [hVeq, padicVal_mul hp hb_s (Nat.pow_pos hl_s), padicVal_pow hp hl_s 2]
    have hhv_v : padicVal p b_s + 2 * padicVal p d_s = padicVal p a + 2 * padicVal p h + padicVal p j := by
      have hL : padicVal p (b_s * d_s ^ 2) = padicVal p b_s + 2 * padicVal p d_s := by
        rw [padicVal_mul hp hb_s (Nat.pow_pos hd_s), padicVal_pow hp hd_s 2]
      have hR : padicVal p (h * (a * h * j)) = padicVal p a + 2 * padicVal p h + padicVal p j := by
        rw [padicVal_mul hp hh.1 (Nat.mul_pos (Nat.mul_pos ha hh.1) hj.1),
            padicVal_mul hp (Nat.mul_pos ha hh.1) hj.1, padicVal_mul hp ha hh.1]; omega
      rw [← hL, hhv, hR]
    have hvh : padicVal p h ≤ 1 := squarefree_padicVal_le_one hh hp
    have hvj : padicVal p j ≤ 1 := squarefree_padicVal_le_one hj hp
    have hvbs : padicVal p b_s ≤ 1 := squarefree_padicVal_le_one hbs_sf hp
    have hhj0 : padicVal p h = 0 ∨ padicVal p j = 0 := coprime_padicVal_zero hcop hp
    have hvd1 : 1 ≤ padicVal p d_s := by rcases hE with h4 | h6 <;> rcases hhj0 with hh0 | hj0 <;> omega
    exact ⟨(padicVal_pos_iff_dvd hp.1 hd_s).mp hvd1, hndQ⟩

/-- **THEOREM 3B (`k = 3` Branch 4 Min-Side Exact 3-adic Law, Forced Conductor Prime `p ≥ 11`, & Sharp Conductor Bounds — ZERO Minimality!):**
    On the min side (`V' = w*(w+1)`, `4*V' + 3 = (2*w + 1)² + 2`):
    1. `h1 * (4*V' + 3) ∣ 9 * j1 * d_min³` ALWAYS, improving to **`3 * j1 * d_min³`** when `9 ∣ V' ∨ ¬ (9 ∣ 4*V' + 3)`;
    2. Every prime `p ≠ 3` dividing `4*V' + 3` divides `d_min`;
    3. Unconditionally `∃ p ≥ 11, p % 8 ∈ {1, 3}, p ∣ (4*V' + 3) ∧ p ∣ d_min`, so **`11 ≤ d_min`** at ALL heights;
    4. `4*V' + 3 ≤ 9 * d_min⁴` and `4 * h1⁴ * v_min³ < 729 * d_min¹⁰` (improving to `3 * d_min⁴` and `27 * d_min¹⁰` when `9 ∣ V' ∨ ¬ (9 ∣ 4*V' + 3)`)! -/
theorem branch4_min_side_exact_3adic_and_conductor_bounds (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (hVw : V' = w * (w + 1)) (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2) :
    (W.σ = 1 →
      let h1 := Nat.gcd W.h db
      let j1 := Nat.gcd W.j db
      h1 * (4 * V' + 3) ∣ 9 * j1 * db ^ 3 ∧
      ((9 ∣ V' ∨ ¬ (9 ∣ (4 * V' + 3))) → h1 * (4 * V' + 3) ∣ 3 * j1 * db ^ 3) ∧
      (∀ p : Nat, IsPrime p → p ∣ (4 * V' + 3) → p ≠ 3 →
        p ∣ db ∧ padicVal p h1 + padicVal p (4 * V' + 3) = 3 * padicVal p db + padicVal p j1) ∧
      (∃ p : Nat, IsPrime p ∧ p ∣ (4 * V' + 3) ∧ p ≠ 3 ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧ 11 ≤ p ∧ p ∣ db) ∧
      11 ≤ db ∧ 4 * V' + 3 ≤ 9 * db ^ 4 ∧ 4 * h1 ^ 4 * W.v ^ 3 < 729 * db ^ 10 ∧
      ((9 ∣ V' ∨ ¬ (9 ∣ (4 * V' + 3))) → 4 * V' + 3 ≤ 3 * db ^ 4 ∧ 4 * h1 ^ 4 * W.v ^ 3 < 27 * db ^ 10) ∧
      (Squarefree b' → ∀ p : Nat, IsPrime p → p ∣ V' → p ≠ 3 →
        (padicVal p V' = 4 ∨ 6 ≤ padicVal p V') → p ∣ db ∧ ¬ (p ∣ (4 * V' + 3)))) ∧
    (W.σ = -1 →
      let g1 := Nat.gcd W.g da
      let i1 := Nat.gcd W.i da
      g1 * (4 * V' + 3) ∣ 9 * i1 * da ^ 3 ∧
      ((9 ∣ V' ∨ ¬ (9 ∣ (4 * V' + 3))) → g1 * (4 * V' + 3) ∣ 3 * i1 * da ^ 3) ∧
      (∀ p : Nat, IsPrime p → p ∣ (4 * V' + 3) → p ≠ 3 →
        p ∣ da ∧ padicVal p g1 + padicVal p (4 * V' + 3) = 3 * padicVal p da + padicVal p i1) ∧
      (∃ p : Nat, IsPrime p ∧ p ∣ (4 * V' + 3) ∧ p ≠ 3 ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧ 11 ≤ p ∧ p ∣ da) ∧
      11 ≤ da ∧ 4 * V' + 3 ≤ 9 * da ^ 4 ∧ 4 * g1 ^ 4 * W.u ^ 3 < 729 * da ^ 10 ∧
      ((9 ∣ V' ∨ ¬ (9 ∣ (4 * V' + 3))) → 4 * V' + 3 ≤ 3 * da ^ 4 ∧ 4 * g1 ^ 4 * W.u ^ 3 < 27 * da ^ 10) ∧
      (Squarefree a' → ∀ p : Nat, IsPrime p → p ∣ V' → p ≠ 3 →
        (padicVal p V' = 4 ∨ 6 ≤ padicVal p V') → p ∣ da ∧ ¬ (p ∣ (4 * V' + 3)))) := by
  have ⟨_, _, hforced⟩ :=
    branch4_Q1_not_power_and_forced_prime_ge11 W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  obtain ⟨V1, m, l, hV1, hm, hl, hε1, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; dsimp only at hεx; omega
  subst hV_eq
  have hQ1 : (chebQ (V1 : Int) 1).natAbs = 4 * V1 + 3 := by
    have hI : (((chebQ (V1 : Int) 1).natAbs : Nat) : Int) = ((4 * V1 + 3 : Nat) : Int) := by
      rw [chebQ_natAbs_eq hV1 1, chebQ_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hI
  rw [hQ1] at hdata
  have h3V : 3 ∣ V1 := Nat.dvd_trans (by decide : 3 ∣ 24) h24V
  have hcopVQ : ∀ p : Nat, IsPrime p → p ∣ V1 → p ∣ (4 * V1 + 3) → p = 3 := fun p hp hpV hpQ =>
    isPrime_eq_of_dvd hp isPrime_three (by rw [← hQ1] at hpQ; exact chebQ_gcd_dvd hV1 hpV hpQ)
  constructor
  · intro hσ1
    rcases hdata with ⟨_, _, hVeq, _, hn2⟩ | ⟨hσm1, _, _, _, _⟩
    · exact branch4_min_side_engine hV1 h3V hcopVQ hforced W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl hb'_eq hVeq hn2
    · omega
  · intro hσm1
    rcases hdata with ⟨hσ1, _, _, _, _⟩ | ⟨_, _, hVeq, _, hn1⟩
    · omega
    · exact branch4_min_side_engine hV1 h3V hcopVQ hforced W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm ha'_eq hVeq hn1

/-- **THEOREM 3C (`k = 3` Branch 4 Joint Two-Sided Conductor Bounds & Coprime Dual Prime Witnesses — ZERO Minimality!):**
    Unconditionally at ALL heights `v ≥ 1` in Branch 4:
    1. `(2*w + 1)² * (4*V' + 3) ≤ 9 * (da * db)⁴` (improving to **`3 * (da * db)⁴`** when `9 ∣ w*(w+1)`);
    2. **Coprime dual conductor prime witnesses:** `∃ p1 p2, IsPrime p1 ∧ IsPrime p2 ∧ p1 ≠ p2 ∧ 5 ≤ p1 ∧ 11 ≤ p2 ∧ (p2 % 8 = 1 ∨ p2 % 8 = 3) ∧ p1 ∣ (2*w+1) ∧ p2 ∣ (4*V'+3) ∧ p1 * p2 ∣ da * db`;
    3. **`(W.σ = 1 → 7 ≤ da ∧ 11 ≤ db) ∧ (W.σ = -1 → 7 ≤ db ∧ 11 ≤ da) ∧ 77 ≤ da * db`**! -/
theorem branch4_joint_two_sided_conductor_bounds (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (hVw : V' = w * (w + 1)) (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2) :
    (2 * w + 1) ^ 2 * (4 * V' + 3) ≤ 9 * (da * db) ^ 4 ∧
    (9 ∣ V' → (2 * w + 1) ^ 2 * (4 * V' + 3) ≤ 3 * (da * db) ^ 4) ∧
    (∃ p1 p2 : Nat, IsPrime p1 ∧ IsPrime p2 ∧ p1 ≠ p2 ∧ 5 ≤ p1 ∧ 11 ≤ p2 ∧
      (p2 % 8 = 1 ∨ p2 % 8 = 3) ∧ p1 ∣ (2 * w + 1) ∧ p2 ∣ (4 * V' + 3) ∧ p1 * p2 ∣ da * db) ∧
    (W.σ = 1 → 7 ≤ da ∧ 11 ≤ db) ∧
    (W.σ = -1 → 7 ≤ db ∧ 11 ≤ da) ∧
    77 ≤ da * db := by
  have ⟨_, _, _, hw23, _⟩ :=
    cube_branch4_eisenstein_3full_and_thue W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨hS1, hS2⟩ :=
    cube_branch4_sharp_conductor_bound W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨hM1, hM2⟩ :=
    branch4_max_side_exact_padic_and_new_prime_transfer W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨hm1, hm2⟩ :=
    branch4_min_side_exact_3adic_and_conductor_bounds W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  -- Extract a prime p1 ≥ 5 dividing 2*w + 1 (since 2*w + 1 ≥ 47 is odd and 3 ∤ 2*w + 1!)
  obtain ⟨p1, hp1, hp1_dvd⟩ := exists_isPrime_dvd (2 * w + 1) (by omega)
  have hp1_ge5 : 5 ≤ p1 := by
    have hnd2 : ¬ (2 ∣ (2 * w + 1)) := fun ⟨c, hc⟩ => by omega
    have h3V : 3 ∣ V' := Nat.dvd_trans (by decide : 3 ∣ 24) h24V
    have hnd3 : ¬ (3 ∣ (2 * w + 1)) := fun h3 => by
      have h3sq : 3 ∣ 4 * V' + 1 := by rw [h4V1]; exact Nat.dvd_trans h3 ⟨2 * w + 1, by rw [Nat.pow_succ, Nat.pow_one]⟩
      rcases h3V with ⟨c1, hc1⟩; rcases h3sq with ⟨c2, hc2⟩; omega
    have hne2 : p1 ≠ 2 := fun h => hnd2 (by subst h; exact hp1_dvd)
    have hne3 : p1 ≠ 3 := fun h => hnd3 (by subst h; exact hp1_dvd)
    have hne4 : p1 ≠ 4 := fun h => by rw [h] at hp1; rcases hp1.2 2 (by decide) with h' | h' <;> omega
    have := hp1.1; omega
  have hdisj : ∀ {p2 : Nat}, IsPrime p2 → p2 ∣ (4 * V' + 3) → p1 ≠ p2 := fun {p2} hp2 hp2Q heq => by
    subst heq
    have hp1_sq : p1 ∣ (2 * w + 1) ^ 2 := Nat.dvd_trans hp1_dvd ⟨2 * w + 1, by rw [Nat.pow_succ, Nat.pow_one]⟩
    have hQ_eq : 4 * V' + 3 = (2 * w + 1) ^ 2 + 2 := by omega
    rw [hQ_eq] at hp2Q
    rcases hp1_sq with ⟨c1, hc1⟩; rcases hp2Q with ⟨c2, hc2⟩
    have hp1_2 : p1 ∣ 2 := ⟨c2 - c1, by rw [Nat.mul_sub, ← hc1, ← hc2]; omega⟩
    have := Nat.le_of_dvd (by omega) hp1_2; omega
  have hcombine : ∀ {dM dm : Nat}, 2 * w + 1 ≤ dM ^ 2 → 7 ≤ dM → 11 ≤ dm →
      4 * V' + 3 ≤ 9 * dm ^ 4 → (9 ∣ V' → 4 * V' + 3 ≤ 3 * dm ^ 4) →
      p1 ∣ dM → (∃ p2 : Nat, IsPrime p2 ∧ p2 ∣ (4 * V' + 3) ∧ p2 ≠ 3 ∧ (p2 % 8 = 1 ∨ p2 % 8 = 3) ∧ 11 ≤ p2 ∧ p2 ∣ dm) →
      (2 * w + 1) ^ 2 * (4 * V' + 3) ≤ 9 * (dM * dm) ^ 4 ∧
      (9 ∣ V' → (2 * w + 1) ^ 2 * (4 * V' + 3) ≤ 3 * (dM * dm) ^ 4) ∧
      (∃ p2 : Nat, IsPrime p2 ∧ p1 ≠ p2 ∧ 11 ≤ p2 ∧ (p2 % 8 = 1 ∨ p2 % 8 = 3) ∧ p2 ∣ (4 * V' + 3) ∧ p1 * p2 ∣ dM * dm) ∧
      77 ≤ dM * dm := by
    intro dM dm h2w h7 h11 hQ9 hQ3 hp1M ⟨p2, hp2, hp2Q, _, hp2m8, hp2_11, hp2m⟩
    have hsqM : (2 * w + 1) ^ 2 ≤ dM ^ 4 := by
      have := Nat.pow_le_pow_left h2w 2; rwa [← Nat.pow_mul] at this
    refine ⟨?_, ?_, ⟨p2, hp2, hdisj hp2 hp2Q, hp2_11, hp2m8, hp2Q, Nat.mul_dvd_mul hp1M hp2m⟩, ?_⟩
    · calc (2 * w + 1) ^ 2 * (4 * V' + 3)
          ≤ dM ^ 4 * (9 * dm ^ 4) := Nat.mul_le_mul hsqM hQ9
        _ = 9 * (dM ^ 4 * dm ^ 4) := by rw [Nat.mul_left_comm]
        _ = 9 * (dM * dm) ^ 4 := by rw [Nat.mul_pow]
    · intro h9V
      calc (2 * w + 1) ^ 2 * (4 * V' + 3)
          ≤ dM ^ 4 * (3 * dm ^ 4) := Nat.mul_le_mul hsqM (hQ3 h9V)
        _ = 3 * (dM ^ 4 * dm ^ 4) := by rw [Nat.mul_left_comm]
        _ = 3 * (dM * dm) ^ 4 := by rw [Nat.mul_pow]
    · have := Nat.mul_le_mul h7 h11; omega
  rcases W.hσ_pm with hσ1 | hσm1
  · have ⟨_, h2w, h7⟩ := hS1 hσ1
    have hp1a := ((hM1 hσ1).2.1 p1 hp1 hp1_dvd).1
    have ⟨_, _, _, hfp, h11, hQ9, _, hQ3_imp, _⟩ := hm1 hσ1
    have ⟨hj9, hj3, ⟨p2, hp2, hne, hp2_11, hp2m8, hp2Q, hmul⟩, h77⟩ :=
      hcombine h2w h7 h11 hQ9 (fun h9 => (hQ3_imp (Or.inl h9)).1) hp1a hfp
    exact ⟨hj9, hj3, ⟨p1, p2, hp1, hp2, hne, hp1_ge5, hp2_11, hp2m8, hp1_dvd, hp2Q, hmul⟩,
      fun _ => ⟨h7, h11⟩, fun h => by omega, h77⟩
  · have ⟨_, h2w, h7⟩ := hS2 hσm1
    have hp1b := ((hM2 hσm1).2.1 p1 hp1 hp1_dvd).1
    have ⟨_, _, _, hfp, h11, hQ9, _, hQ3_imp, _⟩ := hm2 hσm1
    have ⟨hj9, hj3, ⟨p2, hp2, hne, hp2_11, hp2m8, hp2Q, hmul⟩, h77⟩ :=
      hcombine h2w h7 h11 hQ9 (fun h9 => (hQ3_imp (Or.inl h9)).1) hp1b hfp
    rw [Nat.mul_comm db da] at hj9 hj3 hmul h77
    exact ⟨hj9, hj3, ⟨p1, p2, hp1, hp2, hne, hp1_ge5, hp2_11, hp2m8, hp1_dvd, hp2Q, hmul⟩,
      fun h => by omega, fun _ => ⟨h7, h11⟩, h77⟩

/-! ## Round 23, Section 4: Pure-Cube `w² + w + 1 = y³` Complete Eisenstein Rigidity, Exact Conductor Annihilation, & Minimal 3-Full ABC Triple (Theorems 4A–4C) -/

private def checkSmallCubicThueRow (i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let a : Int := (i : Int) - 10
    let b : Int := (j : Int) - 10
    let ok1 := !(a ^ 3 - 3 * a ^ 2 * b + b ^ 3 == -1 && -3 * a * b * (a - b) ≥ 23)
    let ok2 := !(a ^ 3 - 3 * a * b ^ 2 + b ^ 3 == 1 && 3 * a * b * (a - b) ≥ 24)
    ok1 && ok2 && checkSmallCubicThueRow i j

private def checkSmallCubicThue : Nat → Bool
  | 0 => true
  | i + 1 => checkSmallCubicThueRow i 21 && checkSmallCubicThue i

private theorem cert_no_small_cubic_thue : checkSmallCubicThue 21 = true := by decide

private theorem checkSmallCubicThueRow_sound (i : Nat) :
    ∀ n : Nat, checkSmallCubicThueRow i n = true →
      ∀ j : Nat, j < n →
        let a : Int := (i : Int) - 10
        let b : Int := (j : Int) - 10
        ¬ (a ^ 3 - 3 * a ^ 2 * b + b ^ 3 = -1 ∧ 23 ≤ -3 * a * b * (a - b)) ∧
        ¬ (a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = 1 ∧ 24 ≤ 3 * a * b * (a - b))
  | 0, _, _, hlt => by omega
  | n + 1, hchk, j, hlt => by
    simp only [checkSmallCubicThueRow, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hchk
    by_cases hjn : j = n
    · subst hjn
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · rcases hchk.1.1 with hc | hc <;> contradiction
      · rcases hchk.1.2 with hc | hc <;> contradiction
    · exact checkSmallCubicThueRow_sound i n hchk.2 j (by omega)

private theorem checkSmallCubicThue_sound :
    ∀ m : Nat, checkSmallCubicThue m = true →
      ∀ i j : Nat, i < m → j < 21 →
        let a : Int := (i : Int) - 10
        let b : Int := (j : Int) - 10
        ¬ (a ^ 3 - 3 * a ^ 2 * b + b ^ 3 = -1 ∧ 23 ≤ -3 * a * b * (a - b)) ∧
        ¬ (a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = 1 ∧ 24 ≤ 3 * a * b * (a - b))
  | 0, _, _, _, hlt, _ => by omega
  | m + 1, hchk, i, j, hlt, hj => by
    simp only [checkSmallCubicThue, Bool.and_eq_true] at hchk
    by_cases him : i = m
    · subst him; exact checkSmallCubicThueRow_sound i 21 hchk.1 j hj
    · exact checkSmallCubicThue_sound m hchk.2 i j (by omega) hj

/-- **THEOREM 4A (`k = 3` Branch 4 Pure-Cube `w² + w + 1 = y³` Complete Eisenstein Thue Reduction & `72 ∣ w ∨ 72 ∣ (w + 1)`):**
    If `w² + w + 1 = y³` in Branch 4:
    1. Unit `u = 1` is IMPOSSIBLE mod 3;
    2. `9 ∣ w * (w + 1)` AND `padicVal 3 (4 * V' + 3) = 1` (automatically upgrading the min-side 3-adic factor from 9 to 3!);
    3. `∃ a b : Int` with `a² - a*b + b² = y`, `11 ≤ a.natAbs ∨ 11 ≤ b.natAbs`, and EITHER:
       - `u = ω`: **`72 ∣ w ∧ (w : Int) = -3*a*b*(a - b) ∧ a³ - 3*a²*b + b³ = -1`**, OR
       - `u = ω²`: **`72 ∣ (w + 1) ∧ (w : Int) + 1 = 3*a*b*(a - b) ∧ a³ - 3*a*b² + b³ = 1`**! -/
theorem branch4_pure_cube_eisenstein_thue_and_72_dvd (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w y : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (hVw : V' = w * (w + 1)) (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2)
    (hw_cube : w ^ 2 + w + 1 = y ^ 3) :
    9 ∣ w * (w + 1) ∧ padicVal 3 (4 * V' + 3) = 1 ∧
    ∃ a b : Int,
      a ^ 2 - a * b + b ^ 2 = (y : Int) ∧
      (11 ≤ a.natAbs ∨ 11 ≤ b.natAbs) ∧
      ((72 ∣ w ∧ (w : Int) = -3 * a * b * (a - b) ∧ a ^ 3 - 3 * a ^ 2 * b + b ^ 3 = -1) ∨
       (72 ∣ (w + 1) ∧ (w : Int) + 1 = 3 * a * b * (a - b) ∧ a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = 1)) := by
  have ⟨_, _, _, hw23, hthue_all⟩ :=
    cube_branch4_eisenstein_3full_and_thue W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have hy_pos : 0 < y := by
    cases y with
    | zero => simp at hw_cube
    | succ _ => omega
  have hw_fac : w ^ 2 + w + 1 = y ^ 3 * 1 ^ 4 * 1 ^ 5 := by simp [hw_cube]
  obtain ⟨u, α, β, δ, hu_cases, hgnα, hgnβ, hgnδ, hfac, _⟩ :=
    hthue_all y 1 1 hy_pos squarefree_one squarefree_one hw_fac
  have hu1 : enorm u = 1 := by rcases hu_cases with rfl | rfl | rfl <;> decide
  have hβ1 : enorm β = 1 := by have := enorm_nonneg β; omega
  have hδ1 : enorm δ = 1 := by have := enorm_nonneg δ; omega
  let utot := emul u (emul (epow β 4) (epow δ 5))
  have hutot : enorm utot = 1 := by
    dsimp only [utot]; rw [enorm_mul, enorm_mul, enorm_pow, enorm_pow, hu1, hβ1, hδ1]; decide
  have hu_red : ∃ u0 sgn : EisInt, (u0 = ⟨1, 0⟩ ∨ u0 = ⟨0, 1⟩ ∨ u0 = ⟨-1, -1⟩) ∧
      (sgn = ⟨1, 0⟩ ∨ sgn = ⟨-1, 0⟩) ∧ utot = emul u0 (epow sgn 3) := by
    rcases (eis_unit_iff utot).mp hutot with h | h | h | h | h | h
    · exact ⟨⟨1, 0⟩, ⟨1, 0⟩, Or.inl rfl, Or.inl rfl, by rw [h]; decide⟩
    · exact ⟨⟨1, 0⟩, ⟨-1, 0⟩, Or.inl rfl, Or.inr rfl, by rw [h]; decide⟩
    · exact ⟨⟨0, 1⟩, ⟨1, 0⟩, Or.inr (Or.inl rfl), Or.inl rfl, by rw [h]; decide⟩
    · exact ⟨⟨0, 1⟩, ⟨-1, 0⟩, Or.inr (Or.inl rfl), Or.inr rfl, by rw [h]; decide⟩
    · exact ⟨⟨-1, -1⟩, ⟨-1, 0⟩, Or.inr (Or.inr rfl), Or.inr rfl, by rw [h]; decide⟩
    · exact ⟨⟨-1, -1⟩, ⟨1, 0⟩, Or.inr (Or.inr rfl), Or.inl rfl, by rw [h]; decide⟩
  rcases hu_red with ⟨u0, sgn, hu0_cases, hsgn_cases, hutot_eq⟩
  let γ := emul sgn α
  have hgnγ_eq : enorm γ = (y : Int) := by
    have hs1 : enorm sgn = 1 := by rcases hsgn_cases with rfl | rfl <;> decide
    have hnn := enorm_nonneg α
    dsimp only [γ]; rw [enorm_mul, hs1, Int.one_mul]; omega
  have hcube_eq : (⟨(w : Int), -1⟩ : EisInt) = emul u0 (epow γ 3) := by
    have hγ3 : epow γ 3 = emul (epow sgn 3) (epow α 3) := epow_mul_dist sgn α 3
    rw [hfac, hγ3]
    have hre : emul u (emul (epow α 3) (emul (epow β 4) (epow δ 5))) = emul utot (epow α 3) := by
      dsimp only [utot]
      cases u; cases epow α 3; cases epow β 4; cases epow δ 5; simp [emul]; constructor <;> grind
    rw [hre, hutot_eq]
    cases u0; cases epow sgn 3; cases epow α 3; simp [emul]; constructor <;> grind
  rcases γ with ⟨a, b⟩
  have hnorm_ab : a ^ 2 - a * b + b ^ 2 = (y : Int) := hgnγ_eq
  -- Helper: a*b*(a - b) is ALWAYS even, and if a^3 + b^3 ≡ ±1 (mod 3) then 3 ∣ a*b*(a - b)!
  have heven_ab : (2 : Int) ∣ a * b * (a - b) := by
    let ka := Int.ediv a 2; let ra := Int.emod a 2
    let kb := Int.ediv b 2; let rb := Int.emod b 2
    have h1 : 2 * ka + ra = a := Int.mul_ediv_add_emod a 2
    have h2 : 2 * kb + rb = b := Int.mul_ediv_add_emod b 2
    have ha01 : ra = 0 ∨ ra = 1 := by
      have : 0 ≤ ra := Int.emod_nonneg a (by omega : (2 : Int) ≠ 0)
      have : ra < 2 := Int.emod_lt_of_pos a (by omega : (0 : Int) < 2)
      omega
    have hb01 : rb = 0 ∨ rb = 1 := by
      have : 0 ≤ rb := Int.emod_nonneg b (by omega : (2 : Int) ≠ 0)
      have : rb < 2 := Int.emod_lt_of_pos b (by omega : (0 : Int) < 2)
      omega
    rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1
    · refine ⟨ka * b * (a - b), ?_⟩; have : a = 2 * ka := by omega
      rw [this]; grind
    · refine ⟨ka * b * (a - b), ?_⟩; have : a = 2 * ka := by omega
      rw [this]; grind
    · refine ⟨a * kb * (a - b), ?_⟩; have : b = 2 * kb := by omega
      rw [this]; grind
    · refine ⟨a * b * (ka - kb), ?_⟩
      have : a - b = 2 * (ka - kb) := by omega
      rw [this]; grind
  have h3_ab : ∀ s : Int, (s = 1 ∨ s = -1) → (3 : Int) ∣ a ^ 3 + b ^ 3 - s → (3 : Int) ∣ a * b * (a - b) := by
    intro s hs ⟨k, hk⟩
    let qa := Int.ediv a 3; let ra := Int.emod a 3
    let qb := Int.ediv b 3; let rb := Int.emod b 3
    have h1 : 3 * qa + ra = a := Int.mul_ediv_add_emod a 3
    have h2 : 3 * qb + rb = b := Int.mul_ediv_add_emod b 3
    have ha_eq : a = 3 * qa + ra := h1.symm
    have hb_eq : b = 3 * qb + rb := h2.symm
    have hra : ra = 0 ∨ ra = 1 ∨ ra = 2 := by
      have : 0 ≤ ra := Int.emod_nonneg a (by omega : (3 : Int) ≠ 0)
      have : ra < 3 := Int.emod_lt_of_pos a (by omega : (0 : Int) < 3)
      omega
    have hrb : rb = 0 ∨ rb = 1 ∨ rb = 2 := by
      have : 0 ≤ rb := Int.emod_nonneg b (by omega : (3 : Int) ≠ 0)
      have : rb < 3 := Int.emod_lt_of_pos b (by omega : (0 : Int) < 3)
      omega
    rcases hra with r0 | r1 | r2
    · exact ⟨qa * b * (a - b), by rw [ha_eq, r0]; grind⟩
    · rcases hrb with t0 | t1 | t2
      · exact ⟨a * qb * (a - b), by rw [hb_eq, t0]; grind⟩
      · exact ⟨a * b * (qa - qb), by have hsub : a - b = 3 * (qa - qb) := by omega
                                     rw [hsub]; grind⟩
      · exfalso; rw [ha_eq, hb_eq, r1, t2] at hk
        have hmod3 : (3 * qa + 1) ^ 3 + (3 * qb + 2) ^ 3 - s = 3 * (9 * qa ^ 3 + 9 * qa ^ 2 + 3 * qa + 9 * qb ^ 3 + 18 * qb ^ 2 + 12 * qb + 3) - s := by grind
        rw [hmod3] at hk; rcases hs with rfl | rfl <;> omega
    · rcases hrb with t0 | t1 | t2
      · exact ⟨a * qb * (a - b), by rw [hb_eq, t0]; grind⟩
      · exfalso; rw [ha_eq, hb_eq, r2, t1] at hk
        have hmod3 : (3 * qa + 2) ^ 3 + (3 * qb + 1) ^ 3 - s = 3 * (9 * qa ^ 3 + 18 * qa ^ 2 + 12 * qa + 9 * qb ^ 3 + 9 * qb ^ 2 + 3 * qb + 3) - s := by grind
        rw [hmod3] at hk; rcases hs with rfl | rfl <;> omega
      · exact ⟨a * b * (qa - qb), by have hsub : a - b = 3 * (qa - qb) := by omega
                                     rw [hsub]; grind⟩
  have h8V : 8 ∣ w * (w + 1) := by rw [← hVw]; exact Nat.dvd_trans (by decide : 8 ∣ 24) h24V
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
  have hsmall_ab : (a ^ 3 - 3 * a ^ 2 * b + b ^ 3 = -1 ∧ (w : Int) = -3 * a * b * (a - b)) ∨
      (a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = 1 ∧ (w : Int) + 1 = 3 * a * b * (a - b)) →
      11 ≤ a.natAbs ∨ 11 ≤ b.natAbs := by
    intro hcases
    by_cases hle : a.natAbs < 11 ∧ b.natAbs < 11
    · exfalso
      let i := (a + 10).natAbs
      let j := (b + 10).natAbs
      have hi_eq : (i : Int) - 10 = a := by dsimp only [i]; omega
      have hj_eq : (j : Int) - 10 = b := by dsimp only [j]; omega
      have hi_lt : i < 21 := by dsimp only [i]; omega
      have hj_lt : j < 21 := by dsimp only [j]; omega
      have ⟨hno1, hno2⟩ := checkSmallCubicThue_sound 21 cert_no_small_cubic_thue i j hi_lt hj_lt
      rw [hi_eq, hj_eq] at hno1 hno2
      rcases hcases with ⟨heq1, hw_eq⟩ | ⟨heq2, hw1_eq⟩
      · exact hno1 ⟨heq1, by omega⟩
      · exact hno2 ⟨heq2, by omega⟩
    · omega
  have hv3Q_of_9 : 9 ∣ w * (w + 1) → padicVal 3 (4 * V' + 3) = 1 := fun h9 => by
    rw [← hVw] at h9
    rcases h9 with ⟨c, hc⟩
    have h3Q : 3 ∣ (4 * V' + 3) := ⟨12 * c + 1, by omega⟩
    have hnd9Q : ¬ (9 ∣ (4 * V' + 3)) := fun ⟨k, hk⟩ => by omega
    have hge1 : 1 ≤ padicVal 3 (4 * V' + 3) := (padicVal_pos_iff_dvd (by decide) (by omega)).mpr h3Q
    have hlt2 : ¬ (2 ≤ padicVal 3 (4 * V' + 3)) := fun h2 => hnd9Q ((le_padicVal_iff_pow_dvd (by decide) (by omega)).mp h2)
    omega
  rcases hu0_cases with rfl | rfl | rfl
  · -- u0 = 1: impossible mod 3!
    exfalso
    have hb_eq := congrArg EisInt.b hcube_eq
    simp only [epow, emul] at hb_eq
    have : (-1 : Int) = 3 * (a ^ 2 * b - a * b ^ 2) := by grind
    omega
  · -- u0 = ω = ⟨0, 1⟩
    have ha_eq := congrArg EisInt.a hcube_eq
    have hb_eq := congrArg EisInt.b hcube_eq
    simp only [epow, emul] at ha_eq hb_eq
    have hw_eq : (w : Int) = -3 * a * b * (a - b) := by grind
    have hthue_eq : a ^ 3 - 3 * a ^ 2 * b + b ^ 3 = -1 := by grind
    have h3div : (3 : Int) ∣ a * b * (a - b) := h3_ab (-1) (Or.inr rfl) ⟨a ^ 2 * b, by grind⟩
    have h9w : 9 ∣ w := by
      rcases h3div with ⟨k, hk⟩
      exact int_dvd_nat_of_eq_mul (show (w : Int) = (9 : Int) * (-k) by rw [hw_eq]; grind)
    have h2w : 2 ∣ w := by
      rcases heven_ab with ⟨k, hk⟩
      exact int_dvd_nat_of_eq_mul (show (w : Int) = (2 : Int) * (-3 * k) by rw [hw_eq]; grind)
    have hnd2_w1 : ¬ (2 ∣ (w + 1)) := fun ⟨c, hc⟩ => by rcases h2w with ⟨k, hk⟩; omega
    have h8w : 8 ∣ w := (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd isPrime_two hnd2_w1)).dvd_of_dvd_mul_right h8V
    have h72w : 72 ∣ w := (show Nat.Coprime 9 8 by decide).mul_dvd_of_dvd_of_dvd h9w h8w
    have h9V : 9 ∣ w * (w + 1) := Nat.dvd_trans h9w (Nat.dvd_mul_right _ _)
    exact ⟨h9V, hv3Q_of_9 h9V, a, b, hnorm_ab, hsmall_ab (Or.inl ⟨hthue_eq, hw_eq⟩), Or.inl ⟨h72w, hw_eq, hthue_eq⟩⟩
  · -- u0 = ω² = ⟨-1, -1⟩
    have ha_eq := congrArg EisInt.a hcube_eq
    have hb_eq := congrArg EisInt.b hcube_eq
    simp only [epow, emul] at ha_eq hb_eq
    have hthue_eq : a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = 1 := by grind
    have hw1_eq : (w : Int) + 1 = 3 * a * b * (a - b) := by grind
    have h3div : (3 : Int) ∣ a * b * (a - b) := h3_ab 1 (Or.inl rfl) ⟨a * b ^ 2, by grind⟩
    have h9w1 : 9 ∣ (w + 1) := by
      rcases h3div with ⟨k, hk⟩
      exact int_dvd_nat_of_eq_mul (show ((w + 1 : Nat) : Int) = (9 : Int) * k by
        simp only [Int.natCast_add, Int.natCast_one]; rw [hw1_eq]; grind)
    have h2w1 : 2 ∣ (w + 1) := by
      rcases heven_ab with ⟨k, hk⟩
      exact int_dvd_nat_of_eq_mul (show ((w + 1 : Nat) : Int) = (2 : Int) * (3 * k) by
        simp only [Int.natCast_add, Int.natCast_one]; rw [hw1_eq]; grind)
    have hnd2_w : ¬ (2 ∣ w) := fun ⟨c, hc⟩ => by rcases h2w1 with ⟨k, hk⟩; omega
    have h8w1 : 8 ∣ (w + 1) := (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd isPrime_two hnd2_w)).dvd_of_dvd_mul_left h8V
    have h72w1 : 72 ∣ (w + 1) := (show Nat.Coprime 9 8 by decide).mul_dvd_of_dvd_of_dvd h9w1 h8w1
    have h9V : 9 ∣ w * (w + 1) := Nat.dvd_trans h9w1 (Nat.dvd_mul_left _ _)
    exact ⟨h9V, hv3Q_of_9 h9V, a, b, hnorm_ab, hsmall_ab (Or.inr ⟨hthue_eq, hw1_eq⟩), Or.inr ⟨h72w1, hw1_eq, hthue_eq⟩⟩

private theorem branch4_pure_cube_side_engine {w y a g i a_s d_s m_s : Nat}
    (hy_pos : 0 < y) (hw_cube : w ^ 2 + w + 1 = y ^ 3)
    (hcopUP : ∀ p : Nat, IsPrime p → p ∣ (w ^ 2 + w + 1) → p ∣ (2 * w + 1) → False)
    (ha : 0 < a) (hg : Squarefree g) (hi : Squarefree i) (hcop : Nat.Coprime g i)
    (ha_s : 0 < a_s) (hd_s : 0 < d_s) (hm_s : 0 < m_s)
    (hgu : a_s * d_s ^ 2 = g * (a * g * i))
    (hUeq : w ^ 2 + w + 1 = a_s * m_s ^ 2)
    (hn_eq : a ^ 3 * g ^ 4 * i ^ 5 = (w ^ 2 + w + 1) * ((2 * w + 1) ^ 2) ^ 2) :
    Nat.Coprime g (w ^ 2 + w + 1) ∧ Nat.Coprime i (w ^ 2 + w + 1) ∧
    ∃ d_y d_P : Nat, 0 < d_y ∧ 0 < d_P ∧ d_s = d_y * d_P ∧ Nat.Coprime d_y d_P ∧
      a_s * d_y ^ 2 = y ∧ m_s = y * d_y ∧
      Nat.gcd g d_s * (2 * w + 1) ^ 2 = Nat.gcd i d_s * d_P ^ 3 := by
  have hU_pos : 0 < w ^ 2 + w + 1 := by omega
  have hP_pos : 0 < (2 * w + 1) ^ 2 := Nat.pow_pos (by omega)
  have hp_y_facts : ∀ p : Nat, IsPrime p → p ∣ y →
      padicVal p g = 0 ∧ padicVal p i = 0 ∧ padicVal p a = padicVal p y ∧
      padicVal p a_s + 2 * padicVal p d_s = padicVal p y ∧
      padicVal p m_s = padicVal p y + padicVal p d_s := by
    intro p hp hpy
    have hpU : p ∣ (w ^ 2 + w + 1) := by rw [hw_cube]; exact Nat.dvd_trans hpy ⟨y ^ 2, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have hnd2w : ¬ (p ∣ (2 * w + 1)) := fun h => hcopUP p hp hpU h
    have hndP : ¬ (p ∣ (2 * w + 1) ^ 2) := fun h => hnd2w (isPrime_dvd_pow hp h)
    have hK_v : 3 * padicVal p a + 4 * padicVal p g + 5 * padicVal p i = 3 * padicVal p y := by
      have hL : padicVal p (a ^ 3 * g ^ 4 * i ^ 5) = 3 * padicVal p a + 4 * padicVal p g + 5 * padicVal p i := by
        rw [padicVal_mul hp (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hg.1)) (Nat.pow_pos hi.1),
            padicVal_mul hp (Nat.pow_pos ha) (Nat.pow_pos hg.1),
            padicVal_pow hp ha 3, padicVal_pow hp hg.1 4, padicVal_pow hp hi.1 5]
      have hR : padicVal p ((w ^ 2 + w + 1) * ((2 * w + 1) ^ 2) ^ 2) = 3 * padicVal p y := by
        rw [padicVal_mul hp hU_pos (Nat.pow_pos hP_pos), padicVal_pow hp hP_pos 2,
            padicVal_eq_zero_of_not_dvd hndP, hw_cube, padicVal_pow hp hy_pos 3]; omega
      rw [← hL, hn_eq, hR]
    have hvg : padicVal p g ≤ 1 := squarefree_padicVal_le_one hg hp
    have hvi : padicVal p i ≤ 1 := squarefree_padicVal_le_one hi hp
    have hgi0 : padicVal p g = 0 ∨ padicVal p i = 0 := coprime_padicVal_zero hcop hp
    have hg0 : padicVal p g = 0 := by rcases hgi0 with h0 | h0 <;> omega
    have hi0 : padicVal p i = 0 := by rcases hgi0 with h0 | h0 <;> omega
    have hva : padicVal p a = padicVal p y := by omega
    have hgu_v : padicVal p a_s + 2 * padicVal p d_s = padicVal p y := by
      have hL : padicVal p (a_s * d_s ^ 2) = padicVal p a_s + 2 * padicVal p d_s := by
        rw [padicVal_mul hp ha_s (Nat.pow_pos hd_s), padicVal_pow hp hd_s 2]
      have hR : padicVal p (g * (a * g * i)) = padicVal p a + 2 * padicVal p g + padicVal p i := by
        rw [padicVal_mul hp hg.1 (Nat.mul_pos (Nat.mul_pos ha hg.1) hi.1),
            padicVal_mul hp (Nat.mul_pos ha hg.1) hi.1, padicVal_mul hp ha hg.1]; omega
      rw [← hL, hgu, hR]; omega
    have hU_v : padicVal p a_s + 2 * padicVal p m_s = 3 * padicVal p y := by
      have hL : padicVal p (w ^ 2 + w + 1) = 3 * padicVal p y := by rw [hw_cube, padicVal_pow hp hy_pos 3]
      have hR : padicVal p (a_s * m_s ^ 2) = padicVal p a_s + 2 * padicVal p m_s := by
        rw [padicVal_mul hp ha_s (Nat.pow_pos hm_s), padicVal_pow hp hm_s 2]
      rw [← hR, ← hUeq, hL]
    exact ⟨hg0, hi0, hva, hgu_v, by omega⟩
  have hcop_gU : Nat.Coprime g (w ^ 2 + w + 1) := by
    by_cases h : Nat.gcd g (w ^ 2 + w + 1) = 1
    · exact h
    · exfalso
      have hpos : 0 < Nat.gcd g (w ^ 2 + w + 1) := Nat.gcd_pos_of_pos_left _ hg.1
      obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd g (w ^ 2 + w + 1)) (by omega)
      have hpg' := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpU := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
      rw [hw_cube] at hpU
      have hpy := isPrime_dvd_pow hp hpU
      have hv1 : 1 ≤ padicVal p g := (padicVal_pos_iff_dvd hp.1 hg.1).mpr hpg'
      have hv0 := (hp_y_facts p hp hpy).1; omega
  have hcop_iU : Nat.Coprime i (w ^ 2 + w + 1) := by
    by_cases h : Nat.gcd i (w ^ 2 + w + 1) = 1
    · exact h
    · exfalso
      have hpos : 0 < Nat.gcd i (w ^ 2 + w + 1) := Nat.gcd_pos_of_pos_left _ hi.1
      obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd i (w ^ 2 + w + 1)) (by omega)
      have hpi' := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpU := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
      rw [hw_cube] at hpU
      have hpy := isPrime_dvd_pow hp hpU
      have hv1 : 1 ≤ padicVal p i := (padicVal_pos_iff_dvd hp.1 hi.1).mpr hpi'
      have hv0 := (hp_y_facts p hp hpy).2.1; omega
  let d_y := Nat.gcd d_s y
  let d_P := d_s / d_y
  have hdy_pos : 0 < d_y := Nat.gcd_pos_of_pos_left y hd_s
  have hdy_dvd : d_y ∣ d_s := Nat.gcd_dvd_left d_s y
  have hd_eq : d_s = d_y * d_P := (Nat.mul_div_cancel' hdy_dvd).symm
  have hdP_pos : 0 < d_P := Nat.div_pos (Nat.le_of_dvd hd_s hdy_dvd) hdy_pos
  have hv_dy : ∀ p : Nat, IsPrime p → padicVal p d_y = if p ∣ y then padicVal p d_s else 0 := by
    intro p hp
    rw [padicVal_gcd hp.1 hd_s hy_pos]
    by_cases hpy : p ∣ y
    · rw [if_pos hpy]; have := (hp_y_facts p hp hpy).2.2.2.1; omega
    · rw [if_neg hpy, padicVal_eq_zero_of_not_dvd hpy]; omega
  have hv_dP : ∀ p : Nat, IsPrime p → padicVal p d_P = if p ∣ y then 0 else padicVal p d_s := by
    intro p hp
    have hsum : padicVal p d_s = padicVal p d_y + padicVal p d_P := by
      conv => lhs; rw [hd_eq]
      exact padicVal_mul hp hdy_pos hdP_pos
    have h1 := hv_dy p hp
    by_cases hpy : p ∣ y <;> (simp only [hpy, ↓reduceIte] at h1 ⊢; omega)
  have hcop_dyP : Nat.Coprime d_y d_P := by
    by_cases h : Nat.gcd d_y d_P = 1
    · exact h
    · exfalso
      have hpos : 0 < Nat.gcd d_y d_P := Nat.gcd_pos_of_pos_left _ hdy_pos
      obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd d_y d_P) (by omega)
      have hv1 : 1 ≤ padicVal p d_y := (padicVal_pos_iff_dvd hp.1 hdy_pos).mpr (Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _))
      have hv2 : 1 ≤ padicVal p d_P := (padicVal_pos_iff_dvd hp.1 hdP_pos).mpr (Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _))
      have h1 := hv_dy p hp; have h2 := hv_dP p hp
      by_cases hpy : p ∣ y <;> (simp only [hpy, ↓reduceIte] at h1 h2; omega)
  have heq_of_padic : ∀ X Y : Nat, 0 < X → 0 < Y → (∀ p : Nat, IsPrime p → padicVal p X = padicVal p Y) → X = Y := by
    intro X Y hX hY hv
    have h1 : X ∣ Y := dvd_of_forall_padicVal_le X Y hX hY (fun p hp => by rw [hv p hp]; exact Nat.le_refl _)
    have h2 : Y ∣ X := dvd_of_forall_padicVal_le Y X hY hX (fun p hp => by rw [hv p hp]; exact Nat.le_refl _)
    exact Nat.dvd_antisymm h1 h2
  have has_dy : a_s * d_y ^ 2 = y := by
    apply heq_of_padic _ _ (Nat.mul_pos ha_s (Nat.pow_pos hdy_pos)) hy_pos
    intro p hp
    rw [padicVal_mul hp ha_s (Nat.pow_pos hdy_pos), padicVal_pow hp hdy_pos 2, hv_dy p hp]
    by_cases hpy : p ∣ y
    · simp only [hpy, ↓reduceIte]; exact (hp_y_facts p hp hpy).2.2.2.1
    · simp only [hpy, ↓reduceIte]
      have hndU : ¬ (p ∣ (w ^ 2 + w + 1)) := fun h => hpy (isPrime_dvd_pow hp (by rwa [← hw_cube]))
      have has0 : padicVal p a_s = 0 := by
        have : padicVal p (w ^ 2 + w + 1) = padicVal p a_s + 2 * padicVal p m_s := by
          rw [hUeq, padicVal_mul hp ha_s (Nat.pow_pos hm_s), padicVal_pow hp hm_s 2]
        rw [padicVal_eq_zero_of_not_dvd hndU] at this; omega
      rw [has0, padicVal_eq_zero_of_not_dvd hpy]
  have hms_eq : m_s = y * d_y := by
    apply heq_of_padic _ _ hm_s (Nat.mul_pos hy_pos hdy_pos)
    intro p hp
    rw [padicVal_mul hp hy_pos hdy_pos, hv_dy p hp]
    by_cases hpy : p ∣ y
    · simp only [hpy, ↓reduceIte]; exact (hp_y_facts p hp hpy).2.2.2.2
    · simp only [hpy, ↓reduceIte]
      have hndU : ¬ (p ∣ (w ^ 2 + w + 1)) := fun h => hpy (isPrime_dvd_pow hp (by rwa [← hw_cube]))
      have hm0 : padicVal p m_s = 0 := by
        have : padicVal p (w ^ 2 + w + 1) = padicVal p a_s + 2 * padicVal p m_s := by
          rw [hUeq, padicVal_mul hp ha_s (Nat.pow_pos hm_s), padicVal_pow hp hm_s 2]
        rw [padicVal_eq_zero_of_not_dvd hndU] at this; omega
      rw [hm0, padicVal_eq_zero_of_not_dvd hpy]
  have hcond_eq : Nat.gcd g d_s * (2 * w + 1) ^ 2 = Nat.gcd i d_s * d_P ^ 3 := by
    apply heq_of_padic _ _ (Nat.mul_pos (Nat.gcd_pos_of_pos_left d_s hg.1) hP_pos)
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left d_s hi.1) (Nat.pow_pos hdP_pos))
    intro p hp
    rw [padicVal_mul hp (Nat.gcd_pos_of_pos_left d_s hg.1) hP_pos,
        padicVal_mul hp (Nat.gcd_pos_of_pos_left d_s hi.1) (Nat.pow_pos hdP_pos),
        padicVal_pow hp hdP_pos 3, hv_dP p hp]
    by_cases hpy : p ∣ y
    · simp only [hpy, ↓reduceIte]
      have hpU : p ∣ (w ^ 2 + w + 1) := by rw [hw_cube]; exact Nat.dvd_trans hpy ⟨y ^ 2, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      have hnd2w : ¬ (p ∣ (2 * w + 1)) := fun h => hcopUP p hp hpU h
      have hndP : ¬ (p ∣ (2 * w + 1) ^ 2) := fun h => hnd2w (isPrime_dvd_pow hp h)
      have ⟨hg0, hi0, _, _, _⟩ := hp_y_facts p hp hpy
      rw [padicVal_gcd hp.1 hg.1 hd_s, padicVal_gcd hp.1 hi.1 hd_s, hg0, hi0, padicVal_eq_zero_of_not_dvd hndP]
    · simp only [hpy, ↓reduceIte]
      have hndU : ¬ (p ∣ (w ^ 2 + w + 1)) := fun h => hpy (isPrime_dvd_pow hp (by rwa [← hw_cube]))
      rw [Nat.add_comm (padicVal p (Nat.gcd i d_s))]
      exact (cheb_side_padic_exact_of_not_dvd hp ha hg hi hcop ha_s hd_s hm_s hU_pos hP_pos hgu hUeq hn_eq hndU).1
  exact ⟨hcop_gU, hcop_iU, d_y, d_P, hdy_pos, hdP_pos, hd_eq, hcop_dyP, has_dy, hms_eq, hcond_eq⟩

/-- **THEOREM 4B (`k = 3` Branch 4 Pure-Cube `w² + w + 1 = y³` Exact Conductor Annihilation & Splitting):**
    If `w² + w + 1 = y³` in Branch 4, then on the max side:
    1. `Nat.Coprime g_max (w² + w + 1) ∧ Nat.Coprime i_max (w² + w + 1)`;
    2. `d_max = d_y * d_P` with `Nat.Coprime d_y d_P`, `a_max * d_y² = y`, `m_max = y * d_y`,
       AND the **EXACT** conductor identity **`g1_max * (2*w + 1)² = i1_max * d_P³`**! -/
theorem branch4_pure_cube_exact_conductor_annihilation (W : CanonicalThreeFullWitness)
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w y : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (hVw : V' = w * (w + 1)) (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2)
    (hw_cube : w ^ 2 + w + 1 = y ^ 3) :
    (W.σ = 1 →
      Nat.Coprime W.g (w ^ 2 + w + 1) ∧ Nat.Coprime W.i (w ^ 2 + w + 1) ∧
      ∃ d_y d_P : Nat, 0 < d_y ∧ 0 < d_P ∧ da = d_y * d_P ∧ Nat.Coprime d_y d_P ∧
        a' * d_y ^ 2 = y ∧ Nat.gcd W.g da * (2 * w + 1) ^ 2 = Nat.gcd W.i da * d_P ^ 3) ∧
    (W.σ = -1 →
      Nat.Coprime W.h (w ^ 2 + w + 1) ∧ Nat.Coprime W.j (w ^ 2 + w + 1) ∧
      ∃ d_y d_P : Nat, 0 < d_y ∧ 0 < d_P ∧ db = d_y * d_P ∧ Nat.Coprime d_y d_P ∧
        b' * d_y ^ 2 = y ∧ Nat.gcd W.h db * (2 * w + 1) ^ 2 = Nat.gcd W.j db * d_P ^ 3) := by
  have hy_pos : 0 < y := by cases y with | zero => simp at hw_cube | succ _ => omega
  obtain ⟨V1, m, l, hV1, hm, hl, hε1, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; dsimp only at hεx; omega
  subst hV_eq
  have hP1 : (chebP (V1 : Int) 1).natAbs = 4 * V1 + 1 := by
    have hI : (((chebP (V1 : Int) 1).natAbs : Nat) : Int) = ((4 * V1 + 1 : Nat) : Int) := by
      rw [chebP_natAbs_eq hV1 1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hI
  rw [hP1] at hdata
  have hU_eq : V1 + 1 = w ^ 2 + w + 1 := by
    rw [hVw]; have hI : ((w * (w + 1) + 1 : Nat) : Int) = ((w ^ 2 + w + 1 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    exact Int.ofNat.inj hI
  have h3V : 3 ∣ V1 := Nat.dvd_trans (by decide : 3 ∣ 24) h24V
  have hnd3U : ¬ (3 ∣ (w ^ 2 + w + 1)) := fun h3U => by
    rw [← hU_eq] at h3U; rcases h3V with ⟨c1, hc1⟩; rcases h3U with ⟨c2, hc2⟩; omega
  have hcopUP : ∀ p : Nat, IsPrime p → p ∣ (w ^ 2 + w + 1) → p ∣ (2 * w + 1) → False := by
    intro p hp hpU hp2w
    have hpP : p ∣ (4 * V1 + 1) := by rw [h4V1]; exact Nat.dvd_trans hp2w ⟨2 * w + 1, by rw [Nat.pow_succ, Nat.pow_one]⟩
    have hp3 : p ∣ 3 := by rw [← hP1] at hpP; rw [← hU_eq] at hpU; exact chebP_gcd_dvd hV1 hpU hpP
    have hp_eq3 : p = 3 := isPrime_eq_of_dvd hp isPrime_three hp3
    rw [hp_eq3] at hpU; exact hnd3U hpU
  constructor
  · intro hσ1
    rcases hdata with ⟨_, hU, _, hn1, _⟩ | ⟨hσm1, _, _, _, _⟩
    · rw [hU_eq] at hU; rw [hU_eq, h4V1] at hn1
      have ⟨h1, h2, d_y, d_P, h3, h4, h5, h6, h7, _, h9⟩ :=
        branch4_pure_cube_side_engine hy_pos hw_cube hcopUP W.ha1_pos W.hg_sf W.hi_sf W.hgi_cop ha' hda hm ha'_eq hU hn1
      exact ⟨h1, h2, d_y, d_P, h3, h4, h5, h6, h7, h9⟩
    · omega
  · intro hσm1
    rcases hdata with ⟨hσ1, _, _, _, _⟩ | ⟨_, hU, _, hn2, _⟩
    · omega
    · rw [hU_eq] at hU; rw [hU_eq, h4V1] at hn2
      have ⟨h1, h2, d_y, d_P, h3, h4, h5, h6, h7, _, h9⟩ :=
        branch4_pure_cube_side_engine hy_pos hw_cube hcopUP W.ha2_pos W.hh_sf W.hj_sf W.hhj_cop hb' hdb hl hb'_eq hU hn2
      exact ⟨h1, h2, d_y, d_P, h3, h4, h5, h6, h7, h9⟩

/-- **THEOREM 4C (`k = 3` Branch 4 Minimal Pure-Cube `w² + w + 1 = y³` ⇒ Exact `v_3 = 2` & 3-Full ABC Triple!):**
    On ANY minimal counterexample in Branch 4 with `w² + w + 1 = y³`:
    1. **`padicVal 3 (w * (w + 1)) = 2`** (exact!);
    2. The cubic Thue variables `(|a|, |b|, |a - b|)` form a pairwise-coprime **3-full ABC triple**
       `(A, B, C)` with `A + B = C ∨ A + C = B ∨ B + C = A`, where `A` and `B` are `ThreeFull` (coprime to 3),
       `C = 3 * D` (`ThreeFull D`, `3 ∤ D`), `8 ∣ A ∨ 8 ∣ B ∨ 8 ∣ D`, and `w = 3*A*B*C ∨ w + 1 = 3*A*B*C`! -/
theorem branch4_pure_cube_minimal_threefull_abc_triple
    {n : Nat} (hmin : ∀ m : Nat, 0 < m → m < n → ¬ (ThreeFull m ∧ ThreeFull (m + 1)))
    (W : CanonicalThreeFullWitness)
    (hW_eq : (W.n1 = n + 1 ∧ W.n2 = n) ∨ (W.n1 = n ∧ W.n2 = n + 1))
    {da db a' b' : Nat} (hda : 0 < da) (hdb : 0 < db) (ha' : 0 < a') (hb' : 0 < b')
    (ha'_eq : a' * da ^ 2 = W.g * W.u) (hb'_eq : b' * db ^ 2 = W.h * W.v)
    (ε : QuadInt) (hnorm : qnorm ((a' : Int) * (b' : Int)) ε = 1)
    (hpow : qpow ((a' : Int) * (b' : Int)) ε 3 =
      ⟨(a' : Int) * ((da * W.i * W.u : Nat) : Int) ^ 2 + (b' : Int) * ((db * W.j * W.v : Nat) : Int) ^ 2,
       2 * ((da * W.i * W.u : Nat) : Int) * ((db * W.j * W.v : Nat) : Int)⟩)
    {V' w y : Nat} (hV' : 1 ≤ V') (hεx : ε.x = 2 * (V' : Int) + 1)
    (h24V : 24 ∣ V') (hVw : V' = w * (w + 1)) (h4V1 : 4 * V' + 1 = (2 * w + 1) ^ 2)
    (hw_cube : w ^ 2 + w + 1 = y ^ 3) :
    padicVal 3 (w * (w + 1)) = 2 ∧
    ∃ A B C D : Nat, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      Nat.Coprime A B ∧ Nat.Coprime A C ∧ Nat.Coprime B C ∧
      (A + B = C ∨ A + C = B ∨ B + C = A) ∧
      ThreeFull A ∧ ¬ (3 ∣ A) ∧ ThreeFull B ∧ ¬ (3 ∣ B) ∧
      C = 3 * D ∧ ThreeFull D ∧ ¬ (3 ∣ D) ∧
      (8 ∣ A ∨ 8 ∣ B ∨ 8 ∣ D) ∧
      (w = 3 * A * B * C ∨ w + 1 = 3 * A * B * C) := by
  have ⟨hw_3f, hv3_12, hw_3000, _, _, _⟩ :=
    cube_branch4_minimal_descent hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨h9V, _, a, b, _, _, hcases⟩ :=
    branch4_pure_cube_eisenstein_thue_and_72_dvd W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1 hw_cube
  have hv3_ge2 : 2 ≤ padicVal 3 (w * (w + 1)) :=
    (le_padicVal_iff_pow_dvd (by decide) (by rw [← hVw]; omega)).mpr h9V
  have hv3_eq2 : padicVal 3 (w * (w + 1)) = 2 := by omega
  refine ⟨hv3_eq2, ?_⟩
  -- Shared extraction for M ∈ {w, w + 1} with M = 3 * |a| * |b| * |a - b|, 72 ∣ M, v3(M) = 2!
  have hextract : ∀ (M : Nat), (M = w ∨ M = w + 1) → 72 ∣ M →
      (M : Int) = -3 * a * b * (a - b) ∨ (M : Int) = 3 * a * b * (a - b) →
      (a ^ 3 - 3 * a ^ 2 * b + b ^ 3 = -1 ∨ a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = 1) →
      ∃ A B C D : Nat, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
        Nat.Coprime A B ∧ Nat.Coprime A C ∧ Nat.Coprime B C ∧
        (A + B = C ∨ A + C = B ∨ B + C = A) ∧
        ThreeFull A ∧ ¬ (3 ∣ A) ∧ ThreeFull B ∧ ¬ (3 ∣ B) ∧
        C = 3 * D ∧ ThreeFull D ∧ ¬ (3 ∣ D) ∧
        (8 ∣ A ∨ 8 ∣ B ∨ 8 ∣ D) ∧
        (w = 3 * A * B * C ∨ w + 1 = 3 * A * B * C) := by
    intro M hMw h72M hMeq hthue
    have hM_pos : 0 < M := by rcases hMw with rfl | rfl <;> omega
    have hM_3f_away3 : ∀ p : Nat, IsPrime p → p ≠ 3 → p ∣ M → p ^ 3 ∣ M := fun p hp hp3 hpM => by
      rcases hMw with rfl | rfl
      · exact (hw_3f p hp hp3).1 hpM
      · exact (hw_3f p hp hp3).2 hpM
    have hv3M : padicVal 3 M = 2 := by
      rcases hMw with hMw | hMw
      · rw [hMw] at h72M ⊢
        have hnd : ¬ (3 ∣ (w + 1)) := fun h => by
          have h3w : 3 ∣ w := Nat.dvd_trans (by decide : 3 ∣ 72) h72M
          rcases h3w with ⟨c1, hc1⟩; rcases h with ⟨c2, hc2⟩; omega
        rw [padicVal_mul isPrime_three (by omega) (by omega), padicVal_eq_zero_of_not_dvd hnd, Nat.add_zero] at hv3_eq2
        exact hv3_eq2
      · rw [hMw] at h72M ⊢
        have hnd : ¬ (3 ∣ w) := fun h => by
          have h3w1 : 3 ∣ (w + 1) := Nat.dvd_trans (by decide : 3 ∣ 72) h72M
          rcases h with ⟨c1, hc1⟩; rcases h3w1 with ⟨c2, hc2⟩; omega
        rw [padicVal_mul isPrime_three (by omega) (by omega), padicVal_eq_zero_of_not_dvd hnd, Nat.zero_add] at hv3_eq2
        exact hv3_eq2
    let X := a.natAbs
    let Y := b.natAbs
    let Z := (a - b).natAbs
    have hM_prod : M = 3 * X * Y * Z := by
      have h3abs : (3 : Int).natAbs = 3 := rfl
      rcases hMeq with h1 | h1
      · have h2 := congrArg Int.natAbs h1
        rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, h3abs] at h2
        exact h2
      · have h2 := congrArg Int.natAbs h1
        rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, h3abs] at h2
        exact h2
    have hX_pos : 0 < X := by cases h : X with | zero => rw [h] at hM_prod; simp at hM_prod; omega | succ _ => omega
    have hY_pos : 0 < Y := by cases h : Y with | zero => rw [h] at hM_prod; simp at hM_prod; omega | succ _ => omega
    have hZ_pos : 0 < Z := by cases h : Z with | zero => rw [h] at hM_prod; simp at hM_prod; omega | succ _ => omega
    have hcop_ab : ∀ p : Nat, IsPrime p → p ∣ X → p ∣ Y → False := fun p hp hpX hpY => by
      have hpa : (p : Int) ∣ a := int_dvd_iff_natAbs_dvd.mpr hpX
      have hpb : (p : Int) ∣ b := int_dvd_iff_natAbs_dvd.mpr hpY
      rcases hpa with ⟨ka, hka⟩; rcases hpb with ⟨kb, hkb⟩
      rcases hthue with ht1 | ht2
      · have h1 : (p : Int) ∣ (-1 : Int) := ⟨p ^ 2 * ka ^ 3 - 3 * p ^ 2 * ka ^ 2 * kb + p ^ 2 * kb ^ 3, by rw [← ht1, hka, hkb]; grind⟩
        have hd1 : p ∣ 1 := int_dvd_iff_natAbs_dvd.mp h1
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
      · have h1 : (p : Int) ∣ (1 : Int) := ⟨p ^ 2 * ka ^ 3 - 3 * p ^ 2 * ka * kb ^ 2 + p ^ 2 * kb ^ 3, by rw [← ht2, hka, hkb]; grind⟩
        have hd1 : p ∣ 1 := int_dvd_iff_natAbs_dvd.mp h1
        have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
    have hcopXY : Nat.Coprime X Y := by
      by_cases h : Nat.gcd X Y = 1
      · exact h
      · exfalso
        have hpos : 0 < Nat.gcd X Y := Nat.gcd_pos_of_pos_left _ hX_pos
        obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd X Y) (by omega)
        exact hcop_ab p hp (Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)) (Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _))
    have hcopXZ : Nat.Coprime X Z := by
      by_cases h : Nat.gcd X Z = 1
      · exact h
      · exfalso
        have hpos : 0 < Nat.gcd X Z := Nat.gcd_pos_of_pos_left _ hX_pos
        obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd X Z) (by omega)
        have hpa : (p : Int) ∣ a := int_dvd_iff_natAbs_dvd.mpr (Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _))
        have hpab : (p : Int) ∣ a - b := int_dvd_iff_natAbs_dvd.mpr (Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _))
        rcases hpa with ⟨ka, hka⟩; rcases hpab with ⟨kc, hkc⟩
        have hpb : (p : Int) ∣ b := ⟨ka - kc, by grind⟩
        exact hcop_ab p hp (Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)) (int_dvd_iff_natAbs_dvd.mp hpb)
    have hcopYZ : Nat.Coprime Y Z := by
      by_cases h : Nat.gcd Y Z = 1
      · exact h
      · exfalso
        have hpos : 0 < Nat.gcd Y Z := Nat.gcd_pos_of_pos_left _ hY_pos
        obtain ⟨p, hp, hpg⟩ := exists_isPrime_dvd (Nat.gcd Y Z) (by omega)
        have hpb : (p : Int) ∣ b := int_dvd_iff_natAbs_dvd.mpr (Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _))
        have hpab : (p : Int) ∣ a - b := int_dvd_iff_natAbs_dvd.mpr (Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _))
        rcases hpb with ⟨kb, hkb⟩; rcases hpab with ⟨kc, hkc⟩
        have hpa : (p : Int) ∣ a := ⟨kb + kc, by grind⟩
        exact hcop_ab p hp (int_dvd_iff_natAbs_dvd.mp hpa) (Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _))
    have hsum : X + Y = Z ∨ X + Z = Y ∨ Y + Z = X := by dsimp only [X, Y, Z]; omega
    have hv3_sum : padicVal 3 X + padicVal 3 Y + padicVal 3 Z = 1 := by
      rw [hM_prod, padicVal_mul isPrime_three (Nat.mul_pos (Nat.mul_pos (by omega) hX_pos) hY_pos) hZ_pos,
          padicVal_mul isPrime_three (Nat.mul_pos (by omega) hX_pos) hY_pos,
          padicVal_mul isPrime_three (by omega) hX_pos, padicVal_self (by decide)] at hv3M
      omega
    have h8_XYZ : 8 ∣ X * Y * Z := by
      have h8M : 8 ∣ M := Nat.dvd_trans (by decide : 8 ∣ 72) h72M
      rw [hM_prod, show 3 * X * Y * Z = 3 * (X * Y * Z) by simp only [Nat.mul_assoc]] at h8M
      exact (show Nat.Coprime 8 3 by decide).dvd_of_dvd_mul_left h8M
    -- Helper to assemble once we permute (A, B, C) so that v3(C) = 1 and v3(A) = v3(B) = 0!
    have hassemble : ∀ (A B C : Nat), 0 < A → 0 < B → 0 < C →
        Nat.Coprime A B → Nat.Coprime A C → Nat.Coprime B C →
        (A + B = C ∨ A + C = B ∨ B + C = A) →
        M = 3 * A * B * C →
        padicVal 3 A = 0 → padicVal 3 B = 0 → padicVal 3 C = 1 →
        ∃ D : Nat, 0 < D ∧ ThreeFull A ∧ ¬ (3 ∣ A) ∧ ThreeFull B ∧ ¬ (3 ∣ B) ∧
          C = 3 * D ∧ ThreeFull D ∧ ¬ (3 ∣ D) ∧ (8 ∣ A ∨ 8 ∣ B ∨ 8 ∣ D) ∧
          (w = 3 * A * B * C ∨ w + 1 = 3 * A * B * C) := by
      intro A B C hA hB hC hcAB hcAC hcBC _ hMABC hvA hvB hvC
      have hnd3A : ¬ (3 ∣ A) := fun h => by have := (padicVal_pos_iff_dvd (by decide) hA).mpr h; omega
      have hnd3B : ¬ (3 ∣ B) := fun h => by have := (padicVal_pos_iff_dvd (by decide) hB).mpr h; omega
      have h3C : 3 ∣ C := (padicVal_pos_iff_dvd (by decide) hC).mp (by omega)
      let D := C / 3
      have hC_eq : C = 3 * D := (Nat.mul_div_cancel' h3C).symm
      have hD_pos : 0 < D := Nat.div_pos (Nat.le_of_dvd hC h3C) (by decide)
      have hnd3D : ¬ (3 ∣ D) := fun h => by
        have h9C : 9 ∣ C := by rcases h with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have := (le_padicVal_iff_pow_dvd (by decide) hC).mp (show 2 ≤ padicVal 3 C by
          exact (le_padicVal_iff_pow_dvd (by decide) hC).mpr h9C)
        have h2 : 2 ≤ padicVal 3 C := (le_padicVal_iff_pow_dvd (by decide) hC).mpr h9C; omega
      have h3f_factor : ∀ (U V : Nat), 0 < U → 0 < V → Nat.Coprime U V → M = 3 * (U * V) → ¬ (3 ∣ U) → ThreeFull U := by
        intro U V hU hV hcUV hMUV hnd3U
        refine ⟨hU, fun p hp hpU => ?_⟩
        have hp_ne3 : p ≠ 3 := fun h => hnd3U (by rwa [← h])
        have hpM : p ∣ M := by rw [hMUV]; exact Nat.dvd_trans hpU (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
        have hp3M : p ^ 3 ∣ 3 * (U * V) := by rw [← hMUV]; exact hM_3f_away3 p hp hp_ne3 hpM
        have hndV : ¬ (p ∣ V) := fun hpV => by
          have hd1 : p ∣ 1 := by rw [← hcUV.gcd_eq_one]; exact Nat.dvd_gcd hpU hpV
          have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
        have hp3UV : p ^ 3 ∣ U * V := (Nat.Coprime.pow_left 3 (isPrime_coprime_of_ne hp isPrime_three hp_ne3)).dvd_of_dvd_mul_left hp3M
        exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_not_dvd hp hndV)).dvd_of_dvd_mul_right hp3UV
      have h3fA : ThreeFull A := h3f_factor A (B * C) hA (Nat.mul_pos hB hC) (hcAB.mul_right hcAC)
        (by rw [hMABC]; simp only [Nat.mul_assoc]) hnd3A
      have h3fB : ThreeFull B := h3f_factor B (A * C) hB (Nat.mul_pos hA hC) (hcAB.symm.mul_right hcBC)
        (by rw [hMABC]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]) hnd3B
      have h3fD : ThreeFull D := by
        refine ⟨hD_pos, fun p hp hpD => ?_⟩
        have hp_ne3 : p ≠ 3 := fun h => hnd3D (by rwa [← h])
        have hpC : p ∣ C := by rw [hC_eq]; exact Nat.dvd_trans hpD (Nat.dvd_mul_left _ _)
        have hpM : p ∣ M := by rw [hMABC]; exact Nat.dvd_trans hpC (Nat.dvd_mul_left _ _)
        have hp3M : p ^ 3 ∣ (3 * A * B) * C := by rw [← hMABC]; exact hM_3f_away3 p hp hp_ne3 hpM
        have hndA : ¬ (p ∣ A) := fun hpA => by
          have hd1 : p ∣ 1 := by rw [← hcAC.gcd_eq_one]; exact Nat.dvd_gcd hpA hpC
          have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
        have hndB : ¬ (p ∣ B) := fun hpB => by
          have hd1 : p ∣ 1 := by rw [← hcBC.gcd_eq_one]; exact Nat.dvd_gcd hpB hpC
          have := Nat.le_of_dvd (by omega) hd1; have := hp.1; omega
        have hcop_rest : Nat.Coprime (p ^ 3) (3 * A * B) :=
          Nat.Coprime.pow_left 3 (((isPrime_coprime_of_ne hp isPrime_three hp_ne3).mul_right
            (isPrime_coprime_of_not_dvd hp hndA)).mul_right (isPrime_coprime_of_not_dvd hp hndB))
        have hp3C : p ^ 3 ∣ 3 * D := by rw [← hC_eq]; exact hcop_rest.dvd_of_dvd_mul_left hp3M
        exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_ne hp isPrime_three hp_ne3)).dvd_of_dvd_mul_left hp3C
      have h8ABC : 8 ∣ A * B * C := by
        have h8M : 8 ∣ M := Nat.dvd_trans (by decide : 8 ∣ 72) h72M
        rw [hMABC, show 3 * A * B * C = 3 * (A * B * C) by simp only [Nat.mul_assoc]] at h8M
        exact (show Nat.Coprime 8 3 by decide).dvd_of_dvd_mul_left h8M
      have h8_one : 8 ∣ A ∨ 8 ∣ B ∨ 8 ∣ D := by
        have h2ABC : 2 ∣ A * B * C := Nat.dvd_trans (by decide : 2 ∣ 8) h8ABC
        rcases isPrime_dvd_mul isPrime_two h2ABC with h2AB | h2C
        · rcases isPrime_dvd_mul isPrime_two h2AB with h2A | h2B
          · left
            have hndB : ¬ (2 ∣ B) := fun h => by
              have hd1 : 2 ∣ 1 := by rw [← hcAB.gcd_eq_one]; exact Nat.dvd_gcd h2A h
              have := Nat.le_of_dvd (by omega) hd1; omega
            have hndC : ¬ (2 ∣ C) := fun h => by
              have hd1 : 2 ∣ 1 := by rw [← hcAC.gcd_eq_one]; exact Nat.dvd_gcd h2A h
              have := Nat.le_of_dvd (by omega) hd1; omega
            have hcopBC : Nat.Coprime 8 (B * C) :=
              Nat.Coprime.pow_left 3 ((isPrime_coprime_of_not_dvd isPrime_two hndB).mul_right (isPrime_coprime_of_not_dvd isPrime_two hndC))
            rw [Nat.mul_assoc] at h8ABC
            exact hcopBC.dvd_of_dvd_mul_right h8ABC
          · right; left
            have hndA : ¬ (2 ∣ A) := fun h => by
              have hd1 : 2 ∣ 1 := by rw [← hcAB.gcd_eq_one]; exact Nat.dvd_gcd h h2B
              have := Nat.le_of_dvd (by omega) hd1; omega
            have hndC : ¬ (2 ∣ C) := fun h => by
              have hd1 : 2 ∣ 1 := by rw [← hcBC.gcd_eq_one]; exact Nat.dvd_gcd h2B h
              have := Nat.le_of_dvd (by omega) hd1; omega
            have hcopAC : Nat.Coprime 8 (A * C) :=
              Nat.Coprime.pow_left 3 ((isPrime_coprime_of_not_dvd isPrime_two hndA).mul_right (isPrime_coprime_of_not_dvd isPrime_two hndC))
            have h8' : 8 ∣ B * (A * C) := by rwa [show B * (A * C) = A * B * C by simp only [Nat.mul_left_comm, Nat.mul_comm]]
            exact hcopAC.dvd_of_dvd_mul_right h8'
        · right; right
          have hndA : ¬ (2 ∣ A) := fun h => by
            have hd1 : 2 ∣ 1 := by rw [← hcAC.gcd_eq_one]; exact Nat.dvd_gcd h h2C
            have := Nat.le_of_dvd (by omega) hd1; omega
          have hndB : ¬ (2 ∣ B) := fun h => by
            have hd1 : 2 ∣ 1 := by rw [← hcBC.gcd_eq_one]; exact Nat.dvd_gcd h h2C
            have := Nat.le_of_dvd (by omega) hd1; omega
          have hcopAB : Nat.Coprime 8 (A * B) :=
            Nat.Coprime.pow_left 3 ((isPrime_coprime_of_not_dvd isPrime_two hndA).mul_right (isPrime_coprime_of_not_dvd isPrime_two hndB))
          have h8C : 8 ∣ 3 * D := by rw [← hC_eq]; exact hcopAB.dvd_of_dvd_mul_left h8ABC
          exact (show Nat.Coprime 8 3 by decide).dvd_of_dvd_mul_left h8C
      have hMw_eq : w = 3 * A * B * C ∨ w + 1 = 3 * A * B * C := by
        rcases hMw with rfl | rfl
        · exact Or.inl hMABC
        · exact Or.inr hMABC
      exact ⟨D, hD_pos, h3fA, hnd3A, h3fB, hnd3B, hC_eq, h3fD, hnd3D, h8_one, hMw_eq⟩
    have hv3_cases : (padicVal 3 X = 1 ∧ padicVal 3 Y = 0 ∧ padicVal 3 Z = 0) ∨
        (padicVal 3 X = 0 ∧ padicVal 3 Y = 1 ∧ padicVal 3 Z = 0) ∨
        (padicVal 3 X = 0 ∧ padicVal 3 Y = 0 ∧ padicVal 3 Z = 1) := by omega
    rcases hv3_cases with ⟨hX1, hY0, hZ0⟩ | ⟨hX0, hY1, hZ0⟩ | ⟨hX0, hY0, hZ1⟩
    · have hM' : M = 3 * Y * Z * X := by rw [hM_prod]; simp only [Nat.mul_left_comm, Nat.mul_comm]
      have hs' : Y + Z = X ∨ Y + X = Z ∨ Z + X = Y := by omega
      obtain ⟨D, hD⟩ := hassemble Y Z X hY_pos hZ_pos hX_pos hcopYZ hcopXY.symm hcopXZ.symm hs' hM' hY0 hZ0 hX1
      exact ⟨Y, Z, X, D, hY_pos, hZ_pos, hX_pos, hD.1, hcopYZ, hcopXY.symm, hcopXZ.symm, hs', hD.2⟩
    · have hM' : M = 3 * X * Z * Y := by rw [hM_prod]; simp only [Nat.mul_left_comm, Nat.mul_comm]
      have hs' : X + Z = Y ∨ X + Y = Z ∨ Z + Y = X := by omega
      obtain ⟨D, hD⟩ := hassemble X Z Y hX_pos hZ_pos hY_pos hcopXZ hcopXY hcopYZ.symm hs' hM' hX0 hZ0 hY1
      exact ⟨X, Z, Y, D, hX_pos, hZ_pos, hY_pos, hD.1, hcopXZ, hcopXY, hcopYZ.symm, hs', hD.2⟩
    · obtain ⟨D, hD⟩ := hassemble X Y Z hX_pos hY_pos hZ_pos hcopXY hcopXZ hcopYZ hsum hM_prod hX0 hY0 hZ1
      exact ⟨X, Y, Z, D, hX_pos, hY_pos, hZ_pos, hD.1, hcopXY, hcopXZ, hcopYZ, hsum, hD.2⟩
  rcases hcases with ⟨h72w, hw_eq, ht1⟩ | ⟨h72w1, hw1_eq, ht2⟩
  · exact hextract w (Or.inl rfl) h72w (Or.inl hw_eq) (Or.inl ht1)
  · exact hextract (w + 1) (Or.inr rfl) h72w1 (Or.inr (by simp only [Int.natCast_add, Int.natCast_one]; exact hw1_eq)) (Or.inr ht2)

/-! ## Round 23, Section 5: Pure-Kernel `w ≥ 10⁹` Certification, `1.6 × 10⁵⁵` Height Explosion, & Explicit ABC Killing (ZERO `native_decide`, ZERO `set_option`!) (Theorems 5A–5C) -/

private def stripD (q : Nat) : Nat → Nat → Nat
  | 0, x => x
  | f + 1, x => if x % q == 0 then stripD q f (x / q) else x

private def stripPrimesList : List Nat → Nat → Nat
  | [], m => m
  | p :: ps, m =>
    if m ≤ 1 then m
    else if p * p * p > m then 0
    else if m % p == 0 then
      if m % (p * p * p) != 0 then 0
      else stripPrimesList ps (stripD p 32 m)
    else stripPrimesList ps m

private def primesPart1 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]
private def primesPart2 : List Nat := [271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619]
private def primesPart3 : List Nat := [631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009]

private def not3FullLe1e9 (m : Nat) : Bool :=
  if m ≤ 1 then false
  else
    let m1 := stripPrimesList primesPart1 m
    if m1 == 0 then true
    else if m1 ≤ 1 then false
    else
      let m2 := stripPrimesList primesPart2 m1
      if m2 == 0 then true
      else if m2 ≤ 1 then false
      else
        let m3 := stripPrimesList primesPart3 m2
        m3 == 0 || m3 > 1

private def badQuadW (w : Nat) : Bool :=
  let u := w * w + w + 1
  if (u % 7 == 0 && u % 343 != 0) ||
     (u % 13 == 0 && u % 2197 != 0) ||
     (u % 19 == 0 && u % 6859 != 0) ||
     (u % 31 == 0 && u % 29791 != 0) ||
     (u % 37 == 0 && u % 50653 != 0) ||
     (u % 43 == 0 && u % 79507 != 0) then true
  else
    let q := 4 * w * (w + 1) + 3
    (q % 11 == 0 && q % 121 != 0) ||
    (q % 17 == 0 && q % 289 != 0) ||
    (q % 19 == 0 && q % 361 != 0) ||
    (q % 41 == 0 && q % 1681 != 0) ||
    (q % 43 == 0 && q % 1849 != 0)

private def checkCandidate (L w A : Nat) : Bool :=
  if w < 23 || w ≥ L then true
  else badQuadW w || not3FullLe1e9 A

private def checkB (L B : Nat) : Bool :=
  let b8 := B % 8
  (if b8 != 0 && b8 != 3 then true else checkCandidate L (3 * B - 1) (3 * B - 1)) &&
  (if b8 != 0 && b8 != 5 then true else checkCandidate L (3 * B) (3 * B + 1)) &&
  (if b8 != 0 && b8 != 1 then true else checkCandidate L (9 * B - 1) (9 * B - 1)) &&
  (if b8 != 0 && b8 != 7 then true else checkCandidate L (9 * B) (9 * B + 1))

private def checkA (L Bmax g4i5 : Nat) : Nat → Nat → Bool
  | 0, a =>
    if a == 0 || a % 3 == 0 then true
    else
      let B := a * a * a * g4i5
      if B > Bmax then true else checkB L B
  | d + 1, lo =>
    if lo * lo * lo * g4i5 > Bmax then true
    else checkA L Bmax g4i5 d lo && checkA L Bmax g4i5 d (lo + 2 ^ d)

private def checkG (L Bmax i5 : Nat) : Nat → Nat → Bool
  | 0, g =>
    if g == 0 || g % 3 == 0 then true
    else
      let g4i5 := g * g * g * g * i5
      if g4i5 > Bmax then true else checkA L Bmax g4i5 10 1
  | d + 1, lo =>
    if lo * lo * lo * lo * i5 > Bmax then true
    else checkG L Bmax i5 d lo && checkG L Bmax i5 d (lo + 2 ^ d)

private def checkI (L Bmax : Nat) : Nat → Nat → Bool
  | 0, i =>
    if i == 0 || i % 3 == 0 then true
    else
      let i5 := i * i * i * i * i
      if i5 > Bmax then true else checkG L Bmax i5 8 1
  | d + 1, lo =>
    if lo * lo * lo * lo * lo > Bmax then true
    else checkI L Bmax d lo && checkI L Bmax d (lo + 2 ^ d)

private def isPrimeBool (n : Nat) : Bool :=
  decide (2 ≤ n) && (minFactor n == n)

private theorem isPrimeBool_eq_true_iff {n : Nat} : isPrimeBool n = true ↔ IsPrime n := by
  dsimp only [isPrimeBool]
  rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨hn2, hmf⟩; exact isPrime_of_minFactor hn2 hmf
  · intro hp
    have ⟨hmf_p, hmf_d⟩ := minFactor_isPrime hp.1
    refine ⟨hp.1, ?_⟩
    rcases hp.2 (minFactor n) hmf_d with h1 | heq
    · have := hmf_p.1; omega
    · exact heq

private def noPrimePow2 (hi : Nat) : Nat → Nat → Bool
  | 0, lo => decide (lo > hi) || !isPrimeBool lo
  | d + 1, lo =>
    if lo > hi then true
    else noPrimePow2 hi d lo && noPrimePow2 hi d (lo + 2 ^ d)

private theorem noPrimePow2_sound (hi : Nat) :
    ∀ d lo : Nat, noPrimePow2 hi d lo = true →
      ∀ r : Nat, IsPrime r → lo ≤ r → r ≤ hi → r < lo + 2 ^ d → False
  | 0, lo, hchk, r, hr, hlo, hhi, hlt => by
    have hr_eq : r = lo := by omega
    subst hr_eq
    simp only [noPrimePow2, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    rcases hchk with hgt | hnp
    · omega
    · have := isPrimeBool_eq_true_iff.mpr hr; rw [this] at hnp; contradiction
  | d + 1, lo, hchk, r, hr, hlo, hhi, hlt => by
    simp only [noPrimePow2] at hchk
    split at hchk
    · omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hmid : r < lo + 2 ^ d
      · exact noPrimePow2_sound hi d lo hchk.1 r hr hlo hhi hmid
      · have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
        exact noPrimePow2_sound hi d (lo + 2 ^ d) hchk.2 r hr (by omega) hhi (by omega)

private def checkCovers (hi : Nat) : Nat → List Nat → Bool
  | lo, [] => decide (hi < lo + 32) && noPrimePow2 hi 5 lo
  | lo, p :: rest =>
    decide (lo ≤ p) && decide (p ≤ hi) && decide (p < lo + 32) &&
    isPrimeBool p && noPrimePow2 (p - 1) 5 lo && checkCovers hi (p + 1) rest

private def CoversRange (lo hi : Nat) : List Nat → Prop
  | [] => ∀ r : Nat, IsPrime r → lo ≤ r → hi < r
  | p :: rest => IsPrime p ∧ lo ≤ p ∧ (∀ r : Nat, IsPrime r → lo ≤ r → r < p → False) ∧ CoversRange (p + 1) hi rest

private theorem checkCovers_sound (hi : Nat) :
    ∀ (ps : List Nat) (lo : Nat), checkCovers hi lo ps = true → CoversRange lo hi ps
  | [], lo, hchk => by
    simp only [checkCovers, Bool.and_eq_true, decide_eq_true_eq] at hchk
    intro r hr hlo
    by_cases hle : r ≤ hi
    · exact False.elim (noPrimePow2_sound hi 5 lo hchk.2 r hr hlo hle (by omega))
    · omega
  | p :: rest, lo, hchk => by
    simp only [checkCovers, Bool.and_eq_true, decide_eq_true_eq] at hchk
    refine ⟨isPrimeBool_eq_true_iff.mp hchk.1.1.2, hchk.1.1.1.1.1, ?_, checkCovers_sound hi rest (p + 1) hchk.2⟩
    intro r hr hlo hlt
    exact noPrimePow2_sound (p - 1) 5 lo hchk.1.2 r hr hlo (by omega) (by omega)

private theorem cert_covers_part1 : checkCovers 270 2 primesPart1 = true := by decide
private theorem cert_covers_part2 : checkCovers 630 271 primesPart2 = true := by decide
private theorem cert_covers_part3 : checkCovers 1009 631 primesPart3 = true := by decide

private theorem cert_r23_c1 : checkA 1000000000 333333333 1 10 1 = true := by decide
private theorem cert_r23_c2 : checkG 1000000000 333333333 1 8 2 = true := by decide
private theorem cert_r23_c3 : checkI 1000000000 333333333 3 2 = true := by decide
private theorem cert_r23_c4 : checkI 1000000000 333333333 6 10 = true := by decide

private theorem stripD_away_sound {q : Nat} (hq : IsPrime q) :
    ∀ f m : Nat, 0 < m → m < 2 ^ f →
      (∀ r : Nat, IsPrime r → r ≠ q → r ∣ m → r ^ 3 ∣ m) →
      0 < stripD q f m ∧ stripD q f m ≤ m ∧ ¬ (q ∣ stripD q f m) ∧
      (∀ r : Nat, IsPrime r → r ∣ stripD q f m → r ∣ m) ∧
      (∀ r : Nat, IsPrime r → r ≠ q → r ∣ stripD q f m → r ^ 3 ∣ stripD q f m)
  | 0, m, hm_pos, hm_lt, _ => by simp at hm_lt; omega
  | f + 1, m, hm_pos, hm_lt, h3f => by
    simp only [stripD]
    by_cases hqm : m % q = 0
    · have hbeq : (m % q == 0) = true := beq_iff_eq.mpr hqm
      rw [hbeq]; simp only [↓reduceIte]
      have hqdvd : q ∣ m := Nat.dvd_of_mod_eq_zero hqm
      have hm_eq : m = q * (m / q) := (Nat.mul_div_cancel' hqdvd).symm
      have hm'_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm_pos hqdvd) (isPrime_pos hq)
      have hm'_le : m / q ≤ m := Nat.div_le_self m q
      have hm'_lt : m / q < 2 ^ f := by
        have hq2 := hq.1
        have h2m : 2 * (m / q) ≤ m :=
          calc 2 * (m / q) ≤ q * (m / q) := Nat.mul_le_mul_right (m / q) hq2
            _ = m := hm_eq.symm
        rw [Nat.pow_succ, Nat.mul_comm] at hm_lt; omega
      have h3f' : ∀ r : Nat, IsPrime r → r ≠ q → r ∣ m / q → r ^ 3 ∣ m / q := by
        intro r hr hrq hrm'
        have hrm : r ∣ m := Nat.dvd_trans hrm' ⟨q, by rw [Nat.mul_comm, ← hm_eq]⟩
        have hr3m : r ^ 3 ∣ q * (m / q) := by rw [← hm_eq]; exact h3f r hr hrq hrm
        exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_ne hr hq hrq)).dvd_of_dvd_mul_left hr3m
      have ih := stripD_away_sound hq f (m / q) hm'_pos hm'_lt h3f'
      exact ⟨ih.1, Nat.le_trans ih.2.1 hm'_le, ih.2.2.1,
        fun r hr hrd => Nat.dvd_trans (ih.2.2.2.1 r hr hrd) ⟨q, by rw [Nat.mul_comm, ← hm_eq]⟩,
        ih.2.2.2.2⟩
    · have hbeq : (m % q == 0) = false := beq_eq_false_iff_ne.mpr hqm
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hndq : ¬ (q ∣ m) := fun h => hqm (Nat.mod_eq_zero_of_dvd h)
      exact ⟨hm_pos, Nat.le_refl m, hndq, fun _ _ h => h, h3f⟩

private theorem stripD_threefull_sound {q m : Nat} (hq : IsPrime q) (hm : ThreeFull m) (hlt : m < 2 ^ 32) :
    ThreeFull (stripD q 32 m) ∧ stripD q 32 m ≤ m ∧ ¬ (q ∣ stripD q 32 m) ∧
    (∀ r : Nat, IsPrime r → r ∣ stripD q 32 m → r ∣ m) := by
  have ⟨hpos, hle, hndq, hdvd, h3f⟩ := stripD_away_sound hq 32 m hm.1 hlt (fun r hr _ hrm => hm.2 r hr hrm)
  refine ⟨⟨hpos, fun r hr hrd => ?_⟩, hle, hndq, hdvd⟩
  have hrq : r ≠ q := fun heq => by subst heq; exact hndq hrd
  exact h3f r hr hrq hrd

private theorem stripPrimesList_sound {hi : Nat} :
    ∀ (ps : List Nat) (lo m : Nat),
      CoversRange lo hi ps → ThreeFull m → m < 2 ^ 32 →
      (∀ r : Nat, IsPrime r → r ∣ m → lo ≤ r) →
      let m' := stripPrimesList ps m
      ThreeFull m' ∧ m' ≤ m ∧ m' < 2 ^ 32 ∧ (∀ r : Nat, IsPrime r → r ∣ m' → hi < r)
  | [], lo, m, hcov, hm3, hlt, hge => ⟨hm3, Nat.le_refl m, hlt, fun r hr hrm => hcov r hr (hge r hr hrm)⟩
  | p :: rest, lo, m, hcov, hm3, hlt, hge => by
    rcases hcov with ⟨hp, hlop, hnop, hcov_rest⟩
    simp only [stripPrimesList]
    by_cases hm1 : m ≤ 1
    · rw [if_pos hm1]
      have hm_eq1 : m = 1 := by have := hm3.1; omega
      subst hm_eq1
      exact ⟨hm3, Nat.le_refl 1, hlt, fun r hr hr1 => by have := Nat.le_of_dvd (by omega) hr1; have := hr.1; omega⟩
    · rw [if_neg hm1]
      have hge_p : ∀ r : Nat, IsPrime r → r ∣ m → p ≤ r := fun r hr hrm => by
        have hrlo := hge r hr hrm
        by_cases hltp : r < p
        · exact False.elim (hnop r hr hrlo hltp)
        · omega
      have hnot_gt : ¬ (p * p * p > m) := by
        obtain ⟨r, hr, hrm⟩ := exists_isPrime_dvd m (by omega)
        have hpr : p ≤ r := hge_p r hr hrm
        have hr3m : r ^ 3 ≤ m := Nat.le_of_dvd hm3.1 (hm3.2 r hr hrm)
        have hp3_eq : p * p * p = p ^ 3 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        have hp3_le : p ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hpr 3
        omega
      rw [if_neg hnot_gt]
      by_cases hpm : m % p = 0
      · have hbeq : (m % p == 0) = true := beq_iff_eq.mpr hpm
        rw [hbeq]; simp only [↓reduceIte]
        have hp_dvd : p ∣ m := Nat.dvd_of_mod_eq_zero hpm
        have hp3_dvd : p * p * p ∣ m := by
          rw [show p * p * p = p ^ 3 by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]]
          exact hm3.2 p hp hp_dvd
        have hne_false : (m % (p * p * p) != 0) = false := by
          simp [Nat.mod_eq_zero_of_dvd hp3_dvd]
        rw [hne_false]; simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨h3f1, hle1, hndp1, hdvd1⟩ := stripD_threefull_sound hp hm3 hlt
        have hge1 : ∀ r : Nat, IsPrime r → r ∣ stripD p 32 m → p + 1 ≤ r := fun r hr hr1 => by
          have hrm := hdvd1 r hr hr1
          have hpr := hge_p r hr hrm
          have hrne : r ≠ p := fun heq => by subst heq; exact hndp1 hr1
          omega
        have ih := stripPrimesList_sound rest (p + 1) (stripD p 32 m) hcov_rest h3f1 (by omega) hge1
        exact ⟨ih.1, Nat.le_trans ih.2.1 hle1, ih.2.2.1, ih.2.2.2⟩
      · have hbeq : (m % p == 0) = false := beq_eq_false_iff_ne.mpr hpm
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hndp : ¬ (p ∣ m) := fun h => hpm (Nat.mod_eq_zero_of_dvd h)
        have hge1 : ∀ r : Nat, IsPrime r → r ∣ m → p + 1 ≤ r := fun r hr hrm => by
          have hpr := hge_p r hr hrm
          have hrne : r ≠ p := fun heq => hndp (by rwa [← heq])
          omega
        exact stripPrimesList_sound rest (p + 1) m hcov_rest hm3 hlt hge1

private theorem not3FullLe1e9_sound {m : Nat} (hchk : not3FullLe1e9 m = true) (hle : m ≤ 10 ^ 9 + 1) :
    ¬ ThreeFull m := by
  intro hm3
  have hcov1 : CoversRange 2 270 primesPart1 := checkCovers_sound 270 primesPart1 2 cert_covers_part1
  have hcov2 : CoversRange 271 630 primesPart2 := checkCovers_sound 630 primesPart2 271 cert_covers_part2
  have hcov3 : CoversRange 631 1009 primesPart3 := checkCovers_sound 1009 primesPart3 631 cert_covers_part3
  have hlt32 : m < 2 ^ 32 := by omega
  simp only [not3FullLe1e9] at hchk
  split at hchk
  · contradiction
  · have ⟨hm1_3f, hm1_le, hm1_32, hm1_gt⟩ := stripPrimesList_sound primesPart1 2 m hcov1 hm3 hlt32 (fun r hr _ => hr.1)
    have hm1_ne0 : (stripPrimesList primesPart1 m == 0) = false := beq_eq_false_iff_ne.mpr (by have := hm1_3f.1; omega)
    rw [hm1_ne0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    split at hchk
    · contradiction
    · have ⟨hm2_3f, hm2_le, hm2_32, hm2_gt⟩ := stripPrimesList_sound primesPart2 271 _ hcov2 hm1_3f hm1_32 (fun r hr h => by have := hm1_gt r hr h; omega)
      have hm2_ne0 : (stripPrimesList primesPart2 (stripPrimesList primesPart1 m) == 0) = false := beq_eq_false_iff_ne.mpr (by have := hm2_3f.1; omega)
      rw [hm2_ne0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      split at hchk
      · contradiction
      · have ⟨hm3_3f, hm3_le, _, hm3_gt⟩ := stripPrimesList_sound primesPart3 631 _ hcov3 hm2_3f hm2_32 (fun r hr h => by have := hm2_gt r hr h; omega)
        have hm3_eq1 : stripPrimesList primesPart3 (stripPrimesList primesPart2 (stripPrimesList primesPart1 m)) = 1 := by
          let m3 := stripPrimesList primesPart3 (stripPrimesList primesPart2 (stripPrimesList primesPart1 m))
          by_cases hgt1 : 1 < m3
          · exfalso
            obtain ⟨r, hr, hrm3⟩ := exists_isPrime_dvd m3 (by omega)
            have hr1010 : 1010 ≤ r := by have := hm3_gt r hr hrm3; omega
            have hr3 : 1010 ^ 3 ≤ m3 := Nat.le_trans (Nat.pow_le_pow_left hr1010 3) (Nat.le_of_dvd hm3_3f.1 (hm3_3f.2 r hr hrm3))
            have htot : m3 ≤ 10 ^ 9 + 1 := Nat.le_trans hm3_le (Nat.le_trans hm2_le (Nat.le_trans hm1_le hle))
            omega
          · have := hm3_3f.1; omega
        rw [hm3_eq1] at hchk; simp at hchk

private theorem isPrime_thirtyone : IsPrime 31 := isPrime_of_minFactor (by decide) (by decide)
private theorem isPrime_thirtyseven : IsPrime 37 := isPrime_of_minFactor (by decide) (by decide)
private theorem isPrime_fortythree : IsPrime 43 := isPrime_of_minFactor (by decide) (by decide)

private theorem badQuadW_false_of_branch4 {w : Nat}
    (hU3 : ThreeFull (w ^ 2 + w + 1))
    (hQ2 : ∀ p : Nat, IsPrime p → p ∣ (4 * (w * (w + 1)) + 3) → p ≠ 3 → p ^ 2 ∣ (4 * (w * (w + 1)) + 3)) :
    badQuadW w = false := by
  have hchk3 : ∀ p : Nat, IsPrime p → ((w * w + w + 1) % p == 0 && (w * w + w + 1) % (p ^ 3) != 0) = false := by
    intro p hp
    have hu_eq : w * w + w + 1 = w ^ 2 + w + 1 := by rw [Nat.pow_succ, Nat.pow_one]
    rw [hu_eq]
    by_cases hpm : (w ^ 2 + w + 1) % p = 0
    · have hdvd : p ∣ w ^ 2 + w + 1 := Nat.dvd_of_mod_eq_zero hpm
      have hp3 : p ^ 3 ∣ w ^ 2 + w + 1 := hU3.2 p hp hdvd
      simp [Nat.mod_eq_zero_of_dvd hp3]
    · simp [hpm]
  have hchk2 : ∀ p : Nat, IsPrime p → p ≠ 3 → ((4 * w * (w + 1) + 3) % p == 0 && (4 * w * (w + 1) + 3) % (p ^ 2) != 0) = false := by
    intro p hp hp3
    have hq_eq : 4 * w * (w + 1) + 3 = 4 * (w * (w + 1)) + 3 := by rw [Nat.mul_assoc]
    rw [hq_eq]
    by_cases hpm : (4 * (w * (w + 1)) + 3) % p = 0
    · have hdvd : p ∣ 4 * (w * (w + 1)) + 3 := Nat.dvd_of_mod_eq_zero hpm
      have hp2 : p ^ 2 ∣ 4 * (w * (w + 1)) + 3 := hQ2 p hp hdvd hp3
      simp [Nat.mod_eq_zero_of_dvd hp2]
    · simp [hpm]
  dsimp only [badQuadW]
  have h7 := hchk3 7 isPrime_seven
  have h13 := hchk3 13 isPrime_thirteen
  have h19 := hchk3 19 isPrime_nineteen
  have h31 := hchk3 31 isPrime_thirtyone
  have h37 := hchk3 37 isPrime_thirtyseven
  have h43 := hchk3 43 isPrime_fortythree
  have q11 := hchk2 11 isPrime_eleven (by decide)
  have q17 := hchk2 17 isPrime_seventeen (by decide)
  have q19 := hchk2 19 isPrime_nineteen (by decide)
  have q41 := hchk2 41 isPrime_fortyone (by decide)
  have q43 := hchk2 43 isPrime_fortythree (by decide)
  simp only [show (7 ^ 3 : Nat) = 343 by decide, show (13 ^ 3 : Nat) = 2197 by decide,
    show (19 ^ 3 : Nat) = 6859 by decide, show (31 ^ 3 : Nat) = 29791 by decide,
    show (37 ^ 3 : Nat) = 50653 by decide, show (43 ^ 3 : Nat) = 79507 by decide] at h7 h13 h19 h31 h37 h43
  simp only [show (11 ^ 2 : Nat) = 121 by decide, show (17 ^ 2 : Nat) = 289 by decide,
    show (19 ^ 2 : Nat) = 361 by decide, show (41 ^ 2 : Nat) = 1681 by decide,
    show (43 ^ 2 : Nat) = 1849 by decide] at q11 q17 q19 q41 q43
  rw [h7, h13, h19, h31, h37, h43, q11, q17, q19, q41, q43]
  rfl

private theorem checkA_sound (L Bmax g4i5 : Nat) :
    ∀ d lo : Nat, checkA L Bmax g4i5 d lo = true →
      ∀ a : Nat, lo ≤ a → a < lo + 2 ^ d → a ≠ 0 → a % 3 ≠ 0 →
        a * a * a * g4i5 ≤ Bmax → checkB L (a * a * a * g4i5) = true
  | 0, lo, hchk, a, hlo, hlt, ha0, ha3, hB => by
    have ha_eq : a = lo := by omega
    subst ha_eq
    simp only [checkA] at hchk
    have hcond : (a == 0 || a % 3 == 0) = false := by simp [ha0, ha3]
    rw [hcond] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    split at hchk
    · omega
    · exact hchk
  | d + 1, lo, hchk, a, hlo, hlt, ha0, ha3, hB => by
    simp only [checkA] at hchk
    split at hchk
    · exfalso
      have h1 : lo * lo * lo * g4i5 ≤ a * a * a * g4i5 :=
        Nat.mul_le_mul_right g4i5 (Nat.mul_le_mul (Nat.mul_le_mul hlo hlo) hlo)
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hmid : a < lo + 2 ^ d
      · exact checkA_sound L Bmax g4i5 d lo hchk.1 a hlo hmid ha0 ha3 hB
      · have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
        exact checkA_sound L Bmax g4i5 d (lo + 2 ^ d) hchk.2 a (by omega) (by omega) ha0 ha3 hB

private theorem checkG_sound (L Bmax i5 : Nat) :
    ∀ d lo : Nat, checkG L Bmax i5 d lo = true →
      ∀ g : Nat, lo ≤ g → g < lo + 2 ^ d → g ≠ 0 → g % 3 ≠ 0 →
        g * g * g * g * i5 ≤ Bmax → checkA L Bmax (g * g * g * g * i5) 10 1 = true
  | 0, lo, hchk, g, hlo, hlt, hg0, hg3, hB => by
    have hg_eq : g = lo := by omega
    subst hg_eq
    simp only [checkG] at hchk
    have hcond : (g == 0 || g % 3 == 0) = false := by simp [hg0, hg3]
    rw [hcond] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    split at hchk
    · omega
    · exact hchk
  | d + 1, lo, hchk, g, hlo, hlt, hg0, hg3, hB => by
    simp only [checkG] at hchk
    split at hchk
    · exfalso
      have h1 : lo * lo * lo * lo * i5 ≤ g * g * g * g * i5 :=
        Nat.mul_le_mul_right i5 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hlo hlo) hlo) hlo)
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hmid : g < lo + 2 ^ d
      · exact checkG_sound L Bmax i5 d lo hchk.1 g hlo hmid hg0 hg3 hB
      · have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
        exact checkG_sound L Bmax i5 d (lo + 2 ^ d) hchk.2 g (by omega) (by omega) hg0 hg3 hB

private theorem checkI_sound (L Bmax : Nat) :
    ∀ d lo : Nat, checkI L Bmax d lo = true →
      ∀ i : Nat, lo ≤ i → i < lo + 2 ^ d → i ≠ 0 → i % 3 ≠ 0 →
        i * i * i * i * i ≤ Bmax → checkG L Bmax (i * i * i * i * i) 8 1 = true
  | 0, lo, hchk, i, hlo, hlt, hi0, hi3, hB => by
    have hi_eq : i = lo := by omega
    subst hi_eq
    simp only [checkI] at hchk
    have hcond : (i == 0 || i % 3 == 0) = false := by simp [hi0, hi3]
    rw [hcond] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    split at hchk
    · omega
    · exact hchk
  | d + 1, lo, hchk, i, hlo, hlt, hi0, hi3, hB => by
    simp only [checkI] at hchk
    split at hchk
    · exfalso
      have h1 : lo * lo * lo * lo * lo ≤ i * i * i * i * i :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hlo hlo) hlo) hlo) hlo
      omega
    · simp only [Bool.and_eq_true] at hchk
      by_cases hmid : i < lo + 2 ^ d
      · exact checkI_sound L Bmax d lo hchk.1 i hlo hmid hi0 hi3 hB
      · have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
        exact checkI_sound L Bmax d (lo + 2 ^ d) hchk.2 i (by omega) (by omega) hi0 hi3 hB

/-- **THEOREM 5A (`k = 3` Branch 4 Minimal-Counterexample Pure-Kernel `w ≥ 10⁹` Certification — ZERO `native_decide`, ZERO `set_option`!):**
    On ANY minimal counterexample in Branch 4 of `k = 3`, **`1000000000 ≤ w`**! -/
theorem branch4_minimal_w_ge_1e9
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
    1000000000 ≤ w := by
  have ⟨hU3, _, _, hw23, _⟩ :=
    cube_branch4_eisenstein_3full_and_thue W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨_, _, _, _, hQ2_raw⟩ :=
    branch4_Q1_2full_away3_and_mod8_primes W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V h4V1
  have ⟨hw_3f, hv3_12, _, _, _, _⟩ :=
    cube_branch4_minimal_descent hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  by_cases hlt : w < 1000000000
  · exfalso
    have hbad_f : badQuadW w = false :=
      badQuadW_false_of_branch4 hU3 (fun p hp hpQ hp3 => by rw [← hVw] at hpQ ⊢; exact (hQ2_raw p hp hpQ hp3).1)
    have h8V : 8 ∣ w * (w + 1) := by rw [← hVw]; exact Nat.dvd_trans (by decide : 8 ∣ 24) h24V
    have h3V : 3 ∣ w * (w + 1) := by rw [← hVw]; exact Nat.dvd_trans (by decide : 3 ∣ 24) h24V
    -- Helper: given ThreeFull B with ¬(3 ∣ B) and B ≤ 333333333, cert_r23_c1..c4 prove checkB 1000000000 B = true!
    have hcheckB_true : ∀ B : Nat, ThreeFull B → ¬ (3 ∣ B) → B ≤ 333333333 → checkB 1000000000 B = true := by
      intro B hB3 hnd3B hBle
      obtain ⟨a, g, i, ha, hg, hi, _, hBeq⟩ := exists_canonical_threefull B hB3
      have hB_mul : B = a * a * a * (g * g * g * g * (i * i * i * i * i)) := by
        rw [hBeq]
        have ha3 : a ^ 3 = a * a * a := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        have hg4 : g ^ 4 = g * g * g * g := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        have hi5 : i ^ 5 = i * i * i * i * i := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        rw [ha3, hg4, hi5, Nat.mul_assoc]
      have ha3_ne : a % 3 ≠ 0 := fun h => hnd3B (by
        rw [hBeq]
        have h3a : 3 ∣ a := Nat.dvd_of_mod_eq_zero h
        have h3a3 : 3 ∣ a ^ 3 := Nat.dvd_trans h3a ⟨a ^ 2, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        exact Nat.dvd_trans h3a3 (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)))
      have hg3_ne : g % 3 ≠ 0 := fun h => hnd3B (by
        rw [hBeq]
        have h3g : 3 ∣ g := Nat.dvd_of_mod_eq_zero h
        have h3g4 : 3 ∣ g ^ 4 := Nat.dvd_trans h3g ⟨g ^ 3, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        exact Nat.dvd_trans h3g4 (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)))
      have hi3_ne : i % 3 ≠ 0 := fun h => hnd3B (by
        rw [hBeq]
        have h3i : 3 ∣ i := Nat.dvd_of_mod_eq_zero h
        have h3i5 : 3 ∣ i ^ 5 := Nat.dvd_trans h3i ⟨i ^ 4, by rw [Nat.pow_succ, Nat.mul_comm]⟩
        exact Nat.dvd_trans h3i5 (Nat.dvd_mul_left _ _))
      have ha_pos1 : 1 ≤ a ^ 3 := Nat.pow_pos ha
      have hg_pos1 : 1 ≤ g ^ 4 := Nat.pow_pos hg.1
      have hi_pos1 : 1 ≤ i ^ 5 := Nat.pow_pos hi.1
      have ha3_le : a ^ 3 ≤ 333333333 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul_left (a ^ 3) hg_pos1) hi_pos1; omega
      have hg4_le : g ^ 4 ≤ 333333333 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul_right (g ^ 4) ha_pos1) hi_pos1; omega
      have hi5_le : i ^ 5 ≤ 333333333 := by
        have h1 := Nat.mul_le_mul_right (i ^ 5) (Nat.mul_le_mul ha_pos1 hg_pos1); omega
      have ha_lt : a < 1 + 2 ^ 10 := by
        by_cases hge : 1 + 2 ^ 10 ≤ a
        · have := Nat.pow_le_pow_left hge 3; omega
        · omega
      have hg_lt : g < 1 + 2 ^ 8 := by
        by_cases hge : 1 + 2 ^ 8 ≤ g
        · have := Nat.pow_le_pow_left hge 4; omega
        · omega
      have hi_lt : i < 10 + 2 ^ 6 := by
        by_cases hge : 10 + 2 ^ 6 ≤ i
        · have := Nat.pow_le_pow_left hge 5; omega
        · omega
      have hg4i5_le : g * g * g * g * (i * i * i * i * i) ≤ 333333333 := by
        have h1 : 1 * (g * g * g * g * (i * i * i * i * i)) ≤ (a * a * a) * (g * g * g * g * (i * i * i * i * i)) :=
          Nat.mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos ha ha) ha)
        omega
      have hi5_le' : i * i * i * i * i ≤ 333333333 := by
        have : i ^ 5 = i * i * i * i * i := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        omega
      rw [hB_mul]
      by_cases hi1 : i = 1
      · subst hi1
        simp only [Nat.mul_one] at hg4i5_le hB_mul ⊢
        by_cases hg1 : g = 1
        · subst hg1
          simp only [Nat.mul_one] at hB_mul ⊢
          have hok := checkA_sound 1000000000 333333333 1 10 1 cert_r23_c1 a ha ha_lt (by omega) ha3_ne (by omega)
          simpa only [Nat.mul_one] using hok
        · have hA_ok := checkG_sound 1000000000 333333333 1 8 2 cert_r23_c2 g (by have := hg.1; omega) (by omega) (by have := hg.1; omega) hg3_ne (by simpa using hg4i5_le)
          simp only [Nat.mul_one] at hA_ok
          exact checkA_sound 1000000000 333333333 (g * g * g * g) 10 1 hA_ok a ha ha_lt (by omega) ha3_ne (by omega)
      · have hG_ok : checkG 1000000000 333333333 (i * i * i * i * i) 8 1 = true := by
          by_cases hi10 : i < 10
          · exact checkI_sound 1000000000 333333333 3 2 cert_r23_c3 i (by have := hi.1; omega) (by omega) (by have := hi.1; omega) hi3_ne hi5_le'
          · exact checkI_sound 1000000000 333333333 6 10 cert_r23_c4 i (by omega) hi_lt (by have := hi.1; omega) hi3_ne hi5_le'
        have hA_ok := checkG_sound 1000000000 333333333 (i * i * i * i * i) 8 1 hG_ok g hg.1 hg_lt (by have := hg.1; omega) hg3_ne hg4i5_le
        exact checkA_sound 1000000000 333333333 (g * g * g * g * (i * i * i * i * i)) 10 1 hA_ok a ha ha_lt (by omega) ha3_ne (by omega)
    have hcand_false : ∀ A : Nat, ThreeFull A → A ≤ 10 ^ 9 + 1 → checkCandidate 1000000000 w A = false := by
      intro A hA3 hAle
      dsimp only [checkCandidate]
      have hcond : (w < 23 || w ≥ 1000000000) = false := by simp [show ¬ (w < 23) by omega, show ¬ (1000000000 ≤ w) by omega]
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte, hbad_f, Bool.false_or]
      cases h : not3FullLe1e9 A with
      | false => rfl
      | true => exact absurd hA3 (not3FullLe1e9_sound h hAle)
    -- Split by 3 ∣ w vs 3 ∣ (w + 1), and padicVal 3 = 1 vs 2!
    rcases isPrime_dvd_mul isPrime_three h3V with h3w | h3w1
    · have hnd3_w1 : ¬ (3 ∣ (w + 1)) := fun h => by rcases h3w with ⟨c1, hc1⟩; rcases h with ⟨c2, hc2⟩; omega
      have hA3 : ThreeFull (w + 1) := ⟨by omega, fun p hp hpU =>
        (hw_3f p hp (fun h => hnd3_w1 (by rwa [← h]))).2 hpU⟩
      have hcf := hcand_false (w + 1) hA3 (by omega)
      rw [padicVal_mul isPrime_three (by omega) (by omega), padicVal_eq_zero_of_not_dvd hnd3_w1, Nat.add_zero] at hv3_12
      rcases hv3_12 with hv1 | hv2
      · let B := w / 3
        have hw_eq : w = 3 * B := (Nat.mul_div_cancel' h3w).symm
        have hnd3B : ¬ (3 ∣ B) := fun h => by
          have h9w : 3 ^ 2 ∣ w := by rcases h with ⟨k, hk⟩; exact ⟨k, by omega⟩
          have := (le_padicVal_iff_pow_dvd (by decide) (by omega)).mpr h9w; omega
        have hB3 : ThreeFull B := ⟨by omega, fun p hp hpB => by
          have hp_ne3 : p ≠ 3 := fun h => hnd3B (by rwa [← h])
          have hp3w : p ^ 3 ∣ 3 * B := by rw [← hw_eq]; exact (hw_3f p hp hp_ne3).1 (by rw [hw_eq]; exact Nat.dvd_trans hpB (Nat.dvd_mul_left _ _))
          exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_ne hp isPrime_three hp_ne3)).dvd_of_dvd_mul_left hp3w⟩
        have hcb := hcheckB_true B hB3 hnd3B (by omega)
        have h8B : B % 8 = 0 ∨ B % 8 = 5 := by
          rcases h8V with ⟨c, hc⟩; rw [hw_eq] at hc
          have hmod : (3 * (B % 8) * (3 * (B % 8) + 1)) % 8 = 0 := by
            have h1 : B = 8 * (B / 8) + B % 8 := by omega
            have hI : ((3 * B * (3 * B + 1) : Nat) : Int) = ((3 * (B % 8) * (3 * (B % 8) + 1) : Nat) : Int) +
                8 * ((72 * (B / 8) ^ 2 + 3 * (B / 8) * (6 * (B % 8) + 1) : Nat) : Int) := by
              conv => lhs; rw [h1]
              simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
            rw [hc] at hI; omega
          have hlt8 : B % 8 < 8 := Nat.mod_lt B (by decide)
          have hchk8 : ∀ r : Nat, r < 8 → (3 * r * (3 * r + 1)) % 8 = 0 → r = 0 ∨ r = 5 := by decide
          exact hchk8 (B % 8) hlt8 hmod
        dsimp only [checkB] at hcb
        rcases h8B with h8 | h8 <;> (simp only [h8, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, ← hw_eq] at hcb; rw [hcf] at hcb; simp at hcb)
      · let B := w / 9
        have h9w : 3 ^ 2 ∣ w := (le_padicVal_iff_pow_dvd (by decide) (by omega)).mp (by omega)
        have hw_eq : w = 9 * B := (Nat.mul_div_cancel' (show 9 ∣ w from h9w)).symm
        have hnd3B : ¬ (3 ∣ B) := fun h => by
          have h27w : 3 ^ 3 ∣ w := by rcases h with ⟨k, hk⟩; exact ⟨k, by omega⟩
          have := (le_padicVal_iff_pow_dvd (by decide) (by omega)).mpr h27w; omega
        have hB3 : ThreeFull B := ⟨by omega, fun p hp hpB => by
          have hp_ne3 : p ≠ 3 := fun h => hnd3B (by rwa [← h])
          have hp3w : p ^ 3 ∣ 9 * B := by rw [← hw_eq]; exact (hw_3f p hp hp_ne3).1 (by rw [hw_eq]; exact Nat.dvd_trans hpB (Nat.dvd_mul_left _ _))
          exact (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_ne hp isPrime_three hp_ne3))).dvd_of_dvd_mul_left hp3w⟩
        have hcb := hcheckB_true B hB3 hnd3B (by omega)
        have h8B : B % 8 = 0 ∨ B % 8 = 7 := by
          rcases h8V with ⟨c, hc⟩; rw [hw_eq] at hc
          have hmod : (9 * (B % 8) * (9 * (B % 8) + 1)) % 8 = 0 := by
            have h1 : B = 8 * (B / 8) + B % 8 := by omega
            have hI : ((9 * B * (9 * B + 1) : Nat) : Int) = ((9 * (B % 8) * (9 * (B % 8) + 1) : Nat) : Int) +
                8 * ((648 * (B / 8) ^ 2 + 9 * (B / 8) * (18 * (B % 8) + 1) : Nat) : Int) := by
              conv => lhs; rw [h1]
              simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
            rw [hc] at hI; omega
          have hlt8 : B % 8 < 8 := Nat.mod_lt B (by decide)
          have hchk8 : ∀ r : Nat, r < 8 → (9 * r * (9 * r + 1)) % 8 = 0 → r = 0 ∨ r = 7 := by decide
          exact hchk8 (B % 8) hlt8 hmod
        dsimp only [checkB] at hcb
        rcases h8B with h8 | h8 <;> (simp only [h8, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, ← hw_eq] at hcb; rw [hcf] at hcb; simp at hcb)
    · have hnd3_w : ¬ (3 ∣ w) := fun h => by rcases h with ⟨c1, hc1⟩; rcases h3w1 with ⟨c2, hc2⟩; omega
      have hA3 : ThreeFull w := ⟨by omega, fun p hp hpw =>
        (hw_3f p hp (fun h => hnd3_w (by rwa [← h]))).1 hpw⟩
      have hcf := hcand_false w hA3 (by omega)
      rw [padicVal_mul isPrime_three (by omega) (by omega), padicVal_eq_zero_of_not_dvd hnd3_w, Nat.zero_add] at hv3_12
      -- Note: w + 1 ≤ 10^9 and 3 ∣ (w + 1) ⇒ w + 1 ≤ 999999999 = 3 * 333333333!
      have hw1_le : w + 1 ≤ 999999999 := by rcases h3w1 with ⟨c, hc⟩; omega
      rcases hv3_12 with hv1 | hv2
      · let B := (w + 1) / 3
        have hw1_eq : w + 1 = 3 * B := (Nat.mul_div_cancel' h3w1).symm
        have hw_sub : 3 * B - 1 = w := by omega
        have hnd3B : ¬ (3 ∣ B) := fun h => by
          have h9w1 : 3 ^ 2 ∣ (w + 1) := by rcases h with ⟨k, hk⟩; exact ⟨k, by omega⟩
          have := (le_padicVal_iff_pow_dvd (by decide) (by omega)).mpr h9w1; omega
        have hB3 : ThreeFull B := ⟨by omega, fun p hp hpB => by
          have hp_ne3 : p ≠ 3 := fun h => hnd3B (by rwa [← h])
          have hp3w1 : p ^ 3 ∣ 3 * B := by rw [← hw1_eq]; exact (hw_3f p hp hp_ne3).2 (by rw [hw1_eq]; exact Nat.dvd_trans hpB (Nat.dvd_mul_left _ _))
          exact (Nat.Coprime.pow_left 3 (isPrime_coprime_of_ne hp isPrime_three hp_ne3)).dvd_of_dvd_mul_left hp3w1⟩
        have hcb := hcheckB_true B hB3 hnd3B (by omega)
        have h8B : B % 8 = 0 ∨ B % 8 = 3 := by
          rcases h8V with ⟨c, hc⟩
          have hB_pos : 1 ≤ B := by omega
          have hmod : ((3 * (B % 8) + 7) * (3 * (B % 8))) % 8 = 0 := by
            have h1 : B = 8 * (B / 8) + B % 8 := by omega
            have hI : ((w * (w + 1) : Nat) : Int) + 8 * ((3 * B : Nat) : Int)
                = (((3 * (B % 8) + 7) * (3 * (B % 8)) : Nat) : Int) +
                  8 * ((72 * (B / 8) ^ 2 + 3 * (B / 8) * (6 * (B % 8) + 7) : Nat) : Int) := by
              have hIw : (w : Int) = 3 * (B : Int) - 1 := by omega
              have hIw1 : ((w + 1 : Nat) : Int) = 3 * (B : Int) := by omega
              rw [Int.natCast_mul, hIw, hIw1, show (B : Int) = 8 * ((B / 8 : Nat) : Int) + ((B % 8 : Nat) : Int) by omega]
              simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
            rw [hc] at hI; omega
          have hlt8 : B % 8 < 8 := Nat.mod_lt B (by decide)
          have hchk8 : ∀ r : Nat, r < 8 → ((3 * r + 7) * (3 * r)) % 8 = 0 → r = 0 ∨ r = 3 := by decide
          exact hchk8 (B % 8) hlt8 hmod
        dsimp only [checkB] at hcb
        rcases h8B with h8 | h8 <;> (simp only [h8, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hw_sub] at hcb; rw [hcf] at hcb; simp at hcb)
      · let B := (w + 1) / 9
        have h9w1 : 3 ^ 2 ∣ (w + 1) := (le_padicVal_iff_pow_dvd (by decide) (by omega)).mp (by omega)
        have hw1_eq : w + 1 = 9 * B := (Nat.mul_div_cancel' (show 9 ∣ (w + 1) from h9w1)).symm
        have hw_sub : 9 * B - 1 = w := by omega
        have hnd3B : ¬ (3 ∣ B) := fun h => by
          have h27w1 : 3 ^ 3 ∣ (w + 1) := by rcases h with ⟨k, hk⟩; exact ⟨k, by omega⟩
          have := (le_padicVal_iff_pow_dvd (by decide) (by omega)).mpr h27w1; omega
        have hB3 : ThreeFull B := ⟨by omega, fun p hp hpB => by
          have hp_ne3 : p ≠ 3 := fun h => hnd3B (by rwa [← h])
          have hp3w1 : p ^ 3 ∣ 9 * B := by rw [← hw1_eq]; exact (hw_3f p hp hp_ne3).2 (by rw [hw1_eq]; exact Nat.dvd_trans hpB (Nat.dvd_mul_left _ _))
          exact (Nat.Coprime.pow_left 3 (Nat.Coprime.pow_right 2 (isPrime_coprime_of_ne hp isPrime_three hp_ne3))).dvd_of_dvd_mul_left hp3w1⟩
        have hcb := hcheckB_true B hB3 hnd3B (by omega)
        have h8B : B % 8 = 0 ∨ B % 8 = 1 := by
          rcases h8V with ⟨c, hc⟩
          have hmod : ((9 * (B % 8) + 7) * (9 * (B % 8))) % 8 = 0 := by
            have hI : ((w * (w + 1) : Nat) : Int) + 8 * ((9 * B : Nat) : Int)
                = (((9 * (B % 8) + 7) * (9 * (B % 8)) : Nat) : Int) +
                  8 * ((648 * (B / 8) ^ 2 + 9 * (B / 8) * (18 * (B % 8) + 7) : Nat) : Int) := by
              have hIw : (w : Int) = 9 * (B : Int) - 1 := by omega
              have hIw1 : ((w + 1 : Nat) : Int) = 9 * (B : Int) := by omega
              rw [Int.natCast_mul, hIw, hIw1, show (B : Int) = 8 * ((B / 8 : Nat) : Int) + ((B % 8 : Nat) : Int) by omega]
              simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
            rw [hc] at hI; omega
          have hlt8 : B % 8 < 8 := Nat.mod_lt B (by decide)
          have hchk8 : ∀ r : Nat, r < 8 → ((9 * r + 7) * (9 * r)) % 8 = 0 → r = 0 ∨ r = 1 := by decide
          exact hchk8 (B % 8) hlt8 hmod
        dsimp only [checkB] at hcb
        rcases h8B with h8 | h8 <;> (simp only [h8, bne_self_eq_false, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hw_sub] at hcb; rw [hcf] at hcb; simp at hcb)
  · omega

/-- **THEOREM 5B (`k = 3` Branch 4 Minimal-Counterexample Billion-Scale Conductor & `1.6 × 10⁵⁵` Height Explosion):**
    On ANY minimal counterexample in Branch 4 of `k = 3`:
    1. Max-side conductor: **`44722 ≤ d_max`** (and **`313050 ≤ d_max`** under maximal-order 7× boost!);
    2. Min-side conductor: **`25820 ≤ d_min`** (and **`33981 ≤ d_min`** when `9 ∣ w*(w+1)`!);
    3. Product conductor: **`1154722040 ≤ da * db`** (and **`1519698282 ≤ da * db`** when `9 ∣ w*(w+1)`!);
    4. Height explosion: **`16 * 10 ^ 54 < max W.n1 W.n2`** (`> 1.6 × 10⁵⁵`)! -/
theorem branch4_minimal_billion_explosion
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
    (W.σ = 1 →
      44722 ≤ da ∧ 25820 ≤ db ∧
      (9 ∣ V' → 33981 ≤ db) ∧
      (Squarefree a' → (∃ p : Nat, IsPrime p ∧ p ∣ (w ^ 2 + w + 1) ∧ (padicVal p (w ^ 2 + w + 1) = 4 ∨ 6 ≤ padicVal p (w ^ 2 + w + 1))) → 313050 ≤ da)) ∧
    (W.σ = -1 →
      44722 ≤ db ∧ 25820 ≤ da ∧
      (9 ∣ V' → 33981 ≤ da) ∧
      (Squarefree b' → (∃ p : Nat, IsPrime p ∧ p ∣ (w ^ 2 + w + 1) ∧ (padicVal p (w ^ 2 + w + 1) = 4 ∨ 6 ≤ padicVal p (w ^ 2 + w + 1))) → 313050 ≤ db)) ∧
    1154722040 ≤ da * db ∧
    (9 ∣ V' → 1519698282 ≤ da * db) ∧
    16 * 10 ^ 54 < max W.n1 W.n2 := by
  have hw1e9 : 1000000000 ≤ w :=
    branch4_minimal_w_ge_1e9 hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨hS1, hS2⟩ :=
    cube_branch4_sharp_conductor_bound W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨hM1, hM2⟩ :=
    branch4_max_side_exact_padic_and_new_prime_transfer W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨hm1, hm2⟩ :=
    branch4_min_side_exact_3adic_and_conductor_bounds W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have hQ_ge : 4 * 1000000000 * 1000000001 + 3 ≤ 4 * V' + 3 := by
    rw [hVw]
    have h1 := Nat.mul_le_mul hw1e9 (show 1000000001 ≤ w + 1 by omega)
    omega
  have hd_max_ge : ∀ d : Nat, 2 * w + 1 ≤ d ^ 2 → 44722 ≤ d := fun d h => by
    by_cases hlt : d < 44722
    · have : d ^ 2 ≤ 44721 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
    · omega
  have hd_boost_ge : ∀ d : Nat, 49 * (2 * w + 1) ≤ d ^ 2 → 313050 ≤ d := fun d h => by
    by_cases hlt : d < 313050
    · have : d ^ 2 ≤ 313049 ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
    · omega
  have hd_min_ge : ∀ d : Nat, 4 * V' + 3 ≤ 9 * d ^ 4 → 25820 ≤ d := fun d h => by
    by_cases hlt : d < 25820
    · have : d ^ 4 ≤ 25819 ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
    · omega
  have hd_min9_ge : ∀ d : Nat, 4 * V' + 3 ≤ 3 * d ^ 4 → 33981 ≤ d := fun d h => by
    by_cases hlt : d < 33981
    · have : d ^ 4 ≤ 33980 ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
    · omega
  -- Height explosion: max W.n1 W.n2 = (w² + w + 1) * (2*w + 1)⁴ > (10⁹)² * (2 * 10⁹)⁴ = 16 * 10⁵⁴!
  obtain ⟨V1, _, _, hV1, _, _, hε1, hdata⟩ := odd_power_cheb_data W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm (t := 1) hpow
  have hV_eq : V1 = V' := by rw [hε1] at hεx; dsimp only at hεx; omega
  subst hV_eq
  have hP1 : (chebP (V1 : Int) 1).natAbs = 4 * V1 + 1 := by
    have hI : (((chebP (V1 : Int) 1).natAbs : Nat) : Int) = ((4 * V1 + 1 : Nat) : Int) := by
      rw [chebP_natAbs_eq hV1 1, chebP_one]; simp only [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hI
  rw [hP1] at hdata
  have hU_eq : V1 + 1 = w ^ 2 + w + 1 := by
    rw [hVw]; have hI : ((w * (w + 1) + 1 : Nat) : Int) = ((w ^ 2 + w + 1 : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.natCast_one]; grind
    exact Int.ofNat.inj hI
  have hmax_eq : max W.n1 W.n2 = (w ^ 2 + w + 1) * (2 * w + 1) ^ 4 := by
    have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
    have h46 : (V1 + 1) * (4 * V1 + 1) ^ 2 = (w ^ 2 + w + 1) * (2 * w + 1) ^ 4 := by
      rw [hU_eq, h4V1, ← Nat.pow_mul]
    rcases hdata with ⟨hσ1, _, _, hn1, _⟩ | ⟨hσm1, _, _, hn2, _⟩
    · rw [hσ1] at hadj; rw [Nat.max_eq_left (by omega), hn1, h46]
    · rw [hσm1] at hadj; rw [Nat.max_eq_right (by omega), hn2, h46]
  have hmax_big : 16 * 10 ^ 54 < max W.n1 W.n2 := by
    rw [hmax_eq]
    have h1 : (10 ^ 9) ^ 2 < w ^ 2 + w + 1 := by
      have := Nat.pow_le_pow_left hw1e9 2; omega
    have h2 : (2 * 10 ^ 9) ^ 4 < (2 * w + 1) ^ 4 := Nat.pow_lt_pow_left (by omega) (by decide)
    have hpow_id : (10 ^ 9) ^ 2 * (2 * 10 ^ 9) ^ 4 = 16 * 10 ^ 54 := by
      rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_left_comm, ← Nat.pow_add]
    rw [← hpow_id]
    exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have hσ1_res : W.σ = 1 →
      44722 ≤ da ∧ 25820 ≤ db ∧ (9 ∣ V1 → 33981 ≤ db) ∧
      (Squarefree a' → (∃ p : Nat, IsPrime p ∧ p ∣ (w ^ 2 + w + 1) ∧ (padicVal p (w ^ 2 + w + 1) = 4 ∨ 6 ≤ padicVal p (w ^ 2 + w + 1))) → 313050 ≤ da) := by
    intro hσ1
    refine ⟨hd_max_ge da (hS1 hσ1).2.1, hd_min_ge db (hm1 hσ1).2.2.2.2.2.1,
            fun h9 => hd_min9_ge db ((hm1 hσ1).2.2.2.2.2.2.2.1 (Or.inl h9)).1,
            fun hsf ⟨p, hp, hpU, hE⟩ => hd_boost_ge da ((hM1 hσ1).2.2 hsf p hp hpU hE).2.2.2.2⟩
  have hσm1_res : W.σ = -1 →
      44722 ≤ db ∧ 25820 ≤ da ∧ (9 ∣ V1 → 33981 ≤ da) ∧
      (Squarefree b' → (∃ p : Nat, IsPrime p ∧ p ∣ (w ^ 2 + w + 1) ∧ (padicVal p (w ^ 2 + w + 1) = 4 ∨ 6 ≤ padicVal p (w ^ 2 + w + 1))) → 313050 ≤ db) := by
    intro hσm1
    refine ⟨hd_max_ge db (hS2 hσm1).2.1, hd_min_ge da (hm2 hσm1).2.2.2.2.2.1,
            fun h9 => hd_min9_ge da ((hm2 hσm1).2.2.2.2.2.2.2.1 (Or.inl h9)).1,
            fun hsf ⟨p, hp, hpU, hE⟩ => hd_boost_ge db ((hM2 hσm1).2.2 hsf p hp hpU hE).2.2.2.2⟩
  have hprod_ge : 1154722040 ≤ da * db := by
    rcases W.hσ_pm with hσ1 | hσm1
    · have ⟨h1, h2, _, _⟩ := hσ1_res hσ1; have := Nat.mul_le_mul h1 h2; omega
    · have ⟨h1, h2, _, _⟩ := hσm1_res hσm1; have := Nat.mul_le_mul h2 h1; omega
  have hprod9_ge : 9 ∣ V1 → 1519698282 ≤ da * db := fun h9 => by
    rcases W.hσ_pm with hσ1 | hσm1
    · have ⟨h1, _, h3, _⟩ := hσ1_res hσ1; have := Nat.mul_le_mul h1 (h3 h9); omega
    · have ⟨h1, _, h3, _⟩ := hσm1_res hσm1; have := Nat.mul_le_mul (h3 h9) h1; omega
  exact ⟨hσ1_res, hσm1_res, hprod_ge, hprod9_ge, hmax_big⟩

/-- **THEOREM 5C (`k = 3` Branch 4 Minimal Counterexample Kills Explicit ABC Multipliers Up to `1.58 × 10⁹` / `1.09 × 10¹¹`):**
    On ANY minimal counterexample in Branch 4 of `k = 3`:
    1. `LogRadicalBoundInt 1 3 B ∧ B ≤ 16 * 10 ^ 54 → False`;
    2. `ExplicitABCBoundInt 1 4 K ∧ K ≤ 1587401051 → False`;
    3. `ExplicitABCBoundInt 1 5 K ∧ K ≤ 109856054330 → False`! -/
theorem branch4_minimal_explicit_abc_kills_billion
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
    (∀ B : Nat, LogRadicalBoundInt 1 3 B → B ≤ 16 * 10 ^ 54 → False) ∧
    (∀ K : Nat, ExplicitABCBoundInt 1 4 K → K ≤ 1587401051 → False) ∧
    (∀ K : Nat, ExplicitABCBoundInt 1 5 K → K ≤ 109856054330 → False) := by
  have hmax_big : 16 * 10 ^ 54 < max W.n1 W.n2 :=
    (branch4_minimal_billion_explosion hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1).2.2.2.2
  have ⟨_, h14, h15⟩ := erdos366_weaker_explicit_multiplier_bounds W
  refine ⟨?_, ?_, ?_⟩
  · intro B hlog hBle
    have hmin_pos : 0 < min W.n1 W.n2 := by
      by_cases h : W.n1 ≤ W.n2
      · rw [Nat.min_eq_left h]; exact W.hn1_threefull.1
      · rw [Nat.min_eq_right (by omega)]; exact W.hn2_threefull.1
    have hadd : min W.n1 W.n2 + 1 = max W.n1 W.n2 := by
      have hadj : (W.n1 : Int) - (W.n2 : Int) = W.σ := W.h_adj
      rcases W.hσ_pm with hσ | hσ <;> (rw [hσ] at hadj; omega)
    have h3_min : ThreeFull (min W.n1 W.n2) := by
      by_cases h : W.n1 ≤ W.n2
      · rw [Nat.min_eq_left h]; exact W.hn1_threefull
      · rw [Nat.min_eq_right (by omega)]; exact W.hn2_threefull
    have h3_max : ThreeFull (min W.n1 W.n2 + 1) := by
      rw [hadd]
      by_cases h : W.n1 ≤ W.n2
      · rw [Nat.max_eq_right h]; exact W.hn2_threefull
      · rw [Nat.max_eq_left (by omega)]; exact W.hn1_threefull
    have hlt := (erdos366_weaker_finiteness_and_decidability_of_log_abc hlog).1 (min W.n1 W.n2) hmin_pos h3_min h3_max
    rw [hadd] at hlt; omega
  · intro K habc hKle
    have hlt := (h14 K habc).2
    have hpow_le : K ^ 6 ≤ 1587401051 ^ 6 := Nat.pow_le_pow_left hKle 6
    have hnum : 1587401051 ^ 6 ≤ 16 * 10 ^ 54 := by decide
    omega
  · intro K habc hKle
    have hlt := (h15 K habc).2
    have hpow_le : K ^ 5 ≤ 109856054330 ^ 5 := Nat.pow_le_pow_left hKle 5
    have hnum : 109856054330 ^ 5 ≤ 16 * 10 ^ 54 := by decide
    omega

/-! ## Round 23, Section 6: Master Synthesis Theorem (`cube_branch4_round23_master_obstruction`) -/

/-- **THEOREM 6A (ROUND 23 MASTER SYNTHESIS — Complete `k = 3` Branch 4 Eisenstein & `Z[√-2]` Obstruction):**
    Unites ALL zero-minimality, pure-cube `w² + w + 1 = y³`, and minimal-counterexample `w ≥ 10⁹`
    obstructions for Branch 4 of `k = 3` in Bare Lean 4.33.1 (`import Lean` ONLY, ZERO `native_decide`, ZERO `set_option`)! -/
theorem cube_branch4_round23_master_obstruction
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
    -- (1) Min-side Z[√-2] prime law & Ramanujan–Nagell forced prime ≥ 11:
    (∀ k : Nat, 4 * V' + 3 ≠ 3 ^ k) ∧
    (∃ p1 p2 : Nat, IsPrime p1 ∧ IsPrime p2 ∧ p1 ≠ p2 ∧ 5 ≤ p1 ∧ 11 ≤ p2 ∧
      (p2 % 8 = 1 ∨ p2 % 8 = 3) ∧ p1 ∣ (2 * w + 1) ∧ p2 ∣ (4 * V' + 3) ∧ p1 * p2 ∣ da * db) ∧
    -- (2) Pure-cube w² + w + 1 = y³ ⇒ 72 ∣ w ∨ 72 ∣ (w + 1), v3 = 2, and 3-full ABC triple:
    (∀ y : Nat, w ^ 2 + w + 1 = y ^ 3 →
      (72 ∣ w ∨ 72 ∣ (w + 1)) ∧ padicVal 3 (w * (w + 1)) = 2 ∧ 1519698282 ≤ da * db) ∧
    -- (3) Minimal counterexample pure-kernel billion-scale bounds & ABC killing:
    1000000000 ≤ w ∧
    1154722040 ≤ da * db ∧
    16 * 10 ^ 54 < max W.n1 W.n2 ∧
    (∀ K : Nat, ExplicitABCBoundInt 1 4 K → K ≤ 1587401051 → False) ∧
    (∀ K : Nat, ExplicitABCBoundInt 1 5 K → K ≤ 109856054330 → False) := by
  have ⟨hnot3k, _, _⟩ :=
    branch4_Q1_not_power_and_forced_prime_ge11 W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨_, _, hdual, _, _, _⟩ :=
    branch4_joint_two_sided_conductor_bounds W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have hw1e9 :=
    branch4_minimal_w_ge_1e9 hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨_, _, hprod, hprod9, hmax_big⟩ :=
    branch4_minimal_billion_explosion hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  have ⟨_, hkill14, hkill15⟩ :=
    branch4_minimal_explicit_abc_kills_billion hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1
  refine ⟨hnot3k, hdual, ?_, hw1e9, hprod, hmax_big, hkill14, hkill15⟩
  intro y hy
  have ⟨h9V, _, _, _, _, _, hcases⟩ :=
    branch4_pure_cube_eisenstein_thue_and_72_dvd W hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1 hy
  have ⟨hv3_2, _⟩ :=
    branch4_pure_cube_minimal_threefull_abc_triple hmin W hW_eq hda hdb ha' hb' ha'_eq hb'_eq ε hnorm hpow hV' hεx h24V hVw h4V1 hy
  have h72 : 72 ∣ w ∨ 72 ∣ (w + 1) := by
    rcases hcases with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inl h
    · exact Or.inr h
  exact ⟨h72, hv3_2, hprod9 (by rwa [hVw])⟩

end CubeBranch4EisensteinDescent

#print axioms CubeBranch4EisensteinDescent.z2_div_mod
#print axioms CubeBranch4EisensteinDescent.z2_bezout
#print axioms CubeBranch4EisensteinDescent.z2_unit_iff
#print axioms CubeBranch4EisensteinDescent.z2_coprime_pow_up_to_unit
#print axioms CubeBranch4EisensteinDescent.prime_dvd_sq_add_two_mod_eight
#print axioms CubeBranch4EisensteinDescent.branch4_Q1_2full_away3_and_mod8_primes
#print axioms CubeBranch4EisensteinDescent.fermat_euler_1770_sq_add_two_eq_cube
#print axioms CubeBranch4EisensteinDescent.gauss_lemma_neg_two
#print axioms CubeBranch4EisensteinDescent.sq_add_two_ne_prime_pow_mod8_and_small
#print axioms CubeBranch4EisensteinDescent.ramanujan_nagell_sq_add_two_eq_three_pow
#print axioms CubeBranch4EisensteinDescent.branch4_Q1_not_power_and_forced_prime_ge11
#print axioms CubeBranch4EisensteinDescent.branch4_max_side_exact_padic_and_new_prime_transfer
#print axioms CubeBranch4EisensteinDescent.branch4_min_side_exact_3adic_and_conductor_bounds
#print axioms CubeBranch4EisensteinDescent.branch4_joint_two_sided_conductor_bounds
#print axioms CubeBranch4EisensteinDescent.branch4_pure_cube_eisenstein_thue_and_72_dvd
#print axioms CubeBranch4EisensteinDescent.branch4_pure_cube_exact_conductor_annihilation
#print axioms CubeBranch4EisensteinDescent.branch4_pure_cube_minimal_threefull_abc_triple
#print axioms CubeBranch4EisensteinDescent.branch4_minimal_w_ge_1e9
#print axioms CubeBranch4EisensteinDescent.branch4_minimal_billion_explosion
#print axioms CubeBranch4EisensteinDescent.branch4_minimal_explicit_abc_kills_billion
#print axioms CubeBranch4EisensteinDescent.cube_branch4_round23_master_obstruction
