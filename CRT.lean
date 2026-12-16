/-
  The Chinese Remainder Theorem: The Pairing Behind the Combinations
  Lean 4 formalisation of the paper by Shaimaa Soltan (11 December 2026).

  Self-contained: core Lean 4 only (no Mathlib). Check with
      lean CRT.lean

  Map from the paper to this file:
    §1  digitwise shrinking f_m                  `shrink`
    §2  Theorem 1 (pairing of digits)            `pairing_2_5_injective`,
                                                 `pairing_2_5_surjective`
    §3  unpairing formula (5 r₂ + 6 r₅) mod 10   `unpair_2_5`
    §4  the pair 3 and 4                         `unpair_3_4`
    §5  idempotents exist for coprime moduli     `idempotent_exists`
        Theorem 2 (CRT)                          `crt_unique`, `crt_exists`,
                                                 `crt_reconstruct`
    §5  Theorem 2, existence by counting         `crt_exists_by_counting`,
                                                 `inj_surj` (pigeonhole)
    §6  failure for non-coprime moduli           `pairs_2_4_collide`,
                                                 `crt_fails_2_4`
    §6  CRT for any moduli: solvable iff         `crt_general`
        r ≡ s (mod gcd), unique mod lcm
    §6/§11 any n moduli: solvable iff each two   `crt_general_list`, `Solves`,
        agree mod their gcd, unique mod lcm      `Compatible`, `lcmL`
    §7  digitwise recovery, lcm ≥ 10 criterion   `recover_2_5`,
                                                 `digits_determined_iff_lcm`
    §8  5 = 2 + 3, 6 = 2 · 3, uniqueness         `sum_prod_consecutive_unique`
    §9  three moduli 2, 3, 5                     `idempotents_2_3_5`,
                                                 `reconstruct_2_3_5`
    §10 Theorem 3 (three moduli)                 `crt3_unique`, `crt3_exists`
    §11 Theorem 4 (n moduli)                     `crtList_unique`, `crtList_exists`
    §11 Theorem 4 as a ring isomorphism          `pairList`, `crtList_ring_iso`,
                                                 `FinPiRingIso`, `crtPiIso`
    Theorem 2 for integers                       `crt_int_unique`,
                                                 `crt_int_exists`,
                                                 `crt_int_moduli`,
                                                 `crtListInt_exists`
    n moduli as families `Fin k → ℕ`             `crtFin`, `crt_general_fin`
    units under CRT, Euler's totient             `unit_iff_coprime`,
      φ(ab) = φ(a) φ(b)                          `crtIso_units`, `totient`,
                                                 `totient_mul`
    units as a group isomorphism                 `UnitsMod`, `FinUnitsIso`,
                                                 `crtUnitsIso`
    §12 digitwise, n shrinkings                  `digits_determined_of_lcm`
    computing k (extended Euclid)                `xgcd`, `crt`, `crt_mod_left`,
                                                 `crt_mod_right`, `crt_lt`,
                                                 `crt_eq_of_mod`, `crtList`
    ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b            `pair`, `pair_add`, `pair_mul`,
                                                 `crt_add`, `crt_mul`,
                                                 `crt_ring_iso`,
                                                 `FinRingIso`, `crtIso`
    §13 odd product g(x), and ℤ/n                `g`, `fact_split`, `odd_dvd_g`,
                                                 `gMod_spec`, `g_crt`
    §13 Theorem 5: g(x)/lcm = ∏ P^e_P            `g_eq_oddLcm_mul_R`, `R`, `e`,
                                                 `N`,
                                                 `oddLcm`, `factorization`
    §13 Theorem 6: jump rule                     `R_jump_prime_pow`,
                                                 `R_jump_not_prime_pow`,
                                                 `R_jump_prime`, `R_jump_iff`
    App. D Theorem 7: an odd prime P divides     `prime_enters_ratio`,
        R x iff x ≥ 3P, so it first appears      `prime_dvd_R_iff`,
        at the composite 3P                      `prime_enters_R`, `R_new_prime`
    App. D Theorem 8: R x has π_odd(x / 3)       `primeCountR_eq`,
        distinct primes (the prime staircase)    `oddPrimeCount`, `primeCountR`
    App. D Theorem 9: the vertical gap: primes   `oddPrimeCount_eq_primeCountR_add_waiting`,
        in (x/3, x] wait; the next to enter is   `waitingCount`, `next_prime_enters`,
        the first prime above x/3; one always    `waiting_prime_check`, `next_entry_soon_check`
        waits (for every x: bridge, Bertrand)
    §13 N + g(N) ≡ N mod the lcm of the odd      `add_g_mod_oddLcm`, `add_g_mod_odd`
        numbers up to N (from Theorem 5)
    §13 many moduli: N + g(x) ≡ N mod m₁⋯mₖ for  `add_g_mod_prod`, `prod_dvd_g`,
        pairwise coprime odd mᵢ ≤ x               `add_g_mod_prod_example`
    §13 N = a + b by swapped remainders, and    `eq_add_iff_swapped`, `eq_add_iff_g`,
        with g(x) as common denominator           `eq_add_examples`
    §13 N = a + b + c by swapped remainders;    `eq_add3_iff_swapped`, `add3_lt_mul3`,
        consecutive triples                       `consecutive_triple`, `eq_add3_examples`
    App. D higher staircases: P^j | R(x) iff     `pow_dvd_R_iff`, `sq_dvd_R_iff`,
        x >= (2j+1)P (2j+1 <= 3P); steps at 5P,    `cube_dvd_R_iff`, `primeCountRPow_eq`,
        7P                                         `staircase5_eq`, `staircase7_eq`
    App. D Corollary D1: each power of P stays   `e_eq_of_plateau`, `e_plateau_odd`,
        for P odd steps                            `e_plateau_examples`
    uniqueness of prime factorisation            `factorisation_unique`,
      `fundamental_theorem_of_arithmetic`

  Mathlib: `bridge/MathlibBridge.lean` proves that these definitions agree with
  Mathlib's. Three results here are not in Mathlib and have been rewritten, with
  new proofs, as proposed Mathlib additions (in preparation, not yet submitted):
    `crt_general_list`, `crt_general_fin`        `Nat.exists_modEq_list_iff`,
                                                 `Nat.exists_modEq_finset_iff`
    Theorem 5, `g_eq_oddLcm_mul_R`               `Nat.prod_filter_odd_eq_lcm_mul_oddProdLcmRatio`
    Theorem 6, `R_jump_iff`                      `Nat.oddProdLcmRatio_succ_ne_iff`
  This file does not depend on either.
-/

namespace CRTPairing

/-! ## Bézout's identity (not in core Lean, so proved here) -/

theorem bezout (m n : Nat) : ∃ x y : Int, x * m + y * n = (Nat.gcd m n : Int) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n _ ih =>
    obtain ⟨x, y, hxy⟩ := ih
    have hdiv : ((n % m : Nat) : Int) + (m : Int) * ((n / m : Nat) : Int)
        = (n : Int) := by
      exact_mod_cast Nat.mod_add_div n m
    refine ⟨y - x * ((n / m : Nat) : Int), x, ?_⟩
    rw [Nat.gcd_rec m n, ← hxy, ← hdiv]
    grind

/-! ## §5. Idempotents for a coprime pair -/

/-- For coprime `a, b` there is `e` with `e ≡ 1 (mod a)` and `e ≡ 0 (mod b)`:
    "some multiple of `b` is congruent to 1 modulo `a`". -/
theorem idempotent_exists (a b : Nat) (h : Nat.Coprime a b) :
    ∃ e : Nat, e % a = 1 % a ∧ e % b = 0 := by
  obtain ⟨u, v, huv⟩ := bezout a b
  rw [show Nat.gcd a b = 1 from h] at huv
  -- take e = k * b with k = v mod a (a natural number)
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa [Nat.Coprime] using h
    exact ⟨1, by simp, by simp [hb]⟩
  have haz : (a : Int) ≠ 0 := by exact_mod_cast ha
  refine ⟨(v % a).toNat * b, ?_, Nat.mul_mod_left _ _⟩
  have hk : (((v % a).toNat : Nat) : Int) = v % a :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ haz)
  have h1 : v * b = 1 + a * (-u) := by grind
  have key : (((v % a).toNat * b % a : Nat) : Int) = ((1 % a : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul, hk]
    calc v % a * b % a = v * b % a := by simp [Int.mul_emod]
      _ = (1 + a * (-u)) % a := by rw [h1]
      _ = 1 % a := Int.add_mul_emod_self_left _ _ _
      _ = ((1 : Nat) : Int) % a := rfl
  exact_mod_cast key

/-! ## §5. Theorem 2 (Chinese remainder theorem) -/

/-- Injectivity of the pairing map: the pair of remainders determines
    `x mod ab`. -/
theorem crt_unique {a b x y : Nat} (h : Nat.Coprime a b)
    (ha : x % a = y % a) (hb : x % b = y % b) : x % (a * b) = y % (a * b) := by
  -- wlog x ≤ y
  suffices key : ∀ x y, x ≤ y → x % a = y % a → x % b = y % b →
      x % (a * b) = y % (a * b) by
    rcases Nat.le_total x y with hxy | hyx
    · exact key x y hxy ha hb
    · exact (key y x hyx ha.symm hb.symm).symm
  intro x y hxy ha hb
  have da : a ∣ y - x :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq ha.symm)
  have db : b ∣ y - x :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hb.symm)
  -- a number divisible by both coprime a and b is divisible by ab
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd h da db
  have : y = x + a * b * k := by omega
  rw [this, Nat.add_mul_mod_self_left]

/-- Surjectivity of the pairing map, by the idempotent reconstruction
    `x ≡ e_a r_a + e_b r_b (mod ab)`. -/
theorem crt_exists (a b r s : Nat) (h : Nat.Coprime a b) :
    ∃ x, x % a = r % a ∧ x % b = s % b := by
  obtain ⟨ea, ea1, ea0⟩ := idempotent_exists a b h
  obtain ⟨eb, eb1, eb0⟩ := idempotent_exists b a h.symm
  refine ⟨ea * r + eb * s, ?_, ?_⟩
  · rw [Nat.add_mod, Nat.mul_mod ea, Nat.mul_mod eb, ea1, eb0]
    simp
  · rw [Nat.add_mod, Nat.mul_mod ea, Nat.mul_mod eb, ea0, eb1]
    simp

/-- Theorem 2 as a bijection: every remainder pair is hit by exactly one
    residue mod `ab`. -/
theorem crt_reconstruct (a b r s : Nat) (h : Nat.Coprime a b) (hpos : 0 < a * b) :
    ∃ x, x < a * b ∧ x % a = r % a ∧ x % b = s % b ∧
      ∀ y, y < a * b → y % a = r % a → y % b = s % b → y = x := by
  obtain ⟨x, hxa, hxb⟩ := crt_exists a b r s h
  refine ⟨x % (a * b), Nat.mod_lt _ hpos, ?_, ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a b), hxa]
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b a), hxb]
  · intro y hy hya hyb
    have := crt_unique h (hya.trans hxa.symm) (hyb.trans hxb.symm)
    rwa [Nat.mod_eq_of_lt hy] at this

/-! ## §1–§3. The 2 × 5 pairing grid -/

/-- Theorem 1: `d ↦ (d mod 2, d mod 5)` is injective on the ten digits … -/
theorem pairing_2_5_injective :
    ∀ d < 10, ∀ d' < 10, d % 2 = d' % 2 → d % 5 = d' % 5 → d = d' := by decide

/-- … and every one of the ten cells is hit. -/
theorem pairing_2_5_surjective :
    ∀ r < 2, ∀ s < 5, ∃ d, d < 10 ∧ d % 2 = r ∧ d % 5 = s := by
  intro r hr s hs; exact ⟨(5 * r + 6 * s) % 10, by omega, by omega, by omega⟩

/-- Table 1, read cell by cell. -/
theorem grid_rows :
    (List.range 5).map (fun c => (5 * 0 + 6 * c) % 10) = [0, 6, 2, 8, 4] ∧
    (List.range 5).map (fun c => (5 * 1 + 6 * c) % 10) = [5, 1, 7, 3, 9] := by
  decide

/-- §3: the unpairing formula. -/
theorem unpair_2_5 : ∀ d < 10, (5 * (d % 2) + 6 * (d % 5)) % 10 = d := by decide

/-- 5 and 6 are idempotents for (2, 5). -/
theorem idempotents_2_5 : 5 % 2 = 1 ∧ 5 % 5 = 0 ∧ 6 % 2 = 0 ∧ 6 % 5 = 1 := by
  decide

/-! ## §4. The pair 3 and 4 -/

theorem unpair_3_4 : ∀ d < 10, (4 * (d % 3) + 9 * (d % 4)) % 12 = d := by decide

theorem idempotents_3_4 : 4 % 3 = 1 ∧ 4 % 4 = 0 ∧ 9 % 3 = 0 ∧ 9 % 4 = 1 := by
  decide

/-! ## §6. Non-coprime moduli -/

/-- With moduli 2 and 4 the ten digits produce only four remainder pairs. -/
theorem pairs_2_4_collide :
    ((List.range 10).map (fun d => (d % 2, d % 4))).eraseDups.length = 4 := by
  decide

/-- Digits 1 and 5 share the cell (1, 1): CRT fails for (2, 4). -/
theorem crt_fails_2_4 : 1 % 2 = 5 % 2 ∧ 1 % 4 = 5 % 4 ∧ (1 : Nat) ≠ 5 := by decide

/-- In general the remainders determine `x` modulo `lcm a b` (and no further). -/
theorem determined_mod_lcm {a b x y : Nat}
    (ha : x % a = y % a) (hb : x % b = y % b) :
    x % Nat.lcm a b = y % Nat.lcm a b := by
  suffices key : ∀ x y, x ≤ y → x % a = y % a → x % b = y % b →
      x % Nat.lcm a b = y % Nat.lcm a b by
    rcases Nat.le_total x y with hxy | hyx
    · exact key x y hxy ha hb
    · exact (key y x hyx ha.symm hb.symm).symm
  intro x y hxy ha hb
  have da : a ∣ y - x :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq ha.symm)
  have db : b ∣ y - x :=
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hb.symm)
  obtain ⟨k, hk⟩ := Nat.lcm_dvd da db
  have : y = x + Nat.lcm a b * k := by omega
  rw [this, Nat.add_mul_mod_self_left]

/-! ## §7. Back to digits -/

/-- §1: the digitwise shrinking `f_m`, on a number given by its list of
    decimal digits. -/
def shrink (m : Nat) (ds : List Nat) : List Nat := ds.map (· % m)

/-- Unpair two shrinkings digit by digit with `(5 r₂ + 6 r₅) mod 10`. -/
def unpair25 (rows cols : List Nat) : List Nat :=
  List.zipWith (fun r c => (5 * r + 6 * c) % 10) rows cols

/-- `(f₂(n), f₅(n))` recovers `n` exactly, for every number. -/
theorem recover_2_5 (ds : List Nat) (hds : ∀ d ∈ ds, d < 10) :
    unpair25 (shrink 2 ds) (shrink 5 ds) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [unpair25, shrink, List.map_cons, List.zipWith_cons_cons] at ih ⊢
    rw [unpair_2_5 d (hds d (by simp)), ih (fun x hx => hds x (by simp [hx]))]

/-- Table 2: f₂(2688) = 0000, f₅(2688) = 2133, and the pair gives back 2688. -/
theorem example_2688 :
    shrink 2 [2, 6, 8, 8] = [0, 0, 0, 0] ∧ shrink 5 [2, 6, 8, 8] = [2, 1, 3, 3] ∧
    unpair25 [0, 0, 0, 0] [2, 1, 3, 3] = [2, 6, 8, 8] := by decide

/-- Two moduli jointly determine every digit when `lcm a b ≥ 10`. -/
theorem digits_determined_of_lcm {a b : Nat} (hl : 10 ≤ Nat.lcm a b) :
    ∀ d < 10, ∀ d' < 10, d % a = d' % a → d % b = d' % b → d = d' := by
  intro d hd d' hd' ha hb
  have := determined_mod_lcm ha hb
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- … and fail to when `0 < lcm a b < 10`: the digits `0` and `lcm a b` collide. -/
theorem digits_collide_of_lcm {a b : Nat}
    (h0 : 0 < Nat.lcm a b) (hl : Nat.lcm a b < 10) :
    ∃ d < 10, ∃ d' < 10, d ≠ d' ∧ d % a = d' % a ∧ d % b = d' % b :=
  ⟨0, by omega, Nat.lcm a b, hl, by omega,
    by simp [Nat.mod_eq_zero_of_dvd (Nat.dvd_lcm_left a b)],
    by simp [Nat.mod_eq_zero_of_dvd (Nat.dvd_lcm_right a b)]⟩

/-- Recovery criterion for two positive moduli: no digit collision iff
    `lcm a b ≥ 10`. -/
theorem digits_determined_iff_lcm {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (∀ d < 10, ∀ d' < 10, d % a = d' % a → d % b = d' % b → d = d') ↔
      10 ≤ Nat.lcm a b := by
  constructor
  · intro h
    refine Nat.le_of_not_lt fun hl => ?_
    have h0 : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
    obtain ⟨d, hd, d', hd', hne, h1, h2⟩ := digits_collide_of_lcm h0 hl
    exact hne (h d hd d' hd' h1 h2)
  · exact digits_determined_of_lcm

/-- The 2-of-3 scheme: any two of f₃, f₄, f₅ recover every digit;
    the pair (2, 3) does not. -/
theorem two_of_three :
    10 ≤ Nat.lcm 3 4 ∧ 10 ≤ Nat.lcm 3 5 ∧ 10 ≤ Nat.lcm 4 5 ∧
      Nat.lcm 2 3 < 10 := by
  decide

theorem fails_2_3 : 1 % 2 = 7 % 2 ∧ 1 % 3 = 7 % 3 := by decide

/-- No single shrinking among f₃, f₄, f₅ determines the digits. -/
theorem single_shrink_ambiguous :
    0 % 3 = 3 % 3 ∧ 0 % 4 = 4 % 4 ∧ 0 % 5 = 5 % 5 := by decide

/-! ## §8. The idempotents are built from 2 and 3 -/

theorem five_six : (5 : Nat) = 2 + 3 ∧ (6 : Nat) = 2 * 3 ∧ 6 - 5 = 1 := by decide

theorem unpair_2_5_from_2_3 :
    ∀ d < 10, ((2 + 3) * (d % 2) + 2 * 3 * (d % 5)) % 10 = d := by
  decide

/-- Sum and product are consecutive (`ab = a + b + 1`) only for
    `{a, b} = {2, 3}`. -/
theorem sum_prod_consecutive_unique (a b : Nat) (h : a * b = a + b + 1) :
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by
  have small : a ≤ 3 ∨ b ≤ 3 := by
    refine (Nat.lt_or_ge a 4).imp (by omega) fun ha4 => ?_
    refine Nat.le_of_not_lt fun hb4 => ?_
    have h1 : 4 * b ≤ a * b := Nat.mul_le_mul_right b ha4
    have h2 : a * 4 ≤ a * b := Nat.mul_le_mul_left a hb4
    omega
  rcases small with ha | hb
  · match a, ha with
    | 0, _ => omega
    | 1, _ => omega
    | 2, _ => omega
    | 3, _ => omega
  · match b, hb with
    | 0, _ => omega
    | 1, _ => omega
    | 2, _ => omega
    | 3, _ => omega

/-! ## §9. Three moduli: 2, 3 and 5 (Table 3) -/

theorem idempotents_2_3_5 :
    (15 % 2, 15 % 3, 15 % 5) = (1, 0, 0) ∧
    (10 % 2, 10 % 3, 10 % 5) = (0, 1, 0) ∧
    (6 % 2, 6 % 3, 6 % 5) = (0, 0, 1) ∧
    (15 + 10 + 6) % 30 = 1 := by decide

theorem reconstruct_2_3_5 :
    ∀ x < 30, (15 * (x % 2) + 10 * (x % 3) + 6 * (x % 5)) % 30 = x := by
  decide

theorem example_2688_mod_30 :
    (2688 % 2, 2688 % 3, 2688 % 5) = (0, 0, 3) ∧
    (15 * 0 + 10 * 0 + 6 * 3) % 30 = 18 ∧ 2688 % 30 = 18 := by decide

/-! ## §11. Theorem 4 (CRT for n pairwise coprime moduli),
    by induction from Theorem 2 -/

/-- Product of a list of moduli. -/
def prod : List Nat → Nat
  | [] => 1
  | m :: ms => m * prod ms

theorem coprime_prod {m : Nat} : ∀ {ms : List Nat}, (∀ n ∈ ms, Nat.Coprime m n) →
    Nat.Coprime m (prod ms)
  | [], _ => by simp [prod]
  | n :: ns, h => by
    simp only [prod]
    exact Nat.Coprime.mul_right (h n (by simp))
      (coprime_prod fun k hk => h k (by simp [hk]))

/-- Uniqueness: the n remainders determine `x` modulo `M = m₁ ⋯ mₙ`. -/
theorem crtList_unique :
    ∀ {ms : List Nat}, ms.Pairwise Nat.Coprime → ∀ {x y : Nat},
    (∀ m ∈ ms, x % m = y % m) → x % prod ms = y % prod ms
  | [], _, x, y, _ => by simp [prod, Nat.mod_one]
  | m :: ms, hp, x, y, h => by
    rw [List.pairwise_cons] at hp
    simp only [prod]
    exact crt_unique (coprime_prod hp.1) (h m (by simp))
      (crtList_unique hp.2 fun k hk => h k (by simp [hk]))

/-- Existence: every tuple of remainders `rᵢ` is realised by some `x`. -/
theorem crtList_exists : ∀ {ms : List Nat}, ms.Pairwise Nat.Coprime →
    ∀ (r : Nat → Nat), ∃ x, ∀ i (hi : i < ms.length), x % ms[i] = r i % ms[i]
  | [], _, _ => ⟨0, fun _ hi => absurd hi (by simp)⟩
  | m :: ms, hp, r => by
    rw [List.pairwise_cons] at hp
    obtain ⟨x₀, hx₀⟩ := crtList_exists hp.2 (fun i => r (i + 1))
    -- combine: x ≡ r 0 (mod m), x ≡ x₀ (mod prod ms)
    obtain ⟨x, hxm, hxM⟩ := crt_exists m (prod ms) (r 0) x₀ (coprime_prod hp.1)
    refine ⟨x, fun i hi => ?_⟩
    match i, hi with
    | 0, _ => simpa using hxm
    | i + 1, hi =>
      have hi' : i < ms.length := by simpa using hi
      have hdvd : ms[i] ∣ prod ms := dvd_prod (List.getElem_mem hi')
      simp only [List.getElem_cons_succ]
      rw [← Nat.mod_mod_of_dvd x hdvd, hxM, Nat.mod_mod_of_dvd x₀ hdvd, hx₀ i hi']
where
  dvd_prod : ∀ {k : Nat} {ms : List Nat}, k ∈ ms → k ∣ prod ms
    | _, [], h => absurd h (by simp)
    | k, n :: ns, h => by
      simp only [prod]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_left_of_dvd (dvd_prod h) _

/-! ## §10. Theorem 3 (three moduli) as the case n = 3 -/

theorem crt3_unique {a b c x y : Nat}
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (ha : x % a = y % a) (hb : x % b = y % b) (hc : x % c = y % c) :
    x % (a * b * c) = y % (a * b * c) := by
  have := crtList_unique (ms := [a, b, c]) (by simp; exact ⟨⟨hab, hac⟩, hbc⟩)
    (x := x) (y := y) (by simp [ha, hb, hc])
  simpa [prod, Nat.mul_assoc] using this

theorem crt3_exists {a b c : Nat} (r s t : Nat)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) :
    ∃ x, x % a = r % a ∧ x % b = s % b ∧ x % c = t % c := by
  obtain ⟨x, hx⟩ := crtList_exists (ms := [a, b, c])
    (by simp; exact ⟨⟨hab, hac⟩, hbc⟩)
    (fun i => if i = 0 then r else if i = 1 then s else t)
  exact ⟨x, by simpa using hx 0 (by simp), by simpa using hx 1 (by simp),
    by simpa using hx 2 (by simp)⟩

/-! ## Computing k: extended Euclid and an explicit CRT solution

The existence proofs above only say that a solution exists. This section gives
a function `crt a b r s` that computes it, following §5: read off `u, v` with
`u a + v b = 1`, take the idempotents `e_a = v b` and `e_b = u a`, and reduce
`e_a r + e_b s` modulo `ab`. -/

/-- Extended Euclid: `xgcd m n = (x, y)` with `x * m + y * n = gcd m n`. -/
def xgcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | m + 1, n =>
    let p := xgcd (n % (m + 1)) (m + 1)
    (p.2 - p.1 * ((n / (m + 1) : Nat) : Int), p.1)
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

theorem xgcd_spec (m n : Nat) :
    (xgcd m n).1 * m + (xgcd m n).2 * n = (Nat.gcd m n : Int) := by
  induction m, n using xgcd.induct with
  | case1 n => simp [xgcd]
  | case2 m n ih =>
    have hdiv : ((n % (m + 1) : Nat) : Int)
        + ((m + 1 : Nat) : Int) * ((n / (m + 1) : Nat) : Int) = (n : Int) := by
      exact_mod_cast Nat.mod_add_div n (m + 1)
    rw [xgcd, Nat.gcd_rec (m + 1) n, ← ih]
    simp only
    grind

/-- The CRT solution `k`: `(e_a r + e_b s) mod ab` with `e_a = v b`, `e_b = u a`,
    where `(u, v) = xgcd a b`. -/
def crt (a b r s : Nat) : Nat :=
  let p := xgcd a b
  ((p.2 * b * r + p.1 * a * s) % ((a * b : Nat) : Int)).toNat

theorem crt_cast {a b : Nat} (r s : Nat) (ha : 0 < a) (hb : 0 < b) :
    ((crt a b r s : Nat) : Int)
      = ((xgcd a b).2 * b * r + (xgcd a b).1 * a * s) % ((a * b : Nat) : Int) := by
  unfold crt
  apply Int.toNat_of_nonneg
  apply Int.emod_nonneg
  exact_mod_cast Nat.pos_iff_ne_zero.mp (Nat.mul_pos ha hb)

/-- `k ≡ r (mod a)`. -/
theorem crt_mod_left {a b : Nat} (r s : Nat) (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) : crt a b r s % a = r % a := by
  have hs := xgcd_spec a b
  rw [show Nat.gcd a b = 1 from h] at hs
  have key : ((crt a b r s % a : Nat) : Int) = ((r % a : Nat) : Int) := by
    rw [Int.natCast_emod, crt_cast r s ha hb,
      Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right a b)),
      Int.natCast_emod]
    have hE : (xgcd a b).2 * b * r + (xgcd a b).1 * a * s
        = r + a * ((xgcd a b).1 * s - (xgcd a b).1 * r) := by grind
    rw [hE, Int.add_mul_emod_self_left]
  exact_mod_cast key

/-- `k ≡ s (mod b)`. -/
theorem crt_mod_right {a b : Nat} (r s : Nat) (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) : crt a b r s % b = s % b := by
  have hs := xgcd_spec a b
  rw [show Nat.gcd a b = 1 from h] at hs
  have key : ((crt a b r s % b : Nat) : Int) = ((s % b : Nat) : Int) := by
    rw [Int.natCast_emod, crt_cast r s ha hb,
      Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left b a)),
      Int.natCast_emod]
    have hE : (xgcd a b).2 * b * r + (xgcd a b).1 * a * s
        = s + b * ((xgcd a b).2 * r - (xgcd a b).2 * s) := by grind
    rw [hE, Int.add_mul_emod_self_left]
  exact_mod_cast key

/-- `k < ab`. -/
theorem crt_lt {a b : Nat} (r s : Nat) (ha : 0 < a) (hb : 0 < b) :
    crt a b r s < a * b := by
  have hpos : (0 : Int) < ((a * b : Nat) : Int) := by
    exact_mod_cast Nat.mul_pos ha hb
  have : ((crt a b r s : Nat) : Int) < ((a * b : Nat) : Int) := by
    rw [crt_cast r s ha hb]; exact Int.emod_lt_of_pos _ hpos
  exact_mod_cast this

/-- `k` is the only residue below `ab` with remainders `r` and `s`. -/
theorem crt_eq_of_mod {a b : Nat} {r s y : Nat} (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) (hy : y < a * b)
    (hya : y % a = r % a) (hyb : y % b = s % b) : y = crt a b r s := by
  have := crt_unique h (hya.trans (crt_mod_left r s h ha hb).symm)
    (hyb.trans (crt_mod_right r s h ha hb).symm)
  rwa [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (crt_lt r s ha hb)] at this

/-- n moduli: fold `crt` over the list, pairing the head with the product of
    the rest, as in the induction proof of Theorem 4. -/
def crtList : List Nat → List Nat → Nat
  | m :: ms, r :: rs => crt m (prod ms) r (crtList ms rs)
  | _, _ => 0

theorem prod_pos : ∀ {ms : List Nat}, (∀ m ∈ ms, 0 < m) → 0 < prod ms
  | [], _ => by simp [prod]
  | m :: ms, h => by
    simp only [prod]
    exact Nat.mul_pos (h m (by simp)) (prod_pos fun k hk => h k (by simp [hk]))

/-- `crtList ms rs` has remainder `rs[i]` modulo `ms[i]`, for every `i`. -/
theorem crtList_mod : ∀ {ms rs : List Nat}, ms.Pairwise Nat.Coprime →
    (∀ m ∈ ms, 0 < m) → ∀ (_hl : rs.length = ms.length),
    ∀ i (hi : i < ms.length),
      crtList ms rs % ms[i] = rs[i]'(by omega) % ms[i]
  | [], _, _, _, _, i, hi => absurd hi (by simp)
  | m :: ms, [], _, _, hl, _, _ => absurd hl (by simp)
  | m :: ms, r :: rs, hp, hpos, hl, i, hi => by
    rw [List.pairwise_cons] at hp
    have hm : 0 < m := hpos m (by simp)
    have hrest : ∀ k ∈ ms, 0 < k := fun k hk => hpos k (by simp [hk])
    have hM : 0 < prod ms := prod_pos hrest
    have hco := coprime_prod hp.1
    simp only [crtList]
    match i, hi with
    | 0, _ => simpa using crt_mod_left r (crtList ms rs) hco hm hM
    | i + 1, hi =>
      have hi' : i < ms.length := by simpa using hi
      have hdvd : ms[i] ∣ prod ms :=
        crtList_exists.dvd_prod (List.getElem_mem hi')
      simp only [List.getElem_cons_succ]
      rw [← Nat.mod_mod_of_dvd _ hdvd, crt_mod_right r _ hco hm hM,
        Nat.mod_mod_of_dvd _ hdvd]
      exact crtList_mod hp.2 hrest (by simpa using hl) i hi'

/-- `crtList ms rs < M = m₁ ⋯ mₙ`. -/
theorem crtList_lt : ∀ {ms rs : List Nat}, (∀ m ∈ ms, 0 < m) →
    crtList ms rs < prod ms
  | [], _, _ => by simp [crtList, prod]
  | _ :: _, [], hpos => by simp [crtList, prod]; exact prod_pos hpos
  | m :: ms, r :: rs, hpos => by
    simp only [crtList, prod]
    exact crt_lt _ _ (hpos m (by simp))
      (prod_pos fun k hk => hpos k (by simp [hk]))

/-- Worked examples from the paper, evaluated by the kernel. -/
theorem crt_examples :
    crt 2 5 1 2 = 7 ∧                      -- §3: the digit 7
    crt 3 4 0 2 = 6 ∧ crt 3 4 2 0 = 8 ∧     -- §4: the digits 6 and 8
    crtList [2, 3, 5] [0, 0, 3] = 18 ∧      -- §9: 2688 mod 30
    crtList [3, 4, 5] [1, 2, 3] = 58 := by  -- §10: 58 mod 3, 4, 5
  decide +kernel

/-- Table 1, recomputed: `crt 2 5` fills the 2 × 5 grid with the ten digits. -/
theorem crt_grid :
    (List.range 5).map (crt 2 5 0) = [0, 6, 2, 8, 4] ∧
    (List.range 5).map (crt 2 5 1) = [5, 1, 7, 3, 9] := by
  decide +kernel

/-! ## The ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b

Residues modulo `ab` are the numbers `x < ab`, with `+` and `×` taken mod `ab`;
pairs are added and multiplied componentwise, mod `a` and mod `b`. The pairing
map `x ↦ (x mod a, x mod b)` respects `+`, `×`, `0` and `1` (this needs no
coprimality), and for coprime `a, b` the function `crt` is its two-sided
inverse. Together: a ring isomorphism. -/

/-- The pairing map `x ↦ (x mod a, x mod b)`. -/
def pair (a b x : Nat) : Nat × Nat := (x % a, x % b)

/-- Componentwise addition in `ℤ/a × ℤ/b`. -/
def addP (a b : Nat) (p q : Nat × Nat) : Nat × Nat :=
  ((p.1 + q.1) % a, (p.2 + q.2) % b)

/-- Componentwise multiplication in `ℤ/a × ℤ/b`. -/
def mulP (a b : Nat) (p q : Nat × Nat) : Nat × Nat :=
  ((p.1 * q.1) % a, (p.2 * q.2) % b)

/-- The pairing map respects addition. -/
theorem pair_add (a b x y : Nat) :
    pair a b ((x + y) % (a * b)) = addP a b (pair a b x) (pair a b y) := by
  simp only [pair, addP, Prod.mk.injEq]
  constructor
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a b), Nat.add_mod]
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b a), Nat.add_mod]

/-- The pairing map respects multiplication. -/
theorem pair_mul (a b x y : Nat) :
    pair a b ((x * y) % (a * b)) = mulP a b (pair a b x) (pair a b y) := by
  simp only [pair, mulP, Prod.mk.injEq]
  constructor
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a b), Nat.mul_mod]
  · rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b a), Nat.mul_mod]

/-- The pairing map sends `1` to `(1, 1)` and `0` to `(0, 0)`. -/
theorem pair_one (a b : Nat) : pair a b (1 % (a * b)) = (1 % a, 1 % b) := by
  simp only [pair, Prod.mk.injEq]
  exact ⟨Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a b),
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b a)⟩

theorem pair_zero (a b : Nat) : pair a b 0 = (0, 0) := by simp [pair]

/-- `crt` undoes the pairing map on residues mod `ab`. -/
theorem crt_pair {a b x : Nat} (h : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b)
    (hx : x < a * b) : crt a b (pair a b x).1 (pair a b x).2 = x :=
  (crt_eq_of_mod h ha hb hx (Nat.mod_mod x a).symm (Nat.mod_mod x b).symm).symm

/-- The pairing map undoes `crt` on reduced pairs. -/
theorem pair_crt {a b r s : Nat} (h : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b)
    (hr : r < a) (hs : s < b) : pair a b (crt a b r s) = (r, s) := by
  simp only [pair, Prod.mk.injEq]
  rw [crt_mod_left r s h ha hb, crt_mod_right r s h ha hb,
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs]
  exact ⟨rfl, rfl⟩

/-- The inverse `crt` respects addition too. -/
theorem crt_add {a b r s r' s' : Nat} (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) :
    crt a b ((r + r') % a) ((s + s') % b)
      = (crt a b r s + crt a b r' s') % (a * b) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hp := pair_add a b (crt a b r s) (crt a b r' s')
  simp only [pair, addP, Prod.mk.injEq] at hp
  rw [crt_mod_left r s h ha hb, crt_mod_left r' s' h ha hb,
    crt_mod_right r s h ha hb, crt_mod_right r' s' h ha hb,
    ← Nat.add_mod, ← Nat.add_mod] at hp
  exact (crt_eq_of_mod h ha hb (Nat.mod_lt _ hab)
    (hp.1.trans (Nat.mod_mod _ _).symm) (hp.2.trans (Nat.mod_mod _ _).symm)).symm

/-- The inverse `crt` respects multiplication too. -/
theorem crt_mul {a b r s r' s' : Nat} (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) :
    crt a b ((r * r') % a) ((s * s') % b)
      = (crt a b r s * crt a b r' s') % (a * b) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hp := pair_mul a b (crt a b r s) (crt a b r' s')
  simp only [pair, mulP, Prod.mk.injEq] at hp
  rw [crt_mod_left r s h ha hb, crt_mod_left r' s' h ha hb,
    crt_mod_right r s h ha hb, crt_mod_right r' s' h ha hb,
    ← Nat.mul_mod, ← Nat.mul_mod] at hp
  exact (crt_eq_of_mod h ha hb (Nat.mod_lt _ hab)
    (hp.1.trans (Nat.mod_mod _ _).symm) (hp.2.trans (Nat.mod_mod _ _).symm)).symm

/-- **CRT as a ring isomorphism** `ℤ/ab ≅ ℤ/a × ℤ/b`, for coprime `a, b > 0`:
    `pair` and `crt` are mutually inverse between residues `x < ab` and reduced
    pairs `(r, s)`, and `pair` respects `+`, `×` and `1`. -/
theorem crt_ring_iso {a b : Nat} (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) :
    (∀ x, x < a * b → crt a b (pair a b x).1 (pair a b x).2 = x) ∧
    (∀ r s, r < a → s < b → pair a b (crt a b r s) = (r, s)) ∧
    (∀ r s, crt a b r s < a * b) ∧
    (∀ x y, pair a b ((x + y) % (a * b)) = addP a b (pair a b x) (pair a b y)) ∧
    (∀ x y, pair a b ((x * y) % (a * b)) = mulP a b (pair a b x) (pair a b y)) ∧
    pair a b (1 % (a * b)) = (1 % a, 1 % b) :=
  ⟨fun _ hx => crt_pair h ha hb hx, fun _ _ hr hs => pair_crt h ha hb hr hs,
    fun r s => crt_lt r s ha hb, pair_add a b, pair_mul a b, pair_one a b⟩

/-- Example: in ℤ/10 ≅ ℤ/2 × ℤ/5, the product 7 · 8 = 56 ≡ 6 matches
    (1, 2) · (0, 3) = (0, 1). -/
theorem ring_iso_example :
    pair 2 5 7 = (1, 2) ∧ pair 2 5 8 = (0, 3) ∧
    mulP 2 5 (1, 2) (0, 3) = (0, 1) ∧ crt 2 5 0 1 = 6 ∧ (7 * 8) % 10 = 6 := by
  decide +kernel

/-! ## §9–§11 examples and the Appendix A checks on idempotents -/

/-- Checks, for a list of moduli with product `M` and candidate idempotents `es`:
    `eᵢ ≡ δᵢⱼ (mod mⱼ)`, `Σ eᵢ ≡ 1`, `eᵢ² ≡ eᵢ`, `eᵢ eⱼ ≡ 0 (i ≠ j)` modulo `M`,
    and reconstruction of every residue `x < M`. -/
def idemCheck (ms es : List Nat) : Bool :=
  let M := prod ms
  let n := ms.length
  es.length == n &&
  (List.range n).all (fun i => (List.range n).all (fun j =>
      es[i]! % ms[j]! == (if i == j then 1 else 0) &&
      es[i]! * es[j]! % M == (if i == j then es[i]! else 0))) &&
  es.foldl (· + ·) 0 % M == 1 &&
  (List.range M).all (fun x =>
      ((List.zipWith (fun e m => e * (x % m)) es ms).foldl (· + ·) 0) % M == x)

theorem idem_2_3_5   : idemCheck [2, 3, 5] [15, 10, 6] = true := by decide +kernel
theorem idem_3_4_5   : idemCheck [3, 4, 5] [40, 45, 36] = true := by decide +kernel
theorem idem_2_3_7   : idemCheck [2, 3, 7] [21, 28, 36] = true := by decide +kernel
theorem idem_4_9_25  : idemCheck [4, 9, 25] [225, 100, 576] = true := by
  decide +kernel

theorem idem_sums :
    (15 + 10 + 6 = 31) ∧ (40 + 45 + 36 = 121) ∧ (21 + 28 + 36 = 85) ∧
      (225 + 100 + 576 = 901) := by
  decide

/-! ## §12. Digitwise with n shrinkings: some recovery checks -/

/-- Number of distinct remainder tuples the ten digits produce. -/
def tupleCount (ms : List Nat) : Nat :=
  ((List.range 10).map (fun d => ms.map (d % ·))).eraseDups.length

/-- Appendix A, check 9: the ten digits are separated exactly when the lcm
    is ≥ 10. -/
theorem lcm_criterion_examples :
    tupleCount [2, 5] = 10 ∧ tupleCount [3, 4] = 10 ∧ tupleCount [2, 3, 5] = 10 ∧
    tupleCount [3, 4, 5] = 10 ∧ tupleCount [2, 3] ≠ 10 ∧
      tupleCount [2, 4] = 4 := by
  decide

/-! ## §13. The odd product g(x) = 1 · 3 · 5 ⋯ (largest odd ≤ x), and ℤ/n

Removing the even factors 2 · 4 ⋯ = 2^⌊x/2⌋ · ⌊x/2⌋! from `x!` leaves the
product of the odd numbers up to `x`:
    odd  x = 2k+1:  g(x) = x! / (2^((x-1)/2) · ((x-1)/2)!)
    even x = 2k:    g(x) = x! / (2^(x/2) · (x/2)!)
Both cases are `x! = 2^⌊x/2⌋ · ⌊x/2⌋! · g(x)` (`fact_split`). `g(x)` is a
multiple of every odd number `≤ x`, so it is `0` in `ℤ/m` for those `m`. In
`ℤ/n` with `2^⌊x/2⌋ · ⌊x/2⌋!` invertible mod `n`, the division becomes
multiplication by an inverse computed with `xgcd` (`gMod`), and by CRT `g(x)`
mod `ab` is rebuilt from `g(x)` mod `a` and mod `b`. -/

/-- Factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-- `oddProd k = 1 · 3 · 5 ⋯ (2k+1)`. -/
def oddProd : Nat → Nat
  | 0 => 1
  | k + 1 => oddProd k * (2 * k + 3)

/-- `g x` = product of the odd numbers `≤ x` (`g 0 = 1`, the empty product). -/
def g (x : Nat) : Nat := oddProd ((x - 1) / 2)

/-- Odd case: `(2k+1)! = 2^k · k! · g(2k+1)`. -/
theorem fact_odd_split (k : Nat) :
    fact (2 * k + 1) = 2 ^ k * fact k * g (2 * k + 1) := by
  rw [show g (2 * k + 1) = oddProd k by simp [g]]
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [e, fact, fact, ih, oddProd, fact, Nat.pow_succ]
    grind

/-- Even case: `(2k)! = 2^k · k! · g(2k)`. -/
theorem fact_even_split : ∀ k : Nat, fact (2 * k) = 2 ^ k * fact k * g (2 * k)
  | 0 => rfl
  | k + 1 => by
    have hg : g (2 * (k + 1)) = g (2 * k + 1) := by simp [g]; congr 1; omega
    have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hg, e, fact, fact_odd_split, fact, Nat.pow_succ]
    grind

/-- Both cases at once: `x! = 2^⌊x/2⌋ · ⌊x/2⌋! · g(x)`. -/
theorem fact_split (x : Nat) : fact x = 2 ^ (x / 2) * fact (x / 2) * g x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have e : x = 2 * (x / 2) := by omega
    conv => lhs; rw [e]
    conv => rhs; rw [e]
    rw [fact_even_split, show 2 * (x / 2) / 2 = x / 2 by omega]
  · have e : x = 2 * (x / 2) + 1 := by omega
    conv => lhs; rw [e]
    conv => rhs; rw [e]
    rw [fact_odd_split, show (2 * (x / 2) + 1) / 2 = x / 2 by omega]

/-- The two formulas as divisions (both exact). -/
theorem g_odd_formula (k : Nat) :
    g (2 * k + 1) = fact (2 * k + 1) / (2 ^ k * fact k) := by
  rw [fact_odd_split, Nat.mul_div_cancel_left]
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (fact_pos k)

theorem g_even_formula (k : Nat) :
    g (2 * k) = fact (2 * k) / (2 ^ k * fact k) := by
  rw [fact_even_split, Nat.mul_div_cancel_left]
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (fact_pos k)

theorem odd_dvd_oddProd : ∀ {j k : Nat}, j ≤ k → (2 * j + 1) ∣ oddProd k
  | j, 0, h => by
    have : j = 0 := by omega
    subst this; exact Nat.dvd_refl _
  | j, k + 1, h => by
    rw [oddProd]
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · exact Nat.dvd_mul_right_of_dvd (odd_dvd_oddProd (by omega)) _
    · have : j = k + 1 := by omega
      subst this
      exact ⟨oddProd k, by rw [Nat.mul_comm]; congr 1⟩

/-- `g(x)` is a multiple of every odd `m ≤ x` … -/
theorem odd_dvd_g {m x : Nat} (hm : m % 2 = 1) (hle : m ≤ x) : m ∣ g x := by
  have h := odd_dvd_oddProd (j := m / 2) (k := (x - 1) / 2) (by omega)
  rwa [show 2 * (m / 2) + 1 = m by omega] at h

/-- … so `g(x) = 0` in `ℤ/m` for every odd `m ≤ x`. -/
theorem g_mod_odd {m x : Nat} (hm : m % 2 = 1) (hle : m ≤ x) : g x % m = 0 :=
  Nat.mod_eq_zero_of_dvd (odd_dvd_g hm hle)

/-- Inverse of `a` modulo `n`, from extended Euclid. -/
def modInv (a n : Nat) : Nat := ((xgcd a n).1 % (n : Int)).toNat

theorem modInv_spec {a n : Nat} (h : Nat.Coprime a n) (hn : 0 < n) :
    a * modInv a n % n = 1 % n := by
  have hs := xgcd_spec a n
  rw [show Nat.gcd a n = 1 from h] at hs
  have hnz : (n : Int) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  have hk : ((modInv a n : Nat) : Int) = (xgcd a n).1 % n :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hnz)
  have key : ((a * modInv a n % n : Nat) : Int) = ((1 % n : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul, hk, Int.natCast_emod]
    have hE : (a : Int) * (xgcd a n).1 = 1 + n * (-(xgcd a n).2) := by grind
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, hE,
      Int.add_mul_emod_self_left]
    rfl
  exact_mod_cast key

/-- `g(x)` in `ℤ/n` by the formula: `x! · (2^⌊x/2⌋ · ⌊x/2⌋!)⁻¹ mod n`. -/
def gMod (x n : Nat) : Nat :=
  fact x % n * modInv (2 ^ (x / 2) * fact (x / 2)) n % n

/-- The division in ℤ/n is valid whenever the removed even part is invertible
    mod `n` (e.g. `n` odd with every prime factor `> x/2`). -/
theorem gMod_spec {x n : Nat} (h : Nat.Coprime (2 ^ (x / 2) * fact (x / 2)) n)
    (hn : 0 < n) : gMod x n = g x % n := by
  unfold gMod
  rw [fact_split, Nat.mod_mul_mod, Nat.mul_comm (2 ^ (x / 2) * fact (x / 2)),
    Nat.mul_assoc, Nat.mul_mod, modInv_spec h hn, ← Nat.mul_mod, Nat.mul_one]

/-- CRT: any number mod `ab` is rebuilt from its remainders mod `a` and `b`. -/
theorem mod_eq_crt {a b : Nat} (x : Nat) (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) : x % (a * b) = crt a b (x % a) (x % b) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  refine crt_eq_of_mod h ha hb (Nat.mod_lt _ hab) ?_ ?_
  · rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a b)]
  · rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b a)]

/-- `g(x)` in `ℤ/ab` from `g(x)` in `ℤ/a` and `ℤ/b`. -/
theorem g_crt {a b : Nat} (x : Nat) (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) : g x % (a * b) = crt a b (g x % a) (g x % b) :=
  mod_eq_crt (g x) h ha hb

/-- Examples: g(7) = 105, g(8) = 105, g(10) = 945; g(7) in ℤ/11 by the
    inverse formula; g(15) = 2027025 rebuilt mod 323 = 17 · 19 by CRT. -/
theorem g_examples :
    g 7 = 105 ∧ g 8 = 105 ∧ g 10 = 945 ∧ g 15 = 2027025 ∧
    fact 7 / (2 ^ 3 * fact 3) = 105 ∧ fact 10 / (2 ^ 5 * fact 5) = 945 ∧
    gMod 7 11 = 105 % 11 ∧ gMod 10 13 = 945 % 13 ∧
    crt 17 19 (g 15 % 17) (g 15 % 19) = g 15 % 323 := by
  decide +kernel

/-! ## §13, Theorem 5: g(x) / lcm as a product over primes

Let `L(x)` be the lcm of the odd numbers up to `x`, and for an odd prime `P`
let `Nᵢ = ⌊(⌊x / Pⁱ⌋ + 1) / 2⌋`, the number of odd multiples of `Pⁱ` up to `x`.
Then
    g(x) = L(x) · ∏_{P odd prime} P ^ e_P(x),   e_P(x) = Σ_{i ≥ 1} max(Nᵢ − 1, 0)
(`g_eq_oddLcm_mul_R`). The first odd multiple of each `Pⁱ` goes into the lcm;
every later one, at steps of `2Pⁱ`, adds one `P` to the ratio.

Core Lean has no prime factorisation, so this section first proves what it
needs: primes, Euclid's lemma, the exponent `v p m` of `p` in `m`, and that
every odd `m` is the product of its prime powers. The proof is by induction
on `x`: at an odd `m = x + 1`, `g` gains the factor `m`, the lcm gains
`m / gcd(L, m)`, and the ratio gains `∏ P ^ cₚ = gcd(L, m)`; the two cases are
`m = qᴱ` (gain `q` in the lcm) and `m = a · b` with coprime `a, b > 1`
(`m` already divides `L`). -/

/-! ### Finite sums and products over `0, 1, …, n-1` -/

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

def prodTo (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodTo f n * f n

theorem sumTo_congr {f f' : Nat → Nat} :
    ∀ {n}, (∀ i, i < n → f i = f' i) → sumTo f n = sumTo f' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumTo]
    rw [sumTo_congr (fun i hi => h i (by omega)), h n (by omega)]

theorem prodTo_congr {f f' : Nat → Nat} :
    ∀ {n}, (∀ i, i < n → f i = f' i) → prodTo f n = prodTo f' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [prodTo]
    rw [prodTo_congr (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_add (f f' : Nat → Nat) :
    ∀ n, sumTo (fun i => f i + f' i) n = sumTo f n + sumTo f' n
  | 0 => rfl
  | n + 1 => by simp only [sumTo]; rw [sumTo_add f f' n]; omega

theorem prodTo_mul (f f' : Nat → Nat) :
    ∀ n, prodTo (fun i => f i * f' i) n = prodTo f n * prodTo f' n
  | 0 => rfl
  | n + 1 => by
    simp only [prodTo]; rw [prodTo_mul f f' n, Nat.mul_mul_mul_comm]

theorem prodTo_one {f : Nat → Nat} :
    ∀ {n}, (∀ i, i < n → f i = 1) → prodTo f n = 1
  | 0, _ => rfl
  | n + 1, h => by
    simp only [prodTo]
    rw [prodTo_one (fun i hi => h i (by omega)), h n (by omega)]

/-- A product with one factor `≠ 1` is that factor. -/
theorem prodTo_single {f : Nat → Nat} {q : Nat} :
    ∀ {n}, q < n → (∀ i, i < n → i ≠ q → f i = 1) → prodTo f n = f q
  | 0, hq, _ => absurd hq (by omega)
  | n + 1, hq, h => by
    simp only [prodTo]
    by_cases hqn : q = n
    · subst hqn
      rw [prodTo_one (fun i hi => h i (by omega) (by omega)), Nat.one_mul]
    · rw [prodTo_single (by omega) (fun i hi hiq => h i (by omega) hiq),
        h n (by omega) (Ne.symm hqn), Nat.mul_one]

/-- Extending the range by factors equal to `1` changes nothing. -/
theorem prodTo_extend {f : Nat → Nat} {n : Nat} :
    ∀ {n'}, n ≤ n' → (∀ k, n ≤ k → k < n' → f k = 1) → prodTo f n' = prodTo f n
  | 0, h, _ => by rw [show n = 0 by omega]
  | n' + 1, h, hf => by
    by_cases hn : n = n' + 1
    · rw [hn]
    · simp only [prodTo]
      rw [prodTo_extend (by omega) (fun k h1 h2 => hf k h1 (by omega)),
        hf n' (by omega) (by omega), Nat.mul_one]

theorem dvd_prodTo {f : Nat → Nat} : ∀ {n i}, i < n → f i ∣ prodTo f n
  | 0, _, h => absurd h (by omega)
  | n + 1, i, h => by
    simp only [prodTo]
    by_cases hi : i = n
    · subst hi; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (dvd_prodTo (by omega)) _

/-- Counting `i < n` with `i + 1 ≤ k` gives `min n k`. -/
theorem sumTo_count (k : Nat) :
    ∀ n, sumTo (fun i => if i + 1 ≤ k then 1 else 0) n = min n k
  | 0 => by simp [sumTo]
  | n + 1 => by
    simp only [sumTo]; rw [sumTo_count k n]; split <;> omega

/-! ### Primes and Euclid's lemma -/

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d < p → 2 ≤ d → ¬ d ∣ p

instance (p : Nat) : Decidable (Prime p) := by unfold Prime; infer_instance

theorem Prime.eq_one_or_self {p d : Nat} (hp : Prime p) (hd : d ∣ p) :
    d = 1 ∨ d = p := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hle := Nat.le_of_dvd hp0 hd
  have hd0 : d ≠ 0 := by
    rintro rfl; rw [Nat.zero_dvd] at hd; omega
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases h2 : d = p
    · exact Or.inr h2
    · exact absurd hd (hp.2 d (by omega) (by omega))

theorem exists_prime_dvd (n : Nat) (hn : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  by_cases h : Prime n
  · exact ⟨n, h, Nat.dvd_refl n⟩
  · have : ∃ d, d < n ∧ 2 ≤ d ∧ d ∣ n := by
      apply Classical.byContradiction
      intro hne
      exact h ⟨hn, fun d h1 h2 h3 => hne ⟨d, h1, h2, h3⟩⟩
    obtain ⟨d, h1, h2, h3⟩ := this
    obtain ⟨p, hp, hpd⟩ := exists_prime_dvd d h2
    exact ⟨p, hp, Nat.dvd_trans hpd h3⟩
termination_by n

theorem Prime.coprime_of_not_dvd {p a : Nat} (hp : Prime p) (h : ¬ p ∣ a) :
    Nat.Coprime p a := by
  rcases hp.eq_one_or_self (Nat.gcd_dvd_left p a) with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ Nat.gcd_dvd_right p a) h

theorem Prime.dvd_mul {p a b : Nat} (hp : Prime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

theorem Prime.dvd_of_dvd_pow {p q : Nat} (hp : Prime p) :
    ∀ {E}, p ∣ q ^ E → p ∣ q
  | 0, h => by
    rw [Nat.pow_zero] at h
    have := Nat.eq_one_of_dvd_one h; have := hp.1; omega
  | E + 1, h => by
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with h' | h'
    · exact Prime.dvd_of_dvd_pow hp h'
    · exact h'

theorem Prime.eq_of_dvd {p q : Nat} (hp : Prime p) (hq : Prime q) (h : p ∣ q) :
    p = q := by
  rcases hq.eq_one_or_self h with h1 | h1
  · have := hp.1; omega
  · exact h1

/-! ### The exponent `v p m` of `p` in `m` -/

def v (p m : Nat) : Nat :=
  if h : 1 < p ∧ 0 < m ∧ m % p = 0 then v p (m / p) + 1 else 0
termination_by m
decreasing_by exact Nat.div_lt_self h.2.1 h.1

theorem pow_v_dvd (p m : Nat) : p ^ v p m ∣ m := by
  induction m using v.induct p with
  | case1 m h ih =>
    rw [v, dite_eq_left h, Nat.pow_succ]
    have hd : p ∣ m := Nat.dvd_of_mod_eq_zero h.2.2
    conv => rhs; rw [← Nat.div_mul_cancel hd]
    exact Nat.mul_dvd_mul ih (Nat.dvd_refl p)
  | case2 m h =>
    rw [v, dite_eq_right h, Nat.pow_zero]; exact Nat.one_dvd m

theorem not_pow_succ_v_dvd {p : Nat} (hp : 1 < p) (m : Nat) (hm : 0 < m) :
    ¬ p ^ (v p m + 1) ∣ m := by
  induction m using v.induct p with
  | case1 m h ih =>
    rw [v, dite_eq_left h]
    have hd : p ∣ m := Nat.dvd_of_mod_eq_zero h.2.2
    have hm' : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hd) (by omega)
    intro hc
    have hc' : p ^ (v p (m / p) + 1) * p ∣ m / p * p := by
      rw [← Nat.pow_succ, Nat.div_mul_cancel hd]; exact hc
    exact ih hm' (Nat.dvd_of_mul_dvd_mul_right (by omega) hc')
  | case2 m h =>
    rw [v, dite_eq_right h, Nat.zero_add, Nat.pow_one]
    intro hc
    exact h ⟨hp, hm, Nat.mod_eq_zero_of_dvd hc⟩

theorem pow_dvd_iff_le_v {p m i : Nat} (hp : 1 < p) (hm : 0 < m) :
    p ^ i ∣ m ↔ i ≤ v p m := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hlt
    exact not_pow_succ_v_dvd hp m hm
      (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) h)
  · intro h
    exact Nat.dvd_trans (Nat.pow_dvd_pow p h) (pow_v_dvd p m)

theorem v_congr {p a b : Nat} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ i, p ^ i ∣ a ↔ p ^ i ∣ b) : v p a = v p b := by
  have h1 := (pow_dvd_iff_le_v hp hb).mp ((h _).mp (pow_v_dvd p a))
  have h2 := (pow_dvd_iff_le_v hp ha).mp ((h _).mpr (pow_v_dvd p b))
  omega

theorem v_eq_zero {p m : Nat} (h : ¬ p ∣ m) : v p m = 0 := by
  rw [v, dite_eq_right]
  exact fun h' => h (Nat.dvd_of_mod_eq_zero h'.2.2)

theorem v_mul_self {p m : Nat} (hp : 1 < p) (hm : 0 < m) :
    v p (p * m) = v p m + 1 := by
  rw [v, dite_eq_left ⟨hp, Nat.mul_pos (by omega) hm, Nat.mul_mod_right p m⟩,
    Nat.mul_div_cancel_left m (by omega)]

theorem v_pow_self {q : Nat} (hq : 1 < q) : ∀ E, v q (q ^ E) = E
  | 0 => by
    rw [Nat.pow_zero]; apply v_eq_zero
    intro h; have := Nat.eq_one_of_dvd_one h; omega
  | E + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm,
      v_mul_self hq (Nat.pow_pos (n := E) (by omega)),
      v_pow_self hq E]

theorem v_mul_other {p q m : Nat} (hp : Prime p) (hq : Prime q) (hpq : p ≠ q)
    (hm : 0 < m) : v p (q * m) = v p m := by
  have hp1 : 1 < p := by have := hp.1; omega
  have hq0 : 0 < q := by have := hq.1; omega
  apply v_congr hp1 (Nat.mul_pos hq0 hm) hm
  intro i
  have hc : Nat.Coprime (p ^ i) q :=
    Nat.Coprime.pow_left i (hp.coprime_of_not_dvd fun h => hpq (hp.eq_of_dvd hq h))
  exact ⟨fun h => hc.dvd_of_dvd_mul_left h, fun h => Nat.dvd_mul_left_of_dvd h q⟩

theorem v_lt {p m : Nat} (hp : 1 < p) (hm : 0 < m) : v p m < m :=
  Nat.lt_of_lt_of_le (Nat.lt_pow_self hp) (Nat.le_of_dvd hm (pow_v_dvd p m))

/-! ### Odd numbers are products of their prime powers -/

def OddPrime (p : Nat) : Prop := Prime p ∧ p % 2 = 1

instance (p : Nat) : Decidable (OddPrime p) := by unfold OddPrime; infer_instance

theorem odd_of_dvd_odd {d m : Nat} (hm : m % 2 = 1) (h : d ∣ m) : d % 2 = 1 := by
  apply Classical.byContradiction
  intro hd
  have h2 : 2 ∣ m := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) h
  have := Nat.mod_eq_zero_of_dvd h2; omega

/-- `m = ∏_{p < B, p odd prime} p ^ v p m` for odd `m < B`. -/
theorem factorization (B : Nat) : ∀ (m : Nat), m % 2 = 1 → m < B →
    prodTo (fun p => if OddPrime p then p ^ v p m else 1) B = m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro hodd hB
  by_cases h1 : m = 1
  · subst h1
    apply prodTo_one
    intro p _
    split
    · rename_i hp
      rw [v_eq_zero, Nat.pow_zero]
      intro h; have := Nat.eq_one_of_dvd_one h; have := hp.1.1; omega
    · rfl
  · obtain ⟨q, hq, hqm⟩ := exists_prime_dvd m (by omega)
    have hq2 : 2 ≤ q := hq.1
    have hqodd : q % 2 = 1 := odd_of_dvd_odd hodd hqm
    obtain ⟨m', rfl⟩ := hqm
    have hm' : 0 < m' := by
      apply Nat.pos_of_ne_zero; rintro rfl; rw [Nat.mul_zero] at hodd; omega
    have hlt : m' < q * m' := by
      have := Nat.mul_le_mul_right m' hq2; omega
    have hodd' : m' % 2 = 1 := odd_of_dvd_odd hodd (Nat.dvd_mul_left m' q)
    have step : ∀ p, p < B →
        (if OddPrime p then p ^ v p (q * m') else 1)
          = (if OddPrime p then p ^ v p m' else 1) * (if p = q then q else 1) := by
      intro p _
      by_cases hp : OddPrime p
      · rw [ite_eq_left hp, ite_eq_left hp]
        by_cases hpq : p = q
        · subst hpq
          rw [ite_eq_left rfl, v_mul_self (by omega) hm', Nat.pow_succ]
        · rw [ite_eq_right hpq, v_mul_other hp.1 hq hpq hm', Nat.mul_one]
      · rw [ite_eq_right hp, ite_eq_right hp, Nat.one_mul]
        split
        · rename_i hpq; subst hpq; exact absurd ⟨hq, hqodd⟩ hp
        · rfl
    rw [prodTo_congr step, prodTo_mul, ih m' hlt hodd' (by omega),
      prodTo_single (q := q) (by
        have := Nat.le_of_dvd (by omega) (Nat.dvd_mul_right q m'); omega)
        (fun i _ hi => ite_eq_right hi), ite_eq_left rfl, Nat.mul_comm]

/-! ### The lcm of the odd numbers up to `x` -/

def oddLcm : Nat → Nat
  | 0 => 1
  | x + 1 => if (x + 1) % 2 = 1 then Nat.lcm (oddLcm x) (x + 1) else oddLcm x

theorem oddLcm_pos : ∀ x, 0 < oddLcm x
  | 0 => by decide
  | x + 1 => by
    simp only [oddLcm]; split
    · exact Nat.lcm_pos (oddLcm_pos x) (by omega)
    · exact oddLcm_pos x

theorem dvd_oddLcm {k : Nat} (hk : k % 2 = 1) : ∀ {x}, k ≤ x → k ∣ oddLcm x
  | 0, h => by omega
  | x + 1, h => by
    simp only [oddLcm]
    by_cases hkx : k = x + 1
    · subst hkx; rw [ite_eq_left hk]; exact Nat.dvd_lcm_right _ _
    · split
      · exact Nat.dvd_trans (dvd_oddLcm hk (by omega)) (Nat.dvd_lcm_left _ _)
      · exact dvd_oddLcm hk (by omega)

theorem oddLcm_dvd {M : Nat} :
    ∀ {x}, (∀ k, k % 2 = 1 → k ≤ x → k ∣ M) → oddLcm x ∣ M
  | 0, _ => Nat.one_dvd M
  | x + 1, h => by
    simp only [oddLcm]; split
    · exact Nat.lcm_dvd (oddLcm_dvd fun k hk hkx => h k hk (by omega))
        (h _ ‹_› (by omega))
    · exact oddLcm_dvd fun k hk hkx => h k hk (by omega)

/-! ### The formula: `Nᵢ`, the exponents `e_P` and the ratio `R` -/

/-- `Nᵢ` = number of odd multiples of `p ^ i` up to `x`. -/
def N (p i x : Nat) : Nat := (x / p ^ i + 1) / 2

/-- `e_P(x) = Σ_{i ≥ 1} max(Nᵢ − 1, 0)` (terms with `p ^ i > x` are `0`). -/
def e (p x : Nat) : Nat := sumTo (fun i => N p (i + 1) x - 1) x

/-- `R(x) = ∏_{P ≤ x odd prime} P ^ e_P(x)`. -/
def R (x : Nat) : Nat :=
  prodTo (fun p => if OddPrime p then p ^ e p x else 1) (x + 1)

/-! ### How each piece changes from `x` to `x + 1` -/

theorem g_succ (x : Nat) :
    g (x + 1) = if (x + 1) % 2 = 1 then g x * (x + 1) else g x := by
  unfold g
  split
  · rcases Nat.eq_zero_or_pos x with h | h
    · subst h; rfl
    · rw [show (x + 1 - 1) / 2 = (x - 1) / 2 + 1 by omega, oddProd]
      congr 1; omega
  · congr 1; omega

theorem div_succ {q : Nat} (hq : 0 < q) (x : Nat) :
    (x + 1) / q = x / q + if q ∣ x + 1 then 1 else 0 := by
  have h1 := Nat.div_add_mod x q
  have h2 := Nat.mod_lt x hq
  by_cases hr : x % q + 1 = q
  · have e1 : x + 1 = q * (x / q + 1) := by rw [Nat.mul_add]; omega
    rw [ite_eq_left ⟨_, e1⟩, e1, Nat.mul_div_cancel_left _ hq]
  · have e1 : x + 1 = (x % q + 1) + q * (x / q) := by omega
    have hnd : ¬ q ∣ x + 1 := by
      intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at this
      omega
    rw [ite_eq_right hnd, e1, Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt (by omega)]
    omega

theorem pow_odd {p : Nat} (hp : p % 2 = 1) (i : Nat) : p ^ i % 2 = 1 := by
  rw [Nat.pow_mod, hp, Nat.one_pow]

/-- For `q` odd and `q ∣ y`, the quotient `y / q` has the parity of `y`. -/
theorem quot_parity {q y : Nat} (hq : q % 2 = 1) (h : q ∣ y) :
    (y / q) % 2 = y % 2 := by
  conv => rhs; rw [← Nat.mul_div_cancel' h]
  rw [Nat.mul_mod, hq, Nat.one_mul, Nat.mod_mod]

theorem N_succ_even {p : Nat} (hp : p % 2 = 1) (i x : Nat) (hx : (x + 1) % 2 = 0) :
    N p i (x + 1) = N p i x := by
  have hq : 0 < p ^ i := Nat.pow_pos (by omega)
  unfold N
  rw [div_succ hq]
  split
  · rename_i hd
    have := quot_parity (pow_odd hp i) hd
    rw [div_succ hq, ite_eq_left hd] at this
    omega
  · rfl

theorem N_succ_odd {p : Nat} (hp : p % 2 = 1) (i x : Nat) (hx : (x + 1) % 2 = 1) :
    N p i (x + 1) = N p i x + if p ^ i ∣ x + 1 then 1 else 0 := by
  have hq : 0 < p ^ i := Nat.pow_pos (by omega)
  unfold N
  rw [div_succ hq]
  split
  · rename_i hd
    have := quot_parity (pow_odd hp i) hd
    rw [div_succ hq, ite_eq_left hd] at this
    omega
  · rfl

/-- The last term `i = x` of `e p (x+1)` vanishes. -/
theorem N_top {p : Nat} (hp : 1 < p) (x : Nat) : N p (x + 1) (x + 1) - 1 = 0 := by
  unfold N; rw [Nat.div_eq_of_lt (Nat.lt_pow_self hp)]

theorem e_succ_even {p : Nat} (hp : OddPrime p) (x : Nat) (hx : (x + 1) % 2 = 0) :
    e p (x + 1) = e p x := by
  have hp1 : 1 < p := by have := hp.1.1; omega
  unfold e
  simp only [sumTo]
  rw [N_top hp1, Nat.add_zero]
  exact sumTo_congr fun i _ => by rw [N_succ_even hp.2 _ _ hx]

/-- `c p x` = number of `i ∈ [1, x]` with `p^i ∣ x+1` and `p^i ≤ x`. -/
def c (p x : Nat) : Nat :=
  sumTo (fun i => if p ^ (i + 1) ∣ x + 1 ∧ p ^ (i + 1) ≤ x then 1 else 0) x

theorem e_succ_odd {p : Nat} (hp : OddPrime p) (x : Nat) (hx : (x + 1) % 2 = 1) :
    e p (x + 1) = e p x + c p x := by
  have hp1 : 1 < p := by have := hp.1.1; omega
  unfold e c
  simp only [sumTo]
  rw [N_top hp1, Nat.add_zero, ← sumTo_add]
  apply sumTo_congr
  intro i _
  rw [N_succ_odd hp.2 _ _ hx]
  have hq : 0 < p ^ (i + 1) := Nat.pow_pos (by omega)
  have hiff : 1 ≤ N p (i + 1) x ↔ p ^ (i + 1) ≤ x := by
    unfold N
    have := (Nat.le_div_iff_mul_le hq (x := 1) (y := x))
    rw [Nat.one_mul] at this
    omega
  by_cases hd : p ^ (i + 1) ∣ x + 1
  · rw [ite_eq_left hd]
    by_cases hl : p ^ (i + 1) ≤ x
    · rw [ite_eq_left ⟨hd, hl⟩]; have := hiff.mpr hl; omega
    · rw [ite_eq_right (fun h => hl h.2)]
      have : ¬ 1 ≤ N p (i + 1) x := fun h => hl (hiff.mp h)
      omega
  · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.1)]; omega

/-- `e p x = 0` when `x < 3p`: no odd multiple of `p` beyond `p` itself. -/
theorem e_eq_zero {p x : Nat} (hp : 1 < p) (h : x < 3 * p) : e p x = 0 := by
  unfold e
  have : ∀ i, i < x → N p (i + 1) x - 1 = 0 := by
    intro i _
    unfold N
    have h1 : x / p ^ (i + 1) ≤ x / p :=
      Nat.div_le_div_left (by
        have := Nat.pow_le_pow_right (n := p) (by omega) (show 1 ≤ i + 1 by omega)
        rwa [Nat.pow_one] at this) (by omega)
    have h2 : x / p < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  rw [sumTo_congr this]
  clear this
  induction x with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih (by omega)]

/-- `S x = ∏_{P ≤ x odd prime} P ^ c_P(x)`: the factor by which `R` grows at
    an odd step. -/
def Sfac (x : Nat) : Nat :=
  prodTo (fun p => if OddPrime p then p ^ c p x else 1) (x + 1)

theorem R_succ (x : Nat) :
    R (x + 1) = if (x + 1) % 2 = 1 then R x * Sfac x else R x := by
  have hL : R (x + 1)
      = prodTo (fun p => if OddPrime p then p ^ e p (x + 1) else 1) (x + 1) := by
    unfold R
    apply prodTo_extend (by omega)
    intro k h1 h2
    have hk : k = x + 1 := by omega
    subst hk
    split
    · rename_i hp
      rw [e_eq_zero (by have := hp.1.1; omega) (by omega), Nat.pow_zero]
    · rfl
  rw [hL]
  split
  · rename_i hx
    unfold R Sfac
    rw [← prodTo_mul]
    apply prodTo_congr
    intro p _
    by_cases hp : OddPrime p
    · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, e_succ_odd hp x hx,
        Nat.pow_add]
    · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp]
  · rename_i hx
    unfold R
    apply prodTo_congr
    intro p _
    by_cases hp : OddPrime p
    · rw [ite_eq_left hp, ite_eq_left hp, e_succ_even hp x (by omega)]
    · rw [ite_eq_right hp, ite_eq_right hp]

/-! ### The key step: at an odd `m = x + 1`, `Sfac x = gcd (oddLcm x) m` -/

theorem Prime.dvd_prodTo {q : Nat} (hq : Prime q) {f : Nat → Nat} :
    ∀ {n}, q ∣ prodTo f n → ∃ i, i < n ∧ q ∣ f i
  | 0, h => by
    simp only [prodTo] at h
    have := Nat.eq_one_of_dvd_one h; have := hq.1; omega
  | n + 1, h => by
    simp only [prodTo] at h
    rcases hq.dvd_mul h with h' | h'
    · obtain ⟨i, hi, hd⟩ := Prime.dvd_prodTo hq h'
      exact ⟨i, by omega, hd⟩
    · exact ⟨n, by omega, h'⟩

/-- Evaluating `c p x` when the condition `p^(i+1) ≤ x` cuts the count at `k`. -/
theorem c_eq {p x k : Nat} (hp : OddPrime p) (hx : (x + 1) % 2 = 1)
    (hk : ∀ i, i + 1 ≤ v p (x + 1) → (p ^ (i + 1) ≤ x ↔ i + 1 ≤ k))
    (hkv : k ≤ v p (x + 1)) (hkx : k ≤ x) : c p x = k := by
  have hp1 : 1 < p := by have := hp.1.1; omega
  unfold c
  rw [sumTo_congr (f' := fun i => if i + 1 ≤ k then 1 else 0), sumTo_count]
  · omega
  · intro i _
    have hdv := pow_dvd_iff_le_v (i := i + 1) hp1 (show 0 < x + 1 by omega)
    by_cases hi : i + 1 ≤ k
    · rw [ite_eq_left hi,
        ite_eq_left ⟨hdv.mpr (by omega), (hk i (by omega)).mpr hi⟩]
    · rw [ite_eq_right hi, ite_eq_right]
      rintro ⟨h1, h2⟩
      exact hi ((hk i (hdv.mp h1)).mp h2)

/-- Prime-power case: `m = q ^ E` is not a divisor of `oddLcm (m - 1)`. -/
theorem not_pow_dvd_oddLcm {q E x : Nat} (hq : OddPrime q) (hE : 1 ≤ E)
    (hm : q ^ E = x + 1) : ¬ q ^ E ∣ oddLcm x := by
  have hq1 : 1 < q := by have := hq.1.1; omega
  let T := prodTo (fun k => if k % 2 = 1 then k / q ^ v q k else 1) (x + 1)
  have hT : ¬ q ∣ T := by
    intro h
    obtain ⟨i, _, hi⟩ := hq.1.dvd_prodTo h
    split at hi
    · rename_i hodd
      have hi0 : 0 < i := by omega
      have hsplit := Nat.mul_div_cancel' (pow_v_dvd q i)
      apply not_pow_succ_v_dvd hq1 i hi0
      conv => rhs; rw [← hsplit]
      rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) hi
    · have := Nat.eq_one_of_dvd_one hi; omega
  have hall : ∀ k, k % 2 = 1 → k ≤ x → k ∣ q ^ (E - 1) * T := by
    intro k hk hkx
    have hk0 : 0 < k := by omega
    have hvk : v q k ≤ E - 1 := by
      have h1 : q ^ v q k < q ^ E :=
        Nat.lt_of_le_of_lt (Nat.le_of_dvd hk0 (pow_v_dvd q k)) (by omega)
      have := (Nat.pow_lt_pow_iff_right hq1).mp h1
      omega
    have hu : k / q ^ v q k ∣ T := by
      have := dvd_prodTo (f := fun k => if k % 2 = 1 then k / q ^ v q k else 1)
        (n := x + 1) (i := k) (by omega)
      rwa [ite_eq_left hk] at this
    rw [← Nat.mul_div_cancel' (pow_v_dvd q k)]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow q hvk) hu
  intro h
  have hL := oddLcm_dvd hall
  have hpe : q ^ (E - 1) * q = q ^ E := by
    rw [← Nat.pow_succ]; congr 1; omega
  have : q ^ (E - 1) * q ∣ q ^ (E - 1) * T := by
    rw [hpe]; exact Nat.dvd_trans h hL
  exact hT (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) this)

theorem Sfac_eq_gcd (x : Nat) (hx : (x + 1) % 2 = 1) :
    Sfac x = Nat.gcd (oddLcm x) (x + 1) := by
  rcases Nat.eq_zero_or_pos x with h0 | hxpos
  · subst h0; decide
  have hm : 0 < x + 1 := by omega
  obtain ⟨q, hqp, hqm⟩ := exists_prime_dvd (x + 1) (by omega)
  have hq : OddPrime q := ⟨hqp, odd_of_dvd_odd hx hqm⟩
  have hq1 : 1 < q := by have := hqp.1; omega
  obtain ⟨E, hEdef⟩ : ∃ E, v q (x + 1) = E := ⟨_, rfl⟩
  have hE : 1 ≤ E := hEdef ▸ (pow_dvd_iff_le_v hq1 hm).mp (by rwa [Nat.pow_one])
  have hab := Nat.mul_div_cancel' (pow_v_dvd q (x + 1))
  rw [hEdef] at hab
  -- write m = a * b with a = q ^ E
  by_cases hb : (x + 1) / q ^ E = 1
  · ---- prime power: m = q ^ E
    rw [hb, Nat.mul_one] at hab
    have hvq : ∀ p, OddPrime p → p ≠ q → v p (x + 1) = 0 := by
      intro p hp hpq
      apply v_eq_zero
      intro hd
      rw [← hab] at hd
      exact hpq (hp.1.eq_of_dvd hqp (hp.1.dvd_of_dvd_pow hd))
    have hcq : c q x = E - 1 := by
      apply c_eq hq hx _ (by omega) (by
        have := Nat.lt_pow_self (n := E - 1) hq1
        have := (Nat.pow_lt_pow_iff_right hq1).mpr (show E - 1 < E by omega)
        omega)
      intro i _
      constructor
      · intro h
        have : q ^ (i + 1) < q ^ E := by omega
        have := (Nat.pow_lt_pow_iff_right hq1).mp this; omega
      · intro h
        have := (Nat.pow_lt_pow_iff_right hq1).mpr (show i + 1 < E by omega)
        omega
    have hcp : ∀ p, OddPrime p → p ≠ q → c p x = 0 := by
      intro p hp hpq
      exact c_eq hp hx (fun i hi => by rw [hvq p hp hpq] at hi; omega)
        (by omega) (by omega)
    have hS : Sfac x = q ^ (E - 1) := by
      unfold Sfac
      rw [prodTo_congr (f' := fun p => if p = q then q ^ (E - 1) else 1)]
      · by_cases hqx : q < x + 1
        · rw [prodTo_single hqx (fun i _ hi => ite_eq_right hi), ite_eq_left rfl]
        · have hqeq : q = x + 1 := by
            have := Nat.le_of_dvd hm hqm; omega
          have hE1 : E = 1 := by
            rw [← hEdef, ← hqeq]
            have := v_pow_self hq1 1; rwa [Nat.pow_one] at this
          rw [prodTo_one (fun i hi => ite_eq_right (by omega)), hE1]; rfl
      · intro p _
        by_cases hpq : p = q
        · subst hpq; rw [ite_eq_left hq, ite_eq_left rfl, hcq]
        · rw [ite_eq_right hpq]
          split
          · rename_i hp; rw [hcp p hp hpq, Nat.pow_zero]
          · rfl
    -- gcd (oddLcm x) (q ^ E) = q ^ (E - 1)
    have hdiv : q ^ (E - 1) ∣ oddLcm x := by
      apply dvd_oddLcm (pow_odd hq.2 _)
      have := (Nat.pow_lt_pow_iff_right hq1).mpr (show E - 1 < E by omega)
      omega
    have hnot := not_pow_dvd_oddLcm hq hE hab
    obtain ⟨L', hL'⟩ := hdiv
    have hqL' : ¬ q ∣ L' := by
      intro h
      apply hnot
      rw [hL', show E = E - 1 + 1 by omega, Nat.pow_succ]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) h
    have hm' : x + 1 = q ^ (E - 1) * q := by
      rw [← hab, ← Nat.pow_succ]; congr 1; omega
    rw [hS, hL', hm', Nat.gcd_mul_left]
    have : Nat.gcd L' q = 1 := Nat.Coprime.symm (hqp.coprime_of_not_dvd hqL')
    rw [this, Nat.mul_one]
  · ---- not a prime power: m = a * b, coprime, both > 1
    have hb0 : 0 < (x + 1) / q ^ E := by
      apply Nat.pos_of_ne_zero; intro h; rw [h, Nat.mul_zero] at hab; omega
    have hqa : 1 < q ^ E := by
      have := Nat.pow_le_pow_right (n := q) (by omega) hE
      rw [Nat.pow_one] at this; omega
    have hcop : Nat.Coprime (q ^ E) ((x + 1) / q ^ E) := by
      apply Nat.Coprime.pow_left
      apply hqp.coprime_of_not_dvd
      intro h
      have hns := not_pow_succ_v_dvd hq1 (x + 1) hm
      rw [hEdef] at hns
      apply hns
      conv => rhs; rw [← hab]
      rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) h
    have hlt1 : q ^ E < x + 1 := by
      have := Nat.mul_le_mul_left (q ^ E) (show 2 ≤ (x + 1) / q ^ E by omega)
      omega
    have hlt2 : (x + 1) / q ^ E < x + 1 := by
      have := Nat.mul_le_mul_right ((x + 1) / q ^ E) (show 2 ≤ q ^ E by omega)
      omega
    have hmL : x + 1 ∣ oddLcm x := by
      conv => lhs; rw [← hab]
      apply hcop.mul_dvd_of_dvd_of_dvd
      · exact dvd_oddLcm (pow_odd hq.2 _) (by omega)
      · have hbd : (x + 1) / q ^ E ∣ x + 1 :=
          Nat.div_dvd_of_dvd (hEdef ▸ pow_v_dvd q (x + 1))
        exact dvd_oddLcm (odd_of_dvd_odd hx hbd) (by omega)
    -- m is not a prime power
    have hnpp : ∀ p j, Prime p → p ^ j ≠ x + 1 := by
      intro p j hp hpj
      have hqp' : q = p := hqp.eq_of_dvd hp (hqp.dvd_of_dvd_pow (hpj ▸ hqm))
      subst hqp'
      have : E = j := by
        rw [← hEdef, ← hpj, v_pow_self hq1]
      rw [← hpj, ← this, Nat.div_self (by omega)] at hb
      exact hb rfl
    have hc : ∀ p, OddPrime p → c p x = v p (x + 1) := by
      intro p hp
      have hp1 : 1 < p := by have := hp.1.1; omega
      apply c_eq hp hx _ (Nat.le_refl _) (by have := v_lt hp1 hm; omega)
      intro i hi
      constructor
      · intro _; exact hi
      · intro _
        have hd := (pow_dvd_iff_le_v hp1 hm).mpr hi
        have := Nat.le_of_dvd hm hd
        have := hnpp p (i + 1) hp.1
        omega
    have hS : Sfac x = x + 1 := by
      unfold Sfac
      rw [prodTo_congr (f' := fun p => if OddPrime p then p ^ v p (x + 1) else 1)]
      · rw [← prodTo_extend (n' := x + 2) (by omega)]
        · exact factorization (x + 2) (x + 1) hx (by omega)
        · intro k h1 h2
          have hk : k = x + 1 := by omega
          subst hk
          rw [ite_eq_right]
          intro hp
          have hqE : q ^ E ∣ x + 1 := by
            conv => rhs; rw [← hab]
            exact Nat.dvd_mul_right _ _
          rcases hp.1.eq_one_or_self hqE with h | h <;> omega
      · intro p _
        by_cases hp : OddPrime p
        · rw [ite_eq_left hp, ite_eq_left hp, hc p hp]
        · rw [ite_eq_right hp, ite_eq_right hp]
    rw [hS, Nat.gcd_eq_right hmL]

/-! ### The main theorem -/

/-- **`g(x) = lcm(odd numbers ≤ x) · ∏_{P odd prime} P ^ e_P(x)`**, with
    `e_P(x) = Σ_{i ≥ 1} max(Nᵢ − 1, 0)` and `Nᵢ` the number of odd multiples
    of `P ^ i` up to `x`. -/
theorem g_eq_oddLcm_mul_R : ∀ x, g x = oddLcm x * R x
  | 0 => by decide
  | x + 1 => by
    rw [g_succ, R_succ, g_eq_oddLcm_mul_R x]
    simp only [oddLcm]
    split
    · rename_i hx
      rw [Sfac_eq_gcd x hx]
      have := Nat.gcd_mul_lcm (oddLcm x) (x + 1)
      grind
    · rfl

/-- Examples: the ratio is 1 up to 8, then 3, 45, 945; at `x = 27` it is
    `3⁵ · 5² · 7 = 42525`, matching the jumps 3 · 15 · 21 · 5 · 9. -/
theorem ratio_examples :
    R 8 = 1 ∧ R 9 = 3 ∧ R 15 = 45 ∧ R 21 = 945 ∧ R 27 = 42525 ∧
    e 3 27 = 5 ∧ e 5 27 = 2 ∧ e 7 27 = 1 ∧ e 11 27 = 0 ∧
    oddLcm 9 = 315 ∧ g 27 = oddLcm 27 * 42525 := by
  decide +kernel

/-! ## §13, Theorem 6: the jump rule, how g(x) / lcm changes at x

`R(x) = g(x) / lcm` changes only at odd composite numbers `m`:
by `× Pᴱ⁻¹` when `m = Pᴱ` is a prime power (`E ≥ 2`), and by `× m` when `m`
is not a prime power. At even numbers and at primes it stays the same. -/

/-- At a prime power `m = qᴱ`: `gcd(L, m) = qᴱ⁻¹`, so the lcm gains only `q`. -/
theorem gcd_oddLcm_prime_pow {q E x : Nat} (hq : OddPrime q) (hE : 1 ≤ E)
    (hm : q ^ E = x + 1) : Nat.gcd (oddLcm x) (x + 1) = q ^ (E - 1) := by
  have hq1 : 1 < q := by have := hq.1.1; omega
  have hdiv : q ^ (E - 1) ∣ oddLcm x := by
    apply dvd_oddLcm (pow_odd hq.2 _)
    have := (Nat.pow_lt_pow_iff_right hq1).mpr (show E - 1 < E by omega)
    omega
  have hnot := not_pow_dvd_oddLcm hq hE hm
  obtain ⟨L', hL'⟩ := hdiv
  have hpe : q ^ (E - 1) * q = q ^ E := by
    rw [← Nat.pow_succ]; congr 1; omega
  have hqL' : ¬ q ∣ L' := by
    intro h
    apply hnot
    rw [hL', ← hpe]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) h
  rw [hL', ← hm, ← hpe, Nat.gcd_mul_left]
  have : Nat.gcd L' q = 1 := Nat.Coprime.symm (hq.1.coprime_of_not_dvd hqL')
  rw [this, Nat.mul_one]

/-- An odd `m > 1` that is not a prime power divides `L = oddLcm (m − 1)`. -/
theorem dvd_oddLcm_of_not_prime_pow {x : Nat} (hx : (x + 1) % 2 = 1) (hx0 : 0 < x)
    (hnpp : ∀ p j, Prime p → p ^ j ≠ x + 1) : x + 1 ∣ oddLcm x := by
  have hm : 0 < x + 1 := by omega
  obtain ⟨q, hqp, hqm⟩ := exists_prime_dvd (x + 1) (by omega)
  have hq : OddPrime q := ⟨hqp, odd_of_dvd_odd hx hqm⟩
  have hq1 : 1 < q := by have := hqp.1; omega
  obtain ⟨E, hEdef⟩ : ∃ E, v q (x + 1) = E := ⟨_, rfl⟩
  have hE : 1 ≤ E := hEdef ▸ (pow_dvd_iff_le_v hq1 hm).mp (by rwa [Nat.pow_one])
  have hab := Nat.mul_div_cancel' (pow_v_dvd q (x + 1))
  rw [hEdef] at hab
  have hb : (x + 1) / q ^ E ≠ 1 := by
    intro hb; rw [hb, Nat.mul_one] at hab; exact hnpp q E hqp hab
  have hb0 : 0 < (x + 1) / q ^ E := by
    apply Nat.pos_of_ne_zero; intro h; rw [h, Nat.mul_zero] at hab; omega
  have hqa : 1 < q ^ E := by
    have := Nat.pow_le_pow_right (n := q) (by omega) hE
    rw [Nat.pow_one] at this; omega
  have hcop : Nat.Coprime (q ^ E) ((x + 1) / q ^ E) := by
    apply Nat.Coprime.pow_left
    apply hqp.coprime_of_not_dvd
    intro h
    have hns := not_pow_succ_v_dvd hq1 (x + 1) hm
    rw [hEdef] at hns
    apply hns
    conv => rhs; rw [← hab]
    rw [Nat.pow_succ]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) h
  have hlt1 : q ^ E < x + 1 := by
    have := Nat.mul_le_mul_left (q ^ E) (show 2 ≤ (x + 1) / q ^ E by omega)
    omega
  have hlt2 : (x + 1) / q ^ E < x + 1 := by
    have := Nat.mul_le_mul_right ((x + 1) / q ^ E) (show 2 ≤ q ^ E by omega)
    omega
  conv => lhs; rw [← hab]
  apply hcop.mul_dvd_of_dvd_of_dvd
  · exact dvd_oddLcm (pow_odd hq.2 _) (by omega)
  · have hbd : (x + 1) / q ^ E ∣ x + 1 :=
      Nat.div_dvd_of_dvd (hEdef ▸ pow_v_dvd q (x + 1))
    exact dvd_oddLcm (odd_of_dvd_odd hx hbd) (by omega)

/-- Even step: no change. -/
theorem R_jump_even {x : Nat} (hx : (x + 1) % 2 = 0) : R (x + 1) = R x := by
  rw [R_succ, ite_eq_right (by omega)]

/-- Prime-power step `m = qᴱ`: the ratio is multiplied by `qᴱ⁻¹`
    (by `1` at a prime, `E = 1`; e.g. `× 3` at 9, `× 5` at 25, `× 9` at 27). -/
theorem R_jump_prime_pow {q E x : Nat} (hq : OddPrime q) (hE : 1 ≤ E)
    (hm : q ^ E = x + 1) : R (x + 1) = R x * q ^ (E - 1) := by
  have hx : (x + 1) % 2 = 1 := hm ▸ pow_odd hq.2 E
  rw [R_succ, ite_eq_left hx, Sfac_eq_gcd x hx, gcd_oddLcm_prime_pow hq hE hm]

/-- Prime step: no change. -/
theorem R_jump_prime {x : Nat} (hp : OddPrime (x + 1)) : R (x + 1) = R x := by
  have := R_jump_prime_pow hp (Nat.le_refl 1) (Nat.pow_one _)
  rwa [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at this

/-- Step at an odd `m > 1` that is not a prime power: the ratio is
    multiplied by `m` itself (e.g. `× 15` at 15, `× 21` at 21). -/
theorem R_jump_not_prime_pow {x : Nat} (hx : (x + 1) % 2 = 1) (hx0 : 0 < x)
    (hnpp : ∀ p j, Prime p → p ^ j ≠ x + 1) : R (x + 1) = R x * (x + 1) := by
  rw [R_succ, ite_eq_left hx, Sfac_eq_gcd x hx,
    Nat.gcd_eq_right (dvd_oddLcm_of_not_prime_pow hx hx0 hnpp)]

theorem prodTo_pos {f : Nat → Nat} :
    ∀ {n}, (∀ i, i < n → 0 < f i) → 0 < prodTo f n
  | 0, _ => Nat.one_pos
  | n + 1, h =>
    Nat.mul_pos (prodTo_pos fun i hi => h i (by omega)) (h n (by omega))

theorem R_pos (x : Nat) : 0 < R x := by
  apply prodTo_pos
  intro p _
  split
  · rename_i hp; exact Nat.pow_pos (by have := hp.1.1; omega)
  · decide

/-- **The ratio jumps exactly at the odd composite numbers**: `R(m) ≠ R(m − 1)`
    if and only if `m` is odd, `m > 1` and `m` is not prime — exactly the
    numbers crossed out by the sieve of Eratosthenes on the odd numbers. -/
theorem R_jump_iff (x : Nat) :
    R (x + 1) ≠ R x ↔ ((x + 1) % 2 = 1 ∧ 1 < x + 1 ∧ ¬ Prime (x + 1)) := by
  have hR := R_pos x
  by_cases hx : (x + 1) % 2 = 1
  · rcases Nat.eq_zero_or_pos x with h0 | hx0
    · subst h0; constructor
      · intro h; exact absurd (by decide) h
      · intro h; omega
    have hm : 0 < x + 1 := by omega
    obtain ⟨q, hqp, hqm⟩ := exists_prime_dvd (x + 1) (by omega)
    have hq : OddPrime q := ⟨hqp, odd_of_dvd_odd hx hqm⟩
    have hq1 : 1 < q := by have := hqp.1; omega
    by_cases hpp : ∃ E, q ^ E = x + 1
    · obtain ⟨E, hE⟩ := hpp
      have hE1 : 1 ≤ E := by
        apply Nat.pos_of_ne_zero; rintro rfl; rw [Nat.pow_zero] at hE; omega
      rw [R_jump_prime_pow hq hE1 hE]
      have hprime : Prime (x + 1) ↔ E = 1 := by
        constructor
        · intro hp
          rcases hp.eq_one_or_self hqm with h | h
          · omega
          · rw [← h] at hE
            have h1 := v_pow_self hq1 E
            have h2 := v_pow_self hq1 1
            rw [Nat.pow_one] at h2; rw [hE] at h1; omega
        · intro h; subst h; rw [Nat.pow_one] at hE; rw [← hE]; exact hqp
      have hpow : q ^ (E - 1) = 1 ↔ E = 1 := by
        constructor
        · intro h
          apply Classical.byContradiction
          intro hne
          have := Nat.pow_le_pow_right (n := q) (by omega)
            (show 1 ≤ E - 1 by omega)
          rw [Nat.pow_one] at this; omega
        · intro h; subst h; rfl
      constructor
      · intro h
        refine ⟨hx, by omega, fun hp => h ?_⟩
        rw [(hpow.mpr (hprime.mp hp)), Nat.mul_one]
      · rintro ⟨_, _, hnp⟩ h
        have h1 : q ^ (E - 1) = 1 := by
          have := Nat.eq_of_mul_eq_mul_left hR (h.trans (Nat.mul_one _).symm)
          exact this
        exact hnp (hprime.mpr (hpow.mp h1))
    · have hnpp : ∀ p j, Prime p → p ^ j ≠ x + 1 := by
        intro p j hp hpj
        have : q = p := hqp.eq_of_dvd hp (hqp.dvd_of_dvd_pow (hpj ▸ hqm))
        subst this; exact hpp ⟨j, hpj⟩
      rw [R_jump_not_prime_pow hx hx0 hnpp]
      have hnp : ¬ Prime (x + 1) := fun hp => hnpp (x + 1) 1 hp (Nat.pow_one _)
      constructor
      · intro _; exact ⟨hx, by omega, hnp⟩
      · intro _ h
        have := Nat.eq_of_mul_eq_mul_left hR (h.trans (Nat.mul_one _).symm)
        omega
  · rw [R_jump_even (by omega)]
    constructor
    · intro h; exact absurd rfl h
    · rintro ⟨h, _⟩; exact absurd h hx

/-- The jumps from 9 to 27: `× 3` at 9, `× 15` at 15, `× 21` at 21, `× 5` at 25,
    `× 9` at 27, and no change at the primes 11, 13, 17, 19, 23. -/
theorem jump_examples :
    R 9 = R 8 * 3 ∧ R 15 = R 14 * 15 ∧ R 21 = R 20 * 21 ∧
    R 25 = R 24 * 5 ∧ R 27 = R 26 * 9 ∧
    R 11 = R 10 ∧ R 13 = R 12 ∧ R 17 = R 16 ∧ R 19 = R 18 ∧ R 23 = R 22 := by
  decide +kernel

/-! ### Where each prime enters the ratio

A new odd prime `P` enters the lcm at `x = P`, so the ratio is unchanged there
(`R_jump_prime`). It first divides the ratio at `x = 3P`, its first odd composite
multiple, where the ratio jumps; and every jump that brings a new prime into the
ratio is of this form. The other jumps (at 25, 27, 35, 45, 49, ...) only raise
the powers of primes already present. -/

theorem le_sumTo {f : Nat → Nat} : ∀ {n i}, i < n → f i ≤ sumTo f n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    simp only [sumTo]
    by_cases hi : i < n
    · exact Nat.le_trans (le_sumTo hi) (Nat.le_add_right _ _)
    · have : i = n := by omega
      subst this; exact Nat.le_add_left _ _

/-- `e P x ≥ 1` once `x ≥ 3P`: the odd multiple `3P` lies beyond `P`. -/
theorem e_pos {p x : Nat} (hp : 1 < p) (h : 3 * p ≤ x) : 0 < e p x := by
  unfold e
  have h0 : 0 < N p (0 + 1) x - 1 := by
    unfold N
    have : 3 ≤ x / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [Nat.zero_add, Nat.pow_one]; omega
  exact Nat.lt_of_lt_of_le h0
    (le_sumTo (f := fun i => N p (i + 1) x - 1) (i := 0) (by omega))

/-- Every prime factor of `R x` is odd. -/
theorem prime_dvd_R {q x : Nat} (hq : Prime q) (h : q ∣ R x) :
    OddPrime q ∧ 0 < e q x := by
  unfold R at h
  obtain ⟨p, _, hp⟩ := hq.dvd_prodTo h
  split at hp
  · rename_i hpo
    have hep : 0 < e p x := by
      apply Nat.pos_of_ne_zero
      intro h0; rw [h0, Nat.pow_zero] at hp
      have := Nat.eq_one_of_dvd_one hp; have := hq.1; omega
    have : q = p := hq.eq_of_dvd hpo.1 (hq.dvd_of_dvd_pow hp)
    subst this
    exact ⟨hpo, hep⟩
  · have := Nat.eq_one_of_dvd_one hp; have := hq.1; omega

/-- **Where a prime enters the ratio**: an odd prime `P` divides `R x` exactly
    when `x ≥ 3P`. -/
theorem prime_dvd_R_iff {P x : Nat} (hP : OddPrime P) : P ∣ R x ↔ 3 * P ≤ x := by
  have hP1 : 1 < P := by have := hP.1.1; omega
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have := (prime_dvd_R hP.1 h).2
    rw [e_eq_zero hP1 hlt] at this
    omega
  · intro h
    have hd : P ∣ (if OddPrime P then P ^ e P x else 1) := by
      rw [ite_eq_left hP]
      have := Nat.pow_dvd_pow P (e_pos hP1 h)
      rwa [Nat.pow_one] at this
    unfold R
    exact Nat.dvd_trans hd
      (dvd_prodTo (f := fun p => if OddPrime p then p ^ e p x else 1) (by omega))

/-- An odd prime `P` does not divide the ratio at `P`, nor anywhere before
    `3P`; it first divides it at `3P`, an odd composite, where the ratio jumps. -/
theorem prime_enters_R {P : Nat} (hP : OddPrime P) :
    ¬ P ∣ R P ∧ ¬ P ∣ R (3 * P - 1) ∧ P ∣ R (3 * P) ∧ R (3 * P) ≠ R (3 * P - 1) := by
  have hP1 : 1 < P := by have := hP.1.1; omega
  have hin := (prime_dvd_R_iff hP).mpr (Nat.le_refl (3 * P))
  refine ⟨fun h => ?_, fun h => ?_, hin, fun heq => ?_⟩
  · have := (prime_dvd_R_iff hP).mp h; omega
  · have := (prime_dvd_R_iff hP).mp h; omega
  · rw [heq] at hin
    have := (prime_dvd_R_iff hP).mp hin; omega

/-- **New primes enter the ratio only at `3P`**: if a prime `q` divides
    `R (x + 1)` but not `R x`, then `q` is odd and `x + 1 = 3q`. -/
theorem R_new_prime {q x : Nat} (hq : Prime q) (h1 : q ∣ R (x + 1)) (h0 : ¬ q ∣ R x) :
    q % 2 = 1 ∧ x + 1 = 3 * q := by
  have hqo := (prime_dvd_R hq h1).1
  have hle := (prime_dvd_R_iff hqo).mp h1
  have hlt : ¬ 3 * q ≤ x := fun h => h0 ((prime_dvd_R_iff hqo).mpr h)
  exact ⟨hqo.2, by omega⟩

/-- **Theorem 7 (where a prime enters the ratio)**, as stated in Appendix D of
    the paper. An odd prime `P` divides `R x` exactly when `x ≥ 3P`; so it divides
    neither `R P` nor `R (3P - 1)`, it divides `R (3P)`, and `R` changes at `3P`.
    Conversely, a prime `q` that divides `R m` but not `R (m - 1)` is odd, and
    `m = 3q` (stated with `m = x + 1`). -/
theorem prime_enters_ratio :
    (∀ P x, OddPrime P → (P ∣ R x ↔ 3 * P ≤ x)) ∧
    (∀ P, OddPrime P →
      ¬ P ∣ R P ∧ ¬ P ∣ R (3 * P - 1) ∧ P ∣ R (3 * P) ∧ R (3 * P) ≠ R (3 * P - 1)) ∧
    (∀ q x, Prime q → q ∣ R (x + 1) → ¬ q ∣ R x → q % 2 = 1 ∧ x + 1 = 3 * q) :=
  ⟨fun _ _ hP => prime_dvd_R_iff hP, fun _ hP => prime_enters_R hP,
   fun _ _ hq h1 h0 => R_new_prime hq h1 h0⟩

/-! ### The prime staircase of the ratio

`oddPrimeCount n` counts the odd primes up to `n`: the staircase that steps up
by one at each odd prime (3 ↦ 1, 5 ↦ 2, 7 ↦ 3, ..., 97 ↦ 24). The number of
distinct primes dividing `R x` is the same staircase read at `x / 3`: it steps
up at `9, 15, 21, 33, ...`, three times each odd prime. -/

/-- The number of odd primes `p ≤ n`. -/
def oddPrimeCount (n : Nat) : Nat := sumTo (fun p => if OddPrime p then 1 else 0) (n + 1)

/-- The number of distinct primes dividing `R x` (all of them are `≤ x`). -/
def primeCountR (x : Nat) : Nat := sumTo (fun p => if Prime p ∧ p ∣ R x then 1 else 0) (x + 1)

/-- A sum is unchanged by extending its range over terms that are `0`. -/
theorem sumTo_extend_zero {f : Nat → Nat} {m : Nat} :
    ∀ n, m ≤ n → (∀ i, m ≤ i → i < n → f i = 0) → sumTo f n = sumTo f m
  | 0, h, _ => by rw [show m = 0 by omega]
  | n + 1, h, hz => by
    by_cases hm : m = n + 1
    · rw [hm]
    · simp only [sumTo]
      rw [sumTo_extend_zero n (by omega) (fun i h1 h2 => hz i h1 (by omega)),
        hz n (by omega) (by omega), Nat.add_zero]

/-- **Theorem 8 (the prime staircase of the ratio)**, as stated in Appendix D of
    the paper: `R x` has exactly as many distinct prime factors as there are odd
    primes up to `x / 3`. -/
theorem primeCountR_eq (x : Nat) : primeCountR x = oddPrimeCount (x / 3) := by
  unfold primeCountR oddPrimeCount
  have hiff : ∀ p, (Prime p ∧ p ∣ R x) ↔ (OddPrime p ∧ 3 * p ≤ x) := fun p =>
    ⟨fun ⟨hp, hd⟩ => ⟨(prime_dvd_R hp hd).1, (prime_dvd_R_iff (prime_dvd_R hp hd).1).mp hd⟩,
     fun ⟨hp, hle⟩ => ⟨hp.1, (prime_dvd_R_iff hp).mpr hle⟩⟩
  rw [sumTo_congr (f' := fun p => if OddPrime p ∧ 3 * p ≤ x then 1 else 0)
      (fun p _ => by simp only [hiff p]),
    sumTo_extend_zero (m := x / 3 + 1) (x + 1) (by omega)
      (fun i h1 _ => by rw [ite_eq_right (fun h => by omega)])]
  exact sumTo_congr fun p hp => by
    by_cases ho : OddPrime p
    · rw [ite_eq_left ⟨ho, by omega⟩, ite_eq_left ho]
    · rw [ite_eq_right (fun h => ho h.1), ite_eq_right ho]

/-- The staircase up to 100: 24 odd primes up to 97, and 10 distinct primes in
    `R 100` (the odd primes up to 33). -/
theorem staircase_examples :
    oddPrimeCount 97 = 24 ∧ oddPrimeCount 33 = 10 ∧
    oddPrimeCount 2 = 0 ∧ oddPrimeCount 3 = 1 ∧ oddPrimeCount 5 = 2 := by
  decide +kernel

/-! ### Higher staircases: `5P`, `7P`, …

Each odd multiple of `P` after the first adds one factor `P` to the ratio, as
long as `x < 3P²`: the exponent of `P` in `R x` is then the number of odd
multiples of `P` up to `x`, minus one. So `P ^ j` divides `R x` exactly when
`x ≥ (2j + 1)P`, provided `2j + 1 ≤ 3P`. For `j = 2, 3, 4` this holds for every
odd prime, giving staircases that step at `5P`, `7P` and `9P`. Even multiples of
`P` change nothing (Theorem 6). -/

/-- The exponent of `P` in `R x` is exactly `e P x`: `P ^ j ∣ R x ↔ j ≤ e P x`. -/
theorem pow_dvd_R_iff_le_e {P x j : Nat} (hP : OddPrime P) : P ^ j ∣ R x ↔ j ≤ e P x := by
  have hP1 : 1 < P := by have := hP.1.1; omega
  by_cases hPx : x < P
  · rw [e_eq_zero hP1 (by omega)]
    constructor
    · intro h
      apply Nat.le_of_not_lt
      intro hj
      have h1 : P ∣ R x := Nat.dvd_trans (by
        have := Nat.pow_dvd_pow P (show 1 ≤ j by omega); rwa [Nat.pow_one] at this) h
      have := (prime_dvd_R_iff hP).mp h1
      omega
    · intro h; rw [show j = 0 by omega, Nat.pow_zero]; exact Nat.one_dvd _
  have hsplit : R x = P ^ e P x *
      prodTo (fun p => if p = P then 1 else if OddPrime p then p ^ e p x else 1) (x + 1) := by
    have h1 : prodTo (fun p => if p = P then P ^ e P x else 1) (x + 1) = P ^ e P x := by
      rw [prodTo_single (q := P) (by omega) (fun i _ hi => by simp [hi])]
      simp
    unfold R
    rw [← h1, ← prodTo_mul]
    apply prodTo_congr
    intro i _
    by_cases hi : i = P
    · subst hi; simp [hP]
    · simp [hi]
  have hnd : ¬ P ∣ prodTo (fun p => if p = P then 1 else if OddPrime p then p ^ e p x else 1)
      (x + 1) := by
    intro h
    obtain ⟨i, _, hd⟩ := hP.1.dvd_prodTo h
    by_cases hiP : i = P
    · rw [ite_eq_left hiP] at hd
      have := Nat.eq_one_of_dvd_one hd; omega
    · rw [ite_eq_right hiP] at hd
      split at hd
      · rename_i hio
        exact hiP (hP.1.eq_of_dvd hio.1 (hP.1.dvd_of_dvd_pow hd)).symm
      · have := Nat.eq_one_of_dvd_one hd; omega
  rw [hsplit]
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have h2 : P ^ e P x * P ∣ P ^ e P x * prodTo (fun p => if p = P then 1 else
        if OddPrime p then p ^ e p x else 1) (x + 1) := by
      rw [← Nat.pow_succ]; exact Nat.dvd_trans (Nat.pow_dvd_pow P hlt) h
    exact hnd (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) h2)
  · intro h
    exact Nat.dvd_trans (Nat.pow_dvd_pow P h) (Nat.dvd_mul_right _ _)

/-- Below `3P²` only the odd multiples of `P` itself count:
    `e P x = N P 1 x - 1`. -/
theorem e_eq_first {p x : Nat} (hp : 1 < p) (hx : 1 ≤ x) (h : x < 3 * (p * p)) :
    e p x = N p 1 x - 1 := by
  unfold e
  rw [sumTo_extend_zero (m := 1) x hx (fun i h1 _ => by
    unfold N
    have hpow : p * p ≤ p ^ (i + 1) := by
      have := Nat.pow_le_pow_right (n := p) (by omega) (show 2 ≤ i + 1 by omega)
      rwa [Nat.pow_two] at this
    have h1 : x / p ^ (i + 1) ≤ x / (p * p) := Nat.div_le_div_left hpow (Nat.mul_pos (by omega) (by omega))
    have h2 : x / (p * p) < 3 := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by omega) (by omega))).mpr (by omega)
    omega)]
  simp [sumTo]

/-- The first term of `e`: `e p x ≥ N p 1 x - 1` for `x ≥ 1`. -/
theorem first_le_e {p x : Nat} (hx : 1 ≤ x) : N p 1 x - 1 ≤ e p x :=
  le_sumTo (f := fun i => N p (i + 1) x - 1) (i := 0) (by omega)

/-- **Higher staircases**: for an odd prime `P` and `1 ≤ j` with `2j + 1 ≤ 3P`,
    `P ^ j` divides `R x` exactly when `x ≥ (2j + 1)P`. For `j = 1` this is
    Theorem 7. -/
theorem pow_dvd_R_iff {P x j : Nat} (hP : OddPrime P) (hj1 : 1 ≤ j) (hj : 2 * j + 1 ≤ 3 * P) :
    P ^ j ∣ R x ↔ (2 * j + 1) * P ≤ x := by
  have hP1 : 1 < P := by have := hP.1.1; omega
  have hP0 : 0 < P := by omega
  have hb : (2 * j + 1) * P ≤ 3 * (P * P) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right P hj
  rw [pow_dvd_R_iff_le_e hP]
  constructor
  · intro h
    by_cases hx : x < 3 * (P * P)
    · have hx1 : 1 ≤ x := by
        apply Nat.le_of_not_lt; intro h0
        rw [show x = 0 by omega] at h; unfold e at h; simp [sumTo] at h; omega
      rw [e_eq_first hP1 hx1 hx] at h
      unfold N at h
      rw [Nat.pow_one] at h
      have : 2 * j + 1 ≤ x / P := by omega
      exact (Nat.le_div_iff_mul_le hP0).mp this
    · omega
  · intro h
    have hx1 : 1 ≤ x := by
      have : P ≤ (2 * j + 1) * P := Nat.le_mul_of_pos_left P (by omega)
      omega
    have hd : 2 * j + 1 ≤ x / P := (Nat.le_div_iff_mul_le hP0).mpr h
    have := first_le_e (p := P) hx1
    unfold N at this
    rw [Nat.pow_one] at this
    omega

/-- `P²` first divides the ratio at `5P`. -/
theorem sq_dvd_R_iff {P x : Nat} (hP : OddPrime P) : P ^ 2 ∣ R x ↔ 5 * P ≤ x := by
  have := hP.1.1
  exact pow_dvd_R_iff hP (by omega) (by omega)

/-- `P³` first divides the ratio at `7P`. -/
theorem cube_dvd_R_iff {P x : Nat} (hP : OddPrime P) : P ^ 3 ∣ R x ↔ 7 * P ≤ x := by
  have := hP.1.1; have := hP.2
  exact pow_dvd_R_iff hP (by omega) (by omega)

/-- The number of primes `p` with `p ^ j ∣ R x` (all of them are `≤ x`). -/
def primeCountRPow (j x : Nat) : Nat :=
  sumTo (fun p => if Prime p ∧ p ^ j ∣ R x then 1 else 0) (x + 1)

/-- **The staircase at `(2j + 1)P`**: for `1 ≤ j ≤ 4`, the number of primes `p`
    with `p ^ j ∣ R x` is the number of odd primes up to `x / (2j + 1)`. For
    `j = 1` this is Theorem 8; `j = 2` steps at `5P`, `j = 3` at `7P`. -/
theorem primeCountRPow_eq {j : Nat} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) (x : Nat) :
    primeCountRPow j x = oddPrimeCount (x / (2 * j + 1)) := by
  unfold primeCountRPow oddPrimeCount
  have hk : 0 < 2 * j + 1 := by omega
  have hiff : ∀ p, (Prime p ∧ p ^ j ∣ R x) ↔ (OddPrime p ∧ (2 * j + 1) * p ≤ x) := by
    intro p
    constructor
    · rintro ⟨hp, hd⟩
      have hdvd : p ∣ R x := Nat.dvd_trans (by
        have := Nat.pow_dvd_pow p hj1; rwa [Nat.pow_one] at this) hd
      have ho := (prime_dvd_R hp hdvd).1
      have := ho.1.1; have := ho.2
      exact ⟨ho, (pow_dvd_R_iff ho hj1 (by omega)).mp hd⟩
    · rintro ⟨ho, hle⟩
      have := ho.1.1; have := ho.2
      exact ⟨ho.1, (pow_dvd_R_iff ho hj1 (by omega)).mpr hle⟩
  have hle : x / (2 * j + 1) + 1 ≤ x + 1 := by have := Nat.div_le_self x (2 * j + 1); omega
  have hcut : ∀ p, (2 * j + 1) * p ≤ x ↔ p ≤ x / (2 * j + 1) := fun p => by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hk).symm
  rw [sumTo_congr (f' := fun p => if OddPrime p ∧ (2 * j + 1) * p ≤ x then 1 else 0)
      (fun p _ => by simp only [hiff p]),
    sumTo_extend_zero (m := x / (2 * j + 1) + 1) (x + 1) hle
      (fun i h1 _ => by rw [ite_eq_right (fun h => by have := (hcut i).mp h.2; omega)])]
  exact sumTo_congr fun p hp => by
    by_cases ho : OddPrime p
    · rw [ite_eq_left ⟨ho, (hcut p).mpr (by omega)⟩, ite_eq_left ho]
    · rw [ite_eq_right (fun h => ho h.1), ite_eq_right ho]

/-- The `5P` staircase: `π_odd(⌊x/5⌋)` primes have their square in `R x`. -/
theorem staircase5_eq (x : Nat) : primeCountRPow 2 x = oddPrimeCount (x / 5) :=
  primeCountRPow_eq (by omega) (by omega) x

/-- The `7P` staircase: `π_odd(⌊x/7⌋)` primes have their cube in `R x`. -/
theorem staircase7_eq (x : Nat) : primeCountRPow 3 x = oddPrimeCount (x / 7) :=
  primeCountRPow_eq (by omega) (by omega) x

/-- Examples: `3²` first divides the ratio at `15 = 5·3` and `3³` at `21 = 7·3`
    (`R 14 = 3`, `R 15 = 45`, `R 20 = 45`, `R 21 = 945`); up to 100 the three
    staircases stand at 10, 7 and 5. -/
theorem higher_staircase_examples :
    R 14 = 3 ∧ R 15 = 45 ∧ R 20 = 45 ∧ R 21 = 945 ∧
    oddPrimeCount (100 / 3) = 10 ∧ oddPrimeCount (100 / 5) = 7 ∧
    oddPrimeCount (100 / 7) = 5 := by
  decide +kernel

/-! ### How long each power stays (Corollary D1 of Appendix D)

Between two consecutive odd multiples `(2j + 1)P` and `(2j + 3)P` the exponent
of `P` in `R x` stands still at `j`. That stretch holds `2P` numbers, `P` of
them odd, so each power of `P` lasts exactly `P` odd steps. -/

/-- **Corollary D1 (how long each power stays)**: for an odd prime `P` and
    `1 ≤ j` with `2j + 3 ≤ 3P`, the exponent of `P` in `R x` is exactly `j`
    when `(2j + 1)P ≤ x < (2j + 3)P`. -/
theorem e_eq_of_plateau {P x j : Nat} (hP : OddPrime P) (hj1 : 1 ≤ j)
    (hj : 2 * j + 3 ≤ 3 * P) (h1 : (2 * j + 1) * P ≤ x) (h2 : x < (2 * j + 3) * P) :
    e P x = j := by
  have hlo : j ≤ e P x :=
    (pow_dvd_R_iff_le_e hP).mp ((pow_dvd_R_iff hP hj1 (by omega)).mpr h1)
  have hhi : ¬ j + 1 ≤ e P x := by
    intro hc
    have h3 := (pow_dvd_R_iff (j := j + 1) hP (by omega) (by omega)).mp
      ((pow_dvd_R_iff_le_e hP).mpr hc)
    rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega] at h3
    omega
  omega

/-- Corollary D1 counted in odd numbers: at each of the `P` odd numbers
    `(2j + 1)P + 2k` with `k < P`, the exponent of `P` in `R` is `j`. -/
theorem e_plateau_odd {P j k : Nat} (hP : OddPrime P) (hj1 : 1 ≤ j)
    (hj : 2 * j + 3 ≤ 3 * P) (hk : k < P) :
    e P ((2 * j + 1) * P + 2 * k) = j := by
  have hsplit : (2 * j + 3) * P = (2 * j + 1) * P + 2 * P := by
    rw [show 2 * j + 3 = (2 * j + 1) + 2 by omega, Nat.add_mul]
  apply e_eq_of_plateau hP hj1 hj (Nat.le_add_right _ _)
  rw [hsplit]
  omega

/-- Examples: `5` keeps the power 1 at the five odd numbers 15 to 23 and has
    power 2 at 25; `7` keeps the power 1 from 21 to 33 and has power 2 at 35. -/
theorem e_plateau_examples :
    e 5 15 = 1 ∧ e 5 17 = 1 ∧ e 5 19 = 1 ∧ e 5 21 = 1 ∧ e 5 23 = 1 ∧ e 5 25 = 2 ∧
    e 7 21 = 1 ∧ e 7 33 = 1 ∧ e 7 35 = 2 ∧ e 3 9 = 1 ∧ e 3 13 = 1 ∧ e 3 15 = 2 := by
  decide +kernel


/-! ### The vertical gap: primes waiting to enter the ratio

Read the two staircases at the same `x`. The black one stands at
`oddPrimeCount x`, the blue one at `primeCountR x = oddPrimeCount (x / 3)`.
The gap between them counts the odd primes in `(x / 3, x]`: primes that have
already entered the lcm but not yet the ratio. The next prime to enter is the
smallest odd prime above `x / 3`, and it enters at three times itself. -/

/-- The number of odd primes `p` with `x / 3 < p ≤ x`: the primes waiting to
    enter the ratio. -/
def waitingCount (x : Nat) : Nat :=
  sumTo (fun p => if OddPrime p ∧ x / 3 < p then 1 else 0) (x + 1)

/-- **Theorem 9, first part (the vertical gap)**, as stated in Appendix D of the
    paper: the odd primes up to `x` split into those in the ratio and those
    still waiting. -/
theorem oddPrimeCount_eq_primeCountR_add_waiting (x : Nat) :
    oddPrimeCount x = primeCountR x + waitingCount x := by
  rw [primeCountR_eq]
  unfold oddPrimeCount waitingCount
  have h1 : sumTo (fun p => if OddPrime p then 1 else 0) (x + 1) =
      sumTo (fun p => (if OddPrime p ∧ p ≤ x / 3 then 1 else 0) +
        (if OddPrime p ∧ x / 3 < p then 1 else 0)) (x + 1) :=
    sumTo_congr fun p _ => by
      by_cases ho : OddPrime p
      · by_cases hp : p ≤ x / 3
        · have hn : ¬ x / 3 < p := by omega
          simp [ho, hp, hn]
        · have hn : x / 3 < p := by omega
          simp [ho, hp, hn]
      · simp [ho]
  have h2 : sumTo (fun p => if OddPrime p ∧ p ≤ x / 3 then 1 else 0) (x + 1) =
      sumTo (fun p => if OddPrime p then 1 else 0) (x / 3 + 1) := by
    rw [sumTo_extend_zero (m := x / 3 + 1) (x + 1) (by omega)
      (fun i h1 _ => by rw [ite_eq_right (fun h => by omega)])]
    exact sumTo_congr fun p hp => by
      by_cases ho : OddPrime p
      · rw [ite_eq_left ⟨ho, by omega⟩, ite_eq_left ho]
      · rw [ite_eq_right (fun h => ho h.1), ite_eq_right ho]
  rw [h1, sumTo_add, h2]

/-- **Theorem 9, second part (the next prime to enter the ratio).** Let `Q` be
    the smallest odd prime above `x / 3`. Then no new prime enters the ratio
    from `x` up to `3Q - 1`, and at `3Q` exactly one does: `Q` itself. -/
theorem next_prime_enters {x Q : Nat} (hQ : OddPrime Q) (hgt : x / 3 < Q)
    (hmin : ∀ p, OddPrime p → p < Q → p ≤ x / 3) :
    (∀ y, x ≤ y → y < 3 * Q → primeCountR y = primeCountR x) ∧
    primeCountR (3 * Q) = primeCountR x + 1 ∧ ¬ Q ∣ R x ∧ Q ∣ R (3 * Q) := by
  have flat : ∀ n, x / 3 ≤ n → n < Q → oddPrimeCount n = oddPrimeCount (x / 3) :=
    fun n h1 h2 => by
      unfold oddPrimeCount
      exact sumTo_extend_zero (m := x / 3 + 1) (n + 1) (by omega)
        (fun i h1 h2' => ite_eq_right (fun ho => by have := hmin i ho (by omega); omega))
  refine ⟨fun y h1 h2 => ?_, ?_, fun h => ?_, (prime_dvd_R_iff hQ).mpr (Nat.le_refl _)⟩
  · rw [primeCountR_eq, primeCountR_eq]
    exact flat (y / 3) (Nat.div_le_div_right h1) (by omega)
  · rw [primeCountR_eq, primeCountR_eq, show 3 * Q / 3 = Q by omega]
    unfold oddPrimeCount
    show sumTo _ Q + (if OddPrime Q then 1 else 0) = _
    rw [ite_eq_left hQ,
      sumTo_extend_zero (m := x / 3 + 1) Q (by omega)
        (fun i h1 h2 => ite_eq_right (fun ho => by have := hmin i ho h2; omega))]
  · have := (prime_dvd_R_iff hQ).mp h; omega

set_option maxRecDepth 20000 in
/-- **A prime is always waiting**, checked for `3 ≤ x < 10000`: there is an odd
    prime in `(x / 3, x]`, so the blue staircase is strictly below the black
    one. For every `x` this follows from Bertrand's postulate; see
    `exists_waiting_prime` in `bridge/MathlibBridge.lean`. -/
theorem waiting_prime_check :
    ∀ x, x < 10000 → 3 ≤ x → ∃ p, p < x + 1 ∧ x / 3 < p ∧ OddPrime p := by
  intro x h2 h1
  by_cases c0 : x < 7
  · exact ⟨3, by omega, by omega, by decide +kernel⟩
  by_cases c1 : x < 19
  · exact ⟨7, by omega, by omega, by decide +kernel⟩
  by_cases c2 : x < 53
  · exact ⟨19, by omega, by omega, by decide +kernel⟩
  by_cases c3 : x < 157
  · exact ⟨53, by omega, by omega, by decide +kernel⟩
  by_cases c4 : x < 467
  · exact ⟨157, by omega, by omega, by decide +kernel⟩
  by_cases c5 : x < 1399
  · exact ⟨467, by omega, by omega, by decide +kernel⟩
  by_cases c6 : x < 4177
  · exact ⟨1399, by omega, by omega, by decide +kernel⟩
  exact ⟨4177, by omega, by omega, by decide +kernel⟩

/-- **The next entry comes soon**, checked for odd primes `30 < P < 2000`: some
    odd prime `Q` above `P / 3` has `3Q < 1.25 P`, so the next prime enters the
    ratio before `1.25 P` (by `next_prime_enters`, the smallest such `Q` enters
    first). -/
theorem next_entry_soon_check :
    ∀ P, P < 2000 → 30 < P → OddPrime P →
      ∃ Q, Q < P ∧ P < 3 * Q ∧ 12 * Q < 5 * P ∧ OddPrime Q := by
  intro P h2 h1 hP
  by_cases c0 : P < 33
  · exact ⟨11, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c1 : P < 39
  · exact ⟨13, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c2 : P < 40
  · exact absurd ((show P = 39 by omega) ▸ hP) (by decide +kernel)
  by_cases c3 : P < 41
  · exact absurd ((show P = 40 by omega) ▸ hP) (by decide +kernel)
  by_cases c4 : P < 51
  · exact ⟨17, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c5 : P < 57
  · exact ⟨19, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c6 : P < 69
  · exact ⟨23, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c7 : P < 70
  · exact absurd ((show P = 69 by omega) ▸ hP) (by decide +kernel)
  by_cases c8 : P < 87
  · exact ⟨29, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c9 : P < 93
  · exact ⟨31, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c10 : P < 111
  · exact ⟨37, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c11 : P < 129
  · exact ⟨43, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c12 : P < 159
  · exact ⟨53, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c13 : P < 183
  · exact ⟨61, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c14 : P < 219
  · exact ⟨73, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c15 : P < 267
  · exact ⟨89, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c16 : P < 327
  · exact ⟨109, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c17 : P < 393
  · exact ⟨131, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c18 : P < 489
  · exact ⟨163, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c19 : P < 597
  · exact ⟨199, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c20 : P < 723
  · exact ⟨241, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c21 : P < 879
  · exact ⟨293, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c22 : P < 1077
  · exact ⟨359, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c23 : P < 1329
  · exact ⟨443, by omega, by omega, by omega, by decide +kernel⟩
  by_cases c24 : P < 1641
  · exact ⟨547, by omega, by omega, by omega, by decide +kernel⟩
  exact ⟨683, by omega, by omega, by omega, by decide +kernel⟩


/-! ### Adding the odd product keeps every odd remainder

By Theorem 5, `g N = oddLcm N * R N`, so the lcm of the odd numbers up to `N`
divides `g N`. Adding `g N` to `N` therefore changes nothing modulo any odd
number up to `N`: in the CRT, `N + g N` and `N` have the same remainders. -/

/-- **Corollary of Theorem 5**: `N + g N ≡ N (mod oddLcm N)`. -/
theorem add_g_mod_oddLcm (N : Nat) : (N + g N) % oddLcm N = N % oddLcm N := by
  rw [g_eq_oddLcm_mul_R, Nat.add_mul_mod_self_left]

/-- In particular, `N + g N ≡ N (mod m)` for every odd `m ≤ N`. -/
theorem add_g_mod_odd {N m : Nat} (hm : m % 2 = 1) (hle : m ≤ N) :
    (N + g N) % m = N % m := by
  obtain ⟨c, hc⟩ := odd_dvd_g hm hle
  rw [hc, Nat.add_mul_mod_self_left]


/-! ### Many moduli at once, and the reciprocal form

For pairwise coprime odd moduli `m₁, …, mₖ ≤ x`, adding `g x` keeps every
remainder, so by the CRT (`crtList_unique`) it keeps the remainder modulo the
product `m₁ ⋯ mₖ`; in particular the product divides `g x`. Divided by the
product, this is the reciprocal form of the CRT: with `uᵢ` the inverse of
`M / mᵢ` modulo `mᵢ`, `N / M = Σ rᵢ uᵢ / mᵢ − k` for a whole number `k`, and
`(N + g x) / M` differs from `N / M` by the whole number `g x / M`. -/

/-- Adding `g x` keeps the remainder modulo any odd `m ≤ x`. -/
theorem add_g_mod_odd_le {x N m : Nat} (hm : m % 2 = 1) (hle : m ≤ x) :
    (N + g x) % m = N % m := by
  obtain ⟨c, hc⟩ := odd_dvd_g hm hle
  rw [hc, Nat.add_mul_mod_self_left]

/-- **Many moduli**: for pairwise coprime odd `m₁, …, mₖ ≤ x`,
`N + g x ≡ N (mod m₁ ⋯ mₖ)`. -/
theorem add_g_mod_prod {x : Nat} {ms : List Nat} (hp : ms.Pairwise Nat.Coprime)
    (hodd : ∀ m ∈ ms, m % 2 = 1 ∧ m ≤ x) (N : Nat) :
    (N + g x) % prod ms = N % prod ms :=
  crtList_unique hp fun m hm => add_g_mod_odd_le (hodd m hm).1 (hodd m hm).2

/-- The product of pairwise coprime odd moduli `≤ x` divides `g x`. -/
theorem prod_dvd_g {x : Nat} {ms : List Nat} (hp : ms.Pairwise Nat.Coprime)
    (hodd : ∀ m ∈ ms, m % 2 = 1 ∧ m ≤ x) : prod ms ∣ g x := by
  have h := add_g_mod_prod hp hodd 0
  rw [Nat.zero_add, Nat.zero_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

/-- Example with `3, 5, 7` and `x = 15`, `N = 8` (remainders `2, 3, 1`):
the reciprocal form `2·2/3 + 3·1/5 + 1·1/7 = 218/105 = 2 + 8/105`, times `105`;
`g 15 = 105 · 19305`; and `8 + g 15 ≡ 8 (mod 105)`. -/
theorem add_g_mod_prod_example :
    (2 * 2 * 35 + 3 * 1 * 21 + 1 * 1 * 15) = 2 * 105 + 8 ∧
    g 15 = 105 * 19305 ∧ (8 + g 15) % 105 = 8 := by decide


/-! ### Sum over product: two exact restatements of `N = a + b`

`1/a + 1/b − (a + b)/(ab) = 0`. In CRT terms the numerator `a + b` is the
point of the grid with the swapped remainders `(b mod a, a mod b)`, and it lies
below `ab`, so by uniqueness it is the only such number. With `g x` as the
common denominator the same identity becomes one between whole numbers, for
every pair of coprime odd `a, b ≤ x` at once. Taking `a, b` to be odd primes,
each turns Goldbach's statement `N = P₁ + P₂` into an equivalent form. -/

theorem oddProd_pos : ∀ k, 0 < oddProd k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (oddProd_pos k) (by omega)

theorem g_pos (x : Nat) : 0 < g x := oddProd_pos _

/-- For coprime `a, b ≥ 2`, the sum is below the product. -/
theorem add_lt_mul_of_coprime {a b : Nat} (h : Nat.Coprime a b) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b < a * b := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
  have hne : a' + b' ≠ 0 := by
    intro h0
    have : a' = 0 ∧ b' = 0 := by omega
    obtain ⟨rfl, rfl⟩ := this
    exact absurd h (by decide)
  have e : (a' + 2) * (b' + 2) = a' * b' + 2 * a' + 2 * b' + 4 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  rw [e]; omega

/-- **Swapped remainders**: for coprime `a, b ≥ 2`, `N = a + b` exactly when
`N ≡ b (mod a)`, `N ≡ a (mod b)` and `N < ab`. -/
theorem eq_add_iff_swapped {a b N : Nat} (h : Nat.Coprime a b) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    N = a + b ↔ N % a = b % a ∧ N % b = a % b ∧ N < a * b := by
  have hlt := add_lt_mul_of_coprime h ha hb
  constructor
  · rintro rfl
    exact ⟨Nat.add_mod_left a b, Nat.add_mod_right a b, hlt⟩
  · rintro ⟨h1, h2, h3⟩
    have k := crt_unique (x := N) (y := a + b) h
      (by rw [h1, Nat.add_mod_left]) (by rw [h2, Nat.add_mod_right])
    rwa [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt hlt] at k

/-- **Common denominator `g x`**: for coprime odd `a, b ≤ x`,
`N = a + b` exactly when `g x / a + g x / b = N · (g x / (ab))`, the identity
`1/a + 1/b = N/(ab)` multiplied through by `g x`. -/
theorem eq_add_iff_g {x a b N : Nat} (h : Nat.Coprime a b)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hax : a ≤ x) (hbx : b ≤ x) :
    N = a + b ↔ g x / a + g x / b = N * (g x / (a * b)) := by
  have hp : [a, b].Pairwise Nat.Coprime := by simpa using h
  obtain ⟨c, hc⟩ := prod_dvd_g (x := x) hp (by
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> omega)
  simp only [prod, Nat.mul_one] at hc
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have := g_pos x; rw [hc, h0, Nat.mul_zero] at this; omega
    · exact h0
  have e1 : g x / a = b * c := by
    rw [hc, Nat.mul_assoc, Nat.mul_div_cancel_left _ ha0]
  have e2 : g x / b = a * c := by
    rw [hc, Nat.mul_comm a b, Nat.mul_assoc, Nat.mul_div_cancel_left _ hb0]
  have e3 : g x / (a * b) = c := by rw [hc]; exact Nat.mul_div_cancel_left _ (Nat.mul_pos ha0 hb0)
  rw [e1, e2, e3, ← Nat.add_mul, Nat.add_comm b a]
  constructor
  · rintro rfl; rfl
  · intro k
    have := Nat.eq_of_mul_eq_mul_right hc0 k
    omega

/-- Examples: `12 = 5 + 7` (remainders `12 % 5 = 2 = 7 % 5`, `12 % 7 = 5`,
`12 < 35`); with `g 12 = 10395`, `2079 + 1485 = 12 · 297`; and `g 6 = 15` is
not a multiple of `9`, so `6 = 3 + 3` needs the fraction form (Theorem 7:
`3` enters the ratio only at `9`). -/
theorem eq_add_examples :
    (12 % 5 = 7 % 5 ∧ 12 % 7 = 5 % 7 ∧ 12 < 5 * 7) ∧
    (g 12 = 10395 ∧ g 12 / 5 + g 12 / 7 = 12 * (g 12 / 35) ∧ g 12 / 5 + g 12 / 7 = 3564) ∧
    (g 6 = 15 ∧ g 6 % 9 ≠ 0) := by decide


/-! ### Three numbers: swapped remainders and consecutive triples

With three pairwise coprime numbers the sum `a + b + c` is the point of the
grid whose remainder modulo each number is the sum of the other two, and it
lies below `abc`. For odd primes this restates the three-prime (weak) Goldbach
statement, proved by Helfgott (2013); that proof is analytic and not here.
The consecutive triples `n + 1, n + 2, n + 3` satisfy
`1/(n+1) + 1/(n+2) + 1/(n+3) − (sum − 1)/product = 3/(n+3)`, stated here
without fractions: the pairwise products add up to `sum − 1 + 3·(n+1)(n+2)`. -/

/-- For pairwise coprime `a, b, c ≥ 2`, the sum is below the product. -/
theorem add3_lt_mul3 {a b c : Nat} (hab : Nat.Coprime a b) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) : a + b + c < a * b * c := by
  have h1 := add_lt_mul_of_coprime hab ha hb
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
  have h2 : c' ≤ a * b * c' := Nat.le_mul_of_pos_left c' (by omega)
  have h3 : a * b * (c' + 2) = a * b * c' + 2 * (a * b) := by
    rw [Nat.mul_add, Nat.mul_comm (a * b) 2]
  omega

/-- **Swapped remainders, three numbers**: for pairwise coprime `a, b, c ≥ 2`,
`N = a + b + c` exactly when `N ≡ b + c (mod a)`, `N ≡ a + c (mod b)`,
`N ≡ a + b (mod c)` and `N < abc`. -/
theorem eq_add3_iff_swapped {a b c N : Nat}
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    N = a + b + c ↔ N % a = (b + c) % a ∧ N % b = (a + c) % b ∧ N % c = (a + b) % c ∧
      N < a * b * c := by
  have hlt := add3_lt_mul3 hab ha hb hc
  have ea : (a + b + c) % a = (b + c) % a := by
    rw [show a + b + c = a + (b + c) by omega, Nat.add_mod_left]
  have eb : (a + b + c) % b = (a + c) % b := by
    rw [show a + b + c = b + (a + c) by omega, Nat.add_mod_left]
  have ec : (a + b + c) % c = (a + b) % c := by
    rw [show a + b + c = c + (a + b) by omega, Nat.add_mod_left]
  constructor
  · rintro rfl
    exact ⟨ea, eb, ec, hlt⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have k := crt3_unique (x := N) (y := a + b + c) hab hac hbc
      (by rw [h1, ea]) (by rw [h2, eb]) (by rw [h3, ec])
    rwa [Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt hlt] at k

/-- **Consecutive triples**: for `a, b, c = n + 1, n + 2, n + 3`,
`ab + bc + ca = (a + b + c − 1) + 3ab`. Divided by `abc` this is
`1/a + 1/b + 1/c − (a + b + c − 1)/(abc) = 3/c`. -/
theorem consecutive_triple (n : Nat) :
    (n + 1) * (n + 2) + (n + 2) * (n + 3) + (n + 1) * (n + 3) =
      ((n + 1) + (n + 2) + (n + 3) - 1) + 3 * ((n + 1) * (n + 2)) := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- Examples: `15 = 3 + 5 + 7` by swapped remainders (`15 % 3 = 12 % 3`,
`15 % 5 = 10 % 5`, `15 % 7 = 8 % 7`, `15 < 105`); and the three triples
`2, 3, 4`, `5, 6, 7`, `8, 9, 10`, where `26 − 8 = 18 = 3·2·3`,
`107 − 17 = 90 = 3·5·6` and `242 − 26 = 216 = 3·8·9`. -/
theorem eq_add3_examples :
    (15 % 3 = 12 % 3 ∧ 15 % 5 = 10 % 5 ∧ 15 % 7 = 8 % 7 ∧ 15 < 3 * 5 * 7) ∧
    (2 * 3 + 3 * 4 + 2 * 4 = 26 ∧ 26 - 8 = 3 * (2 * 3)) ∧
    (5 * 6 + 6 * 7 + 5 * 7 = 107 ∧ 107 - 17 = 3 * (5 * 6)) ∧
    (8 * 9 + 9 * 10 + 8 * 10 = 242 ∧ 242 - 26 = 3 * (8 * 9)) := by decide


/-! ## The ring isomorphism as a single object

`Fin n` is core Lean's `ℤ/n`: the numbers below `n`, with `+` and `×` taken
mod `n`. A `FinRingIso n a b` packages a bijection `Fin n ≃ Fin a × Fin b`
(two maps, inverse to each other) that respects `+`, `×` and `1`; the
operations on the right are componentwise. `crtIso` builds one for coprime
`a, b`, from `pair` and `crt`. -/

structure FinRingIso (n a b : Nat) where
  toFun : Fin n → Fin a × Fin b
  invFun : Fin a × Fin b → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ p, toFun (invFun p) = p
  map_add : ∀ x y,
    toFun (x + y) = ((toFun x).1 + (toFun y).1, (toFun x).2 + (toFun y).2)
  map_mul : ∀ x y,
    toFun (x * y) = ((toFun x).1 * (toFun y).1, (toFun x).2 * (toFun y).2)
  map_one : ∀ x : Fin n, x.val = 1 % n →
    (toFun x).1.val = 1 % a ∧ (toFun x).2.val = 1 % b

/-- **CRT as one ring isomorphism** `ℤ/ab ≅ ℤ/a × ℤ/b`, for coprime
    `a, b > 0`. -/
def crtIso {a b : Nat} (h : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    FinRingIso (a * b) a b where
  toFun x := (⟨x.val % a, Nat.mod_lt _ ha⟩, ⟨x.val % b, Nat.mod_lt _ hb⟩)
  invFun p := ⟨crt a b p.1.val p.2.val, crt_lt _ _ ha hb⟩
  left_inv x := Fin.ext (crt_pair h ha hb x.isLt)
  right_inv p := by
    have hp := pair_crt h ha hb p.1.isLt p.2.isLt
    simp only [pair, Prod.mk.injEq] at hp
    exact Prod.ext (Fin.ext hp.1) (Fin.ext hp.2)
  map_add x y := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [Fin.val_add]
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a b), Nat.add_mod]
    · simp only [Fin.val_add]
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b a), Nat.add_mod]
  map_mul x y := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only [Fin.val_mul]
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a b), Nat.mul_mod]
    · simp only [Fin.val_mul]
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b a), Nat.mul_mod]
  map_one x hx := by
    simp only [hx]
    exact ⟨Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right a b),
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left b a)⟩

/-- A ring isomorphism is a bijection. -/
theorem FinRingIso.bijective {n a b : Nat} (e : FinRingIso n a b) :
    (∀ x y, e.toFun x = e.toFun y → x = y) ∧ (∀ p, ∃ x, e.toFun x = p) :=
  ⟨fun x y hxy => by rw [← e.left_inv x, hxy, e.left_inv],
    fun p => ⟨e.invFun p, e.right_inv p⟩⟩

/-- Example: `crtIso` for ℤ/10 ≅ ℤ/2 × ℤ/5 sends 7 to (1, 2), and (0, 1)
    back to 6. -/
theorem crtIso_example :
    ((crtIso (a := 2) (b := 5) (by decide) (by decide) (by decide)).toFun 7
      = (1, 2)) ∧
    ((crtIso (a := 2) (b := 5) (by decide) (by decide) (by decide)).invFun (0, 1)
      = 6) := by
  decide +kernel

/-! ## §6. CRT for moduli that are not coprime

When `a` and `b` share a factor, not every pair of remainders occurs: the
pair `(r, s)` is reached exactly when `r ≡ s (mod gcd a b)`, and then the
solution is unique modulo `lcm a b` (`determined_mod_lcm`). For coprime
moduli `gcd a b = 1`, the condition always holds, and this is Theorem 2. -/

/-- Any solution forces `r ≡ s (mod gcd a b)`. -/
theorem crt_gen_necessary {a b r s x : Nat}
    (hx : x % a = r % a ∧ x % b = s % b) :
    r % Nat.gcd a b = s % Nat.gcd a b := by
  have ga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have gb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  rw [← Nat.mod_mod_of_dvd r ga, ← hx.1, Nat.mod_mod_of_dvd x ga,
    ← Nat.mod_mod_of_dvd x gb, hx.2, Nat.mod_mod_of_dvd s gb]

/-- If `r ≡ s (mod gcd a b)`, a solution exists, below `a b`. It is built
    from Bézout: with `u a + v b = g` and `s - r = g t`, take `r + u a t`. -/
theorem crt_gen_sufficient {a b r s : Nat} (ha : 0 < a) (hb : 0 < b)
    (hrs : r % Nat.gcd a b = s % Nat.gcd a b) :
    ∃ x, x < a * b ∧ x % a = r % a ∧ x % b = s % b := by
  obtain ⟨u, v, huv⟩ := bezout a b
  have hrd := Nat.mod_add_div r (Nat.gcd a b)
  have hsd := Nat.mod_add_div s (Nat.gcd a b)
  have hab : (0 : Int) < ((a * b : Nat) : Int) := by
    exact_mod_cast Nat.mul_pos ha hb
  let t : Int := ((s / Nat.gcd a b : Nat) : Int) - ((r / Nat.gcd a b : Nat) : Int)
  have hst : (s : Int) - r = (Nat.gcd a b : Int) * t := by
    have h1 : (r : Int) = ((r % Nat.gcd a b : Nat) : Int)
        + (Nat.gcd a b : Int) * ((r / Nat.gcd a b : Nat) : Int) := by
      exact_mod_cast hrd.symm
    have h2 : (s : Int) = ((s % Nat.gcd a b : Nat) : Int)
        + (Nat.gcd a b : Int) * ((s / Nat.gcd a b : Nat) : Int) := by
      exact_mod_cast hsd.symm
    rw [hrs] at h1
    simp only [t]; rw [h1, h2]; grind
  let X : Int := ((r : Int) + u * a * t) % ((a * b : Nat) : Int)
  have hX0 : 0 ≤ X := Int.emod_nonneg _ (by omega)
  refine ⟨X.toNat, ?_, ?_, ?_⟩
  · have : X < ((a * b : Nat) : Int) := Int.emod_lt_of_pos _ hab
    omega
  · have key : ((X.toNat % a : Nat) : Int) = ((r % a : Nat) : Int) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hX0]
      simp only [X]
      rw [Int.emod_emod_of_dvd _
          (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right a b)),
        Int.natCast_emod]
      have hE : (r : Int) + u * a * t = r + a * (u * t) := by grind
      rw [hE, Int.add_mul_emod_self_left]
    exact_mod_cast key
  · have key : ((X.toNat % b : Nat) : Int) = ((s % b : Nat) : Int) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hX0]
      simp only [X]
      rw [Int.emod_emod_of_dvd _
          (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left b a)),
        Int.natCast_emod]
      have hE : (r : Int) + u * a * t = s + b * (- (v * t)) := by
        have : (r : Int) + u * a * t = r + (u * a + v * b) * t - v * b * t := by
          grind
        rw [this, huv]; grind
      rw [hE, Int.add_mul_emod_self_left]
    exact_mod_cast key

/-- **CRT for any moduli.** For `a, b > 0`: the remainders `(r, s)` are
    reached exactly when `r ≡ s (mod gcd a b)`; the solution is then unique
    modulo `lcm a b`. -/
theorem crt_general {a b : Nat} (ha : 0 < a) (hb : 0 < b) (r s : Nat) :
    ((∃ x, x % a = r % a ∧ x % b = s % b) ↔
      r % Nat.gcd a b = s % Nat.gcd a b) ∧
    (∀ x y, x % a = r % a → x % b = s % b →
      y % a = r % a → y % b = s % b →
      x % Nat.lcm a b = y % Nat.lcm a b) := by
  refine ⟨⟨fun ⟨x, hx⟩ => crt_gen_necessary hx, fun h => ?_⟩, ?_⟩
  · obtain ⟨x, -, hx⟩ := crt_gen_sufficient ha hb h
    exact ⟨x, hx⟩
  · intro x y hxa hxb hya hyb
    exact determined_mod_lcm (hxa.trans hya.symm) (hxb.trans hyb.symm)

/-- Examples with moduli 4 and 6 (gcd 2, lcm 12): `(1, 3)` is reached, by 9,
    but `(1, 2)` is not, because 1 and 2 differ mod 2. -/
theorem crt_general_examples :
    9 % 4 = 1 ∧ 9 % 6 = 3 ∧ 1 % Nat.gcd 4 6 ≠ 2 % Nat.gcd 4 6 ∧
    ¬ ∃ x, x % 4 = 1 % 4 ∧ x % 6 = 2 % 6 := by
  refine ⟨by decide, by decide, by decide, fun h => ?_⟩
  exact absurd ((crt_general (by decide) (by decide) 1 2).1.mp h) (by decide)

/-! ## §5. Theorem 2 by counting, as in the paper

The paper proves existence by counting: the `ab` residues `x < ab` go to
`ab` cells `(r, s)`, and no two go to the same cell (`crt_unique`), so every
cell is hit. Here the cell `(r, s)` is numbered `r + a s`, and the counting
step is the pigeonhole principle: a one-to-one map from `{0, …, n-1}` to
itself is onto. -/

/-- **Pigeonhole.** A one-to-one map of `{0, …, n-1}` into itself is onto. -/
theorem inj_surj : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i < n → f i < n) →
    (∀ i j, i < n → j < n → f i = f j → i = j) →
    ∀ y, y < n → ∃ i, i < n ∧ f i = y := by
  intro n
  induction n with
  | zero => intro f _ _ y hy; omega
  | succ n ih =>
    intro f hlt hinj y hy
    -- f' sends the point that f maps to n onto f n instead
    let f' := fun i => if f i = n then f n else f i
    have hlt' : ∀ i, i < n → f' i < n := by
      intro i hi
      simp only [f']
      split
      · have : f n ≠ n := fun h' => by
          have := hinj i n (by omega) (by omega) (by omega)
          omega
        have := hlt n (by omega); omega
      · have := hlt i (by omega); omega
    have hinj' : ∀ i j, i < n → j < n → f' i = f' j → i = j := by
      intro i j hi hj hij
      simp only [f'] at hij
      split at hij <;> split at hij
      · exact hinj i j (by omega) (by omega) (by omega)
      · have := hinj j n (by omega) (by omega) hij.symm; omega
      · have := hinj i n (by omega) (by omega) hij; omega
      · exact hinj i j (by omega) (by omega) hij
    by_cases hyn : y = n
    · by_cases hfn : f n = n
      · exact ⟨n, by omega, by omega⟩
      · have hfn' : f n < n := by have := hlt n (by omega); omega
        obtain ⟨i, hi, hfi⟩ := ih f' hlt' hinj' (f n) hfn'
        simp only [f'] at hfi
        split at hfi
        · exact ⟨i, by omega, by omega⟩
        · have := hinj i n (by omega) (by omega) hfi; omega
    · obtain ⟨i, hi, hfi⟩ := ih f' hlt' hinj' y (by omega)
      simp only [f'] at hfi
      split at hfi
      · exact ⟨n, by omega, hfi⟩
      · exact ⟨i, by omega, hfi⟩

/-- The cell number `r + a s` of a remainder pair is below `a b`. -/
theorem cell_lt {a b r s : Nat} (hr : r < a) (hs : s < b) : r + a * s < a * b := by
  have : a * s + a ≤ a * b := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a hs
  omega

/-- The cell number determines the remainder pair. -/
theorem cell_inj {a r s r' s' : Nat} (hr : r < a) (hr' : r' < a)
    (h : r + a * s = r' + a * s') : r = r' ∧ s = s' := by
  have ha : 0 < a := by omega
  have e1 : (r + a * s) % a = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have e2 : (r' + a * s') % a = r' := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']
  have hrr : r = r' := by rw [← e1, ← e2, h]
  subst hrr
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ha (by omega)⟩

/-- **Theorem 2, existence by counting.** For coprime `a, b > 0`, every
    remainder pair is reached, with no use of Bézout or of idempotents: only
    the uniqueness `crt_unique` and the pigeonhole principle. -/
theorem crt_exists_by_counting {a b : Nat} (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) (r s : Nat) :
    ∃ x, x < a * b ∧ x % a = r % a ∧ x % b = s % b := by
  let f := fun x => x % a + a * (x % b)
  have hlt : ∀ x, x < a * b → f x < a * b := fun x _ =>
    cell_lt (Nat.mod_lt x ha) (Nat.mod_lt x hb)
  have hinj : ∀ x y, x < a * b → y < a * b → f x = f y → x = y := by
    intro x y hx hy hxy
    obtain ⟨h1, h2⟩ := cell_inj (Nat.mod_lt x ha) (Nat.mod_lt y ha) hxy
    have := crt_unique h h1 h2
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  obtain ⟨x, hx, hfx⟩ := inj_surj (a * b) f hlt hinj (r % a + a * (s % b))
    (cell_lt (Nat.mod_lt r ha) (Nat.mod_lt s hb))
  obtain ⟨h1, h2⟩ := cell_inj (Nat.mod_lt x ha) (Nat.mod_lt r ha) hfx
  exact ⟨x, hx, h1, h2⟩


/-! ## Theorem 4 as a ring isomorphism ℤ/M ≅ ℤ/m₁ × ⋯ × ℤ/mₙ

For `n` moduli `ms = [m₁, …, mₙ]` with product `M`, a residue `x` goes to its
list of remainders `[x mod m₁, …, x mod mₙ]`. Lists of remainders are added and
multiplied entry by entry. The remainder map respects `+`, `×` and `1`, and
for pairwise coprime moduli `crtList` is its two-sided inverse. -/

/-- The remainder map `x ↦ [x mod m₁, …, x mod mₙ]`. -/
def pairList (ms : List Nat) (x : Nat) : List Nat := ms.map (x % ·)

/-- Entrywise addition of remainder lists. -/
def addL : List Nat → List Nat → List Nat → List Nat
  | m :: ms, r :: rs, s :: ss => (r + s) % m :: addL ms rs ss
  | _, _, _ => []

/-- Entrywise multiplication of remainder lists. -/
def mulL : List Nat → List Nat → List Nat → List Nat
  | m :: ms, r :: rs, s :: ss => (r * s) % m :: mulL ms rs ss
  | _, _, _ => []

/-- Reducing modulo a multiple of `M` does not change the remainders. -/
theorem pairList_mod {ms : List Nat} {N : Nat} (hN : prod ms ∣ N) (x : Nat) :
    pairList ms (x % N) = pairList ms x := by
  simp only [pairList, List.map_inj_left]
  intro m hm
  exact Nat.mod_mod_of_dvd x
    (Nat.dvd_trans (crtList_exists.dvd_prod hm) hN)

theorem pairList_add_raw : ∀ (ms : List Nat) (x y : Nat),
    pairList ms (x + y) = addL ms (pairList ms x) (pairList ms y)
  | [], _, _ => rfl
  | m :: ms, x, y => by
    have ih := pairList_add_raw ms x y
    simp only [pairList, List.map_cons, addL] at *
    rw [← Nat.add_mod, ih]

theorem pairList_mul_raw : ∀ (ms : List Nat) (x y : Nat),
    pairList ms (x * y) = mulL ms (pairList ms x) (pairList ms y)
  | [], _, _ => rfl
  | m :: ms, x, y => by
    have ih := pairList_mul_raw ms x y
    simp only [pairList, List.map_cons, mulL] at *
    rw [← Nat.mul_mod, ih]

/-- The remainder map respects addition mod `M`. -/
theorem pairList_add (ms : List Nat) (x y : Nat) :
    pairList ms ((x + y) % prod ms)
      = addL ms (pairList ms x) (pairList ms y) := by
  rw [pairList_mod (Nat.dvd_refl _), pairList_add_raw]

/-- The remainder map respects multiplication mod `M`. -/
theorem pairList_mul (ms : List Nat) (x y : Nat) :
    pairList ms ((x * y) % prod ms)
      = mulL ms (pairList ms x) (pairList ms y) := by
  rw [pairList_mod (Nat.dvd_refl _), pairList_mul_raw]

/-- The remainder map sends `1` to `[1, …, 1]` (reduced). -/
theorem pairList_one (ms : List Nat) :
    pairList ms (1 % prod ms) = ms.map (1 % ·) := by
  rw [pairList_mod (Nat.dvd_refl _)]; rfl

theorem pairList_length (ms : List Nat) (x : Nat) :
    (pairList ms x).length = ms.length := by simp [pairList]

/-- `crtList` undoes the remainder map on residues below `M`. -/
theorem crtList_pairList {ms : List Nat} (hp : ms.Pairwise Nat.Coprime)
    (hpos : ∀ m ∈ ms, 0 < m) {x : Nat} (hx : x < prod ms) :
    crtList ms (pairList ms x) = x := by
  have hmod : ∀ m ∈ ms, crtList ms (pairList ms x) % m = x % m := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rw [crtList_mod hp hpos (pairList_length ms x) i hi]
    simp [pairList]
  have := crtList_unique hp hmod
  rwa [Nat.mod_eq_of_lt (crtList_lt hpos), Nat.mod_eq_of_lt hx] at this

/-- The remainder map undoes `crtList` on reduced remainder lists. -/
theorem pairList_crtList {ms rs : List Nat} (hp : ms.Pairwise Nat.Coprime)
    (hpos : ∀ m ∈ ms, 0 < m) (hl : rs.length = ms.length)
    (hr : ∀ i (hi : i < ms.length), rs[i]'(by omega) < ms[i]) :
    pairList ms (crtList ms rs) = rs := by
  apply List.ext_getElem (by simp [pairList, hl])
  intro i h1 h2
  have hi : i < ms.length := by simpa [pairList] using h1
  simp only [pairList, List.getElem_map]
  rw [crtList_mod hp hpos hl i hi, Nat.mod_eq_of_lt (hr i hi)]

/-- **Theorem 4 as a ring isomorphism** `ℤ/M ≅ ℤ/m₁ × ⋯ × ℤ/mₙ`, for pairwise
    coprime positive moduli: the remainder map and `crtList` are mutually
    inverse between residues below `M` and reduced remainder lists, and the
    remainder map respects `+`, `×` and `1`. -/
theorem crtList_ring_iso {ms : List Nat} (hp : ms.Pairwise Nat.Coprime)
    (hpos : ∀ m ∈ ms, 0 < m) :
    (∀ x, x < prod ms → crtList ms (pairList ms x) = x) ∧
    (∀ rs (_hl : rs.length = ms.length),
      (∀ i (hi : i < ms.length), rs[i]'(by omega) < ms[i]) →
      pairList ms (crtList ms rs) = rs) ∧
    (∀ rs, crtList ms rs < prod ms) ∧
    (∀ x y, pairList ms ((x + y) % prod ms)
      = addL ms (pairList ms x) (pairList ms y)) ∧
    (∀ x y, pairList ms ((x * y) % prod ms)
      = mulL ms (pairList ms x) (pairList ms y)) ∧
    pairList ms (1 % prod ms) = ms.map (1 % ·) :=
  ⟨fun _ hx => crtList_pairList hp hpos hx,
    fun _ hl hr => pairList_crtList hp hpos hl hr,
    fun _ => crtList_lt hpos, pairList_add ms, pairList_mul ms, pairList_one ms⟩

/-- Example: in ℤ/30 ≅ ℤ/2 × ℤ/3 × ℤ/5, 7 · 11 = 77 ≡ 17 matches
    [1, 1, 2] · [1, 2, 1] = [1, 2, 2]. -/
theorem crtList_ring_iso_example :
    pairList [2, 3, 5] 7 = [1, 1, 2] ∧ pairList [2, 3, 5] 11 = [1, 2, 1] ∧
    mulL [2, 3, 5] [1, 1, 2] [1, 2, 1] = [1, 2, 2] ∧
    crtList [2, 3, 5] [1, 2, 2] = 17 ∧ (7 * 11) % 30 = 17 := by
  decide +kernel

/-! ## Theorem 2 for integers

The same statements hold for any integers, negative ones included, with
`%` the remainder in `0, …, m - 1` (Lean's `Int.emod`): the two remainders
determine an integer modulo `ab`, and every pair of remainders occurs. -/

/-- Integer remainders mod `m > 0` lie in `0, …, m - 1`. -/
theorem int_emod_bounds (x : Int) {m : Nat} (hm : 0 < m) :
    0 ≤ x % (m : Int) ∧ x % (m : Int) < m :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-- Equal remainders mod `m` means `m` divides the difference. -/
theorem int_emod_eq_iff_dvd {x y : Int} {m : Nat} :
    x % (m : Int) = y % (m : Int) ↔ (m : Int) ∣ y - x := by
  constructor
  · intro h
    exact Int.dvd_of_emod_eq_zero
      (by rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod])
  · intro ⟨k, hk⟩
    have : y = x + m * k := by omega
    rw [this, Int.add_mul_emod_self_left]

/-- **Uniqueness for integers.** -/
theorem crt_int_unique {a b : Nat} (h : Nat.Coprime a b) {x y : Int}
    (ha : x % (a : Int) = y % (a : Int)) (hb : x % (b : Int) = y % (b : Int)) :
    x % ((a * b : Nat) : Int) = y % ((a * b : Nat) : Int) := by
  rw [int_emod_eq_iff_dvd] at *
  rw [Int.ofNat_dvd_left] at ha hb ⊢
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h ha hb

/-- **Existence for integers**: any integer remainders `r, s` are reached by
    an `x` with `0 ≤ x < ab`, namely `crt` of the reduced remainders. -/
theorem crt_int_exists {a b : Nat} (h : Nat.Coprime a b) (ha : 0 < a)
    (hb : 0 < b) (r s : Int) :
    ∃ x : Int, 0 ≤ x ∧ x < ((a * b : Nat) : Int) ∧
      x % (a : Int) = r % (a : Int) ∧ x % (b : Int) = s % (b : Int) := by
  obtain ⟨r0, r1⟩ := int_emod_bounds r ha
  obtain ⟨s0, s1⟩ := int_emod_bounds s hb
  have hra : (r % (a : Int)).toNat < a := by omega
  have hsb : (s % (b : Int)).toNat < b := by omega
  have hka := crt_mod_left (r % (a : Int)).toNat (s % (b : Int)).toNat h ha hb
  have hkb := crt_mod_right (r % (a : Int)).toNat (s % (b : Int)).toNat h ha hb
  have hkl := crt_lt (r % (a : Int)).toNat (s % (b : Int)).toNat ha hb
  rw [Nat.mod_eq_of_lt hra] at hka
  rw [Nat.mod_eq_of_lt hsb] at hkb
  obtain ⟨k, hk⟩ :
      ∃ k, k = crt a b (r % (a : Int)).toNat (s % (b : Int)).toNat :=
    ⟨_, rfl⟩
  rw [← hk] at hka hkb hkl
  refine ⟨(k : Int), by omega, by exact_mod_cast hkl, ?_, ?_⟩
  · rw [← Int.natCast_emod, hka]; omega
  · rw [← Int.natCast_emod, hkb]; omega

/-- Example with negative numbers: -1 has remainders (1, 4) mod 2 and 5, and
    so does 9; they agree mod 10. -/
theorem crt_int_example :
    (-1 : Int) % 2 = 1 ∧ (-1 : Int) % 5 = 4 ∧ (9 : Int) % 2 = 1 ∧
    (9 : Int) % 5 = 4 ∧ (-1 : Int) % 10 = 9 := by decide


/-! ## Uniqueness of prime factorisation

The fundamental theorem of arithmetic: every `n > 0` is a product of primes,
and the primes are determined by `n` up to order. A factorisation is a list
of primes; two lists with the same product contain every prime the same number
of times, because that number is the exponent `v p n`. -/

/-- Every `n > 0` is a product of a list of primes (the empty list for 1). -/
theorem exists_prime_factors (n : Nat) (hn : 0 < n) :
    ∃ ps : List Nat, (∀ p ∈ ps, Prime p) ∧ prod ps = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  by_cases h1 : n = 1
  · exact ⟨[], by simp, by simp [prod, h1]⟩
  · obtain ⟨q, hq, ⟨m, rfl⟩⟩ := exists_prime_dvd n (by omega)
    have hm : 0 < m := by
      apply Nat.pos_of_ne_zero; rintro rfl; rw [Nat.mul_zero] at hn; omega
    have hlt : m < q * m := by
      have := Nat.mul_le_mul_right m hq.1; omega
    obtain ⟨ps, hps, hprod⟩ := ih m hlt hm
    refine ⟨q :: ps, ?_, by simp [prod, hprod]⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hq
    · exact hps p hp

theorem prod_primes_pos : ∀ {ps : List Nat}, (∀ p ∈ ps, Prime p) → 0 < prod ps
  | [], _ => by simp [prod]
  | q :: ps, h => by
    simp only [prod]
    have := (h q (by simp)).1
    exact Nat.mul_pos (by omega) (prod_primes_pos fun p hp => h p (by simp [hp]))

/-- In a product of primes, each prime `p` occurs exactly `v p` times. -/
theorem count_eq_v : ∀ {ps : List Nat}, (∀ q ∈ ps, Prime q) →
    ∀ {p : Nat}, Prime p → ps.count p = v p (prod ps)
  | [], _, p, hp => by
    simp only [List.count_nil, prod]
    symm; apply v_eq_zero
    intro h; have := Nat.eq_one_of_dvd_one h; have := hp.1; omega
  | q :: ps, h, p, hp => by
    have hps : ∀ r ∈ ps, Prime r := fun r hr => h r (by simp [hr])
    have hq := h q (by simp)
    have ih := count_eq_v hps hp
    simp only [prod]
    by_cases hpq : q = p
    · subst hpq
      rw [List.count_cons_self, v_mul_self (by have := hp.1; omega)
        (prod_primes_pos hps), ih]
    · rw [List.count_cons_of_ne hpq,
        v_mul_other hp hq (fun e => hpq e.symm) (prod_primes_pos hps), ih]

/-- **Uniqueness of prime factorisation.** Two lists of primes with the same
    product contain every number the same number of times, so each is a
    rearrangement of the other. -/
theorem factorisation_unique {ps qs : List Nat}
    (hps : ∀ p ∈ ps, Prime p) (hqs : ∀ q ∈ qs, Prime q)
    (h : prod ps = prod qs) : ps.Perm qs := by
  rw [List.perm_iff_count]
  intro p
  by_cases hp : Prime p
  · rw [count_eq_v hps hp, count_eq_v hqs hp, h]
  · rw [List.count_eq_zero.mpr (fun hm => hp (hps p hm)),
      List.count_eq_zero.mpr (fun hm => hp (hqs p hm))]

/-- **The fundamental theorem of arithmetic.** Every `n > 0` is a product of
    primes, in only one way up to order. -/
theorem fundamental_theorem_of_arithmetic (n : Nat) (hn : 0 < n) :
    ∃ ps : List Nat, (∀ p ∈ ps, Prime p) ∧ prod ps = n ∧
      ∀ qs : List Nat, (∀ q ∈ qs, Prime q) → prod qs = n → qs.Perm ps := by
  obtain ⟨ps, hps, hprod⟩ := exists_prime_factors n hn
  exact ⟨ps, hps, hprod, fun qs hqs hq =>
    factorisation_unique hqs hps (hq.trans hprod.symm)⟩

/-- Example: 360 = 2 · 2 · 2 · 3 · 3 · 5, and the order does not matter. -/
theorem factorisation_example :
    prod [2, 2, 2, 3, 3, 5] = 360 ∧ prod [5, 3, 2, 3, 2, 2] = 360 ∧
    (∀ p ∈ [2, 2, 2, 3, 3, 5], Prime p) ∧
    [5, 3, 2, 3, 2, 2].count 2 = 3 ∧ v 2 360 = 3 ∧ v 3 360 = 2 ∧ v 5 360 = 1 := by
  decide +kernel


/-! ## Theorem 4 as a single ring isomorphism object

Here the remainders form the family `(i ↦ Fin mᵢ)`: one residue modulo each
`mᵢ`, added and multiplied index by index, which is Mathlib's form
`ℤ/M ≃+* Π i, ℤ/mᵢ`. A `FinPiRingIso M ms` bundles both maps, the two inverse
laws, and the preservation of `+`, `×` and `1`; `crtPiIso` builds one from
the remainder map and `crtList`. -/

structure FinPiRingIso (n : Nat) (ms : List Nat) where
  toFun : Fin n → ((i : Fin ms.length) → Fin ms[i])
  invFun : ((i : Fin ms.length) → Fin ms[i]) → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ f, toFun (invFun f) = f
  map_add : ∀ x y, toFun (x + y) = fun i => toFun x i + toFun y i
  map_mul : ∀ x y, toFun (x * y) = fun i => toFun x i * toFun y i
  map_one : ∀ x : Fin n, x.val = 1 % n →
    ∀ i, (toFun x i).val = 1 % ms[i]

theorem ofFn_mod_eq_pairList (ms : List Nat) (x : Nat) :
    List.ofFn (fun i : Fin ms.length => x % ms[i]) = pairList ms x := by
  apply List.ext_getElem (by simp [pairList])
  intro i h1 h2
  simp [pairList]

/-- **Theorem 4 as one ring isomorphism** `ℤ/M ≅ ℤ/m₁ × ⋯ × ℤ/mₙ`, for
    pairwise coprime positive moduli. -/
def crtPiIso {ms : List Nat} (hp : ms.Pairwise Nat.Coprime)
    (hpos : ∀ m ∈ ms, 0 < m) : FinPiRingIso (prod ms) ms where
  toFun x i := ⟨x.val % ms[i], Nat.mod_lt _ (hpos _ (List.getElem_mem _))⟩
  invFun f := ⟨crtList ms (List.ofFn fun i => (f i).val), crtList_lt hpos⟩
  left_inv x := by
    apply Fin.ext
    show crtList ms (List.ofFn fun i : Fin ms.length => x.val % ms[i]) = x.val
    rw [ofFn_mod_eq_pairList]
    exact crtList_pairList hp hpos x.isLt
  right_inv f := by
    funext i
    apply Fin.ext
    show crtList ms (List.ofFn fun i => (f i).val) % ms[i.val] = (f i).val
    rw [crtList_mod hp hpos (List.length_ofFn) i i.isLt, List.getElem_ofFn]
    exact Nat.mod_eq_of_lt (f i).isLt
  map_add x y := by
    funext i
    apply Fin.ext
    have hd : ms[i] ∣ prod ms := crtList_exists.dvd_prod (List.getElem_mem _)
    simp only [Fin.val_add]
    rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod]
  map_mul x y := by
    funext i
    apply Fin.ext
    have hd : ms[i] ∣ prod ms := crtList_exists.dvd_prod (List.getElem_mem _)
    simp only [Fin.val_mul]
    rw [Nat.mod_mod_of_dvd _ hd, Nat.mul_mod]
  map_one x hx i := by
    have hd : ms[i] ∣ prod ms := crtList_exists.dvd_prod (List.getElem_mem _)
    show x.val % ms[i] = 1 % ms[i]
    rw [hx, Nat.mod_mod_of_dvd _ hd]

/-- A bundled n-moduli isomorphism is a bijection. -/
theorem FinPiRingIso.bijective {n : Nat} {ms : List Nat} (e : FinPiRingIso n ms) :
    (∀ x y, e.toFun x = e.toFun y → x = y) ∧ (∀ f, ∃ x, e.toFun x = f) :=
  ⟨fun x y hxy => by rw [← e.left_inv x, hxy, e.left_inv],
    fun f => ⟨e.invFun f, e.right_inv f⟩⟩

/-- Example: in ℤ/30 ≅ ℤ/2 × ℤ/3 × ℤ/5, `crtPiIso` sends 17 to (1, 2, 2), and
    sending that family back gives 17. -/
theorem crtPiIso_example :
    let e := crtPiIso (ms := [2, 3, 5]) (by decide) (by decide)
    let x : Fin (prod [2, 3, 5]) := ⟨17, by decide⟩
    (e.toFun x ⟨0, by decide⟩).val = 1 ∧ (e.toFun x ⟨1, by decide⟩).val = 2 ∧
    (e.toFun x ⟨2, by decide⟩).val = 2 ∧ (e.invFun (e.toFun x)).val = 17 := by
  decide +kernel


/-! ## Units and Euler's totient

A residue `x` is a unit of `ℤ/n` when it has an inverse: `x y ≡ 1 (mod n)` for
some `y`. That happens exactly when `x` is coprime to `n`. Under the CRT
isomorphism, units of `ℤ/ab` correspond to pairs of units of `ℤ/a` and
`ℤ/b`, so counting them gives `φ(ab) = φ(a) φ(b)` for coprime `a, b`, where
`φ(n)`, Euler's totient, is the number of units of `ℤ/n`. The count uses the
same pairing of residues with cells as the counting proof of Theorem 2. -/

/-- `x` has an inverse modulo `n` exactly when it is coprime to `n`. -/
theorem unit_iff_coprime {x n : Nat} (hn : 0 < n) :
    (∃ y, x * y % n = 1 % n) ↔ Nat.Coprime x n := by
  constructor
  · intro ⟨y, hy⟩
    by_cases h1 : n = 1
    · subst h1; exact Nat.coprime_one_right x
    · have hd := Nat.div_add_mod (x * y) n
      have g1 : Nat.gcd x n ∣ x * y :=
        Nat.dvd_trans (Nat.gcd_dvd_left x n) (Nat.dvd_mul_right x y)
      have g2 : Nat.gcd x n ∣ n * (x * y / n) :=
        Nat.dvd_trans (Nat.gcd_dvd_right x n) (Nat.dvd_mul_right n _)
      rw [← hd, hy, Nat.mod_eq_of_lt (by omega)] at g1
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right g2).mp g1)
  · intro h
    exact ⟨modInv x n, modInv_spec h hn⟩

/-- Being coprime to `a` depends only on the remainder mod `a`. -/
theorem coprime_mod_iff {x a : Nat} : Nat.Coprime (x % a) a ↔ Nat.Coprime x a := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

/-- Coprime to `ab` means coprime to `a` and to `b`. -/
theorem coprime_mul_iff {x a b : Nat} :
    Nat.Coprime x (a * b) ↔ Nat.Coprime x a ∧ Nat.Coprime x b :=
  ⟨fun h => ⟨Nat.Coprime.coprime_mul_right_right h,
      Nat.Coprime.coprime_mul_left_right h⟩,
    fun ⟨h1, h2⟩ => Nat.Coprime.mul_right h1 h2⟩

/-- **Units under CRT.** `crtIso` sends units of `ℤ/ab` exactly to pairs of
    units: `x` is invertible mod `ab` iff both of its remainders are
    invertible, mod `a` and mod `b`. -/
theorem crtIso_units {a b : Nat} (h : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b)
    (x : Fin (a * b)) :
    (∃ y, x.val * y % (a * b) = 1 % (a * b)) ↔
      (∃ y, ((crtIso h ha hb).toFun x).1.val * y % a = 1 % a) ∧
      (∃ y, ((crtIso h ha hb).toFun x).2.val * y % b = 1 % b) := by
  rw [unit_iff_coprime (Nat.mul_pos ha hb), unit_iff_coprime ha,
    unit_iff_coprime hb]
  show Nat.Coprime x.val (a * b) ↔
    Nat.Coprime (x.val % a) a ∧ Nat.Coprime (x.val % b) b
  rw [coprime_mod_iff, coprime_mod_iff, coprime_mul_iff]

/-! ### Counting lemmas for finite sums -/

/-- Changing one term of a sum. -/
theorem sumTo_update {f f' : Nat → Nat} {j : Nat} :
    ∀ {n}, j < n → (∀ i, i < n → i ≠ j → f i = f' i) →
      sumTo f n + f' j = sumTo f' n + f j
  | 0, hj, _ => absurd hj (by omega)
  | n + 1, hj, h => by
    simp only [sumTo]
    by_cases hjn : j = n
    · subst hjn
      rw [sumTo_congr (fun i hi => h i (by omega) (by omega))]
      omega
    · have ih := sumTo_update (n := n) (by omega)
        (fun i hi hij => h i (by omega) hij)
      have := h n (by omega) (Ne.symm hjn)
      omega

/-- **Reordering a sum.** A one-to-one map `σ` of `{0, …, n-1}` into itself
    does not change `Σ f`. -/
theorem sumTo_perm (f : Nat → Nat) : ∀ (n : Nat) (σ : Nat → Nat),
    (∀ i, i < n → σ i < n) → (∀ i j, i < n → j < n → σ i = σ j → i = j) →
    sumTo (fun i => f (σ i)) n = sumTo f n := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro σ hlt hinj
    obtain ⟨j, hj, hσj⟩ := inj_surj (n + 1) σ hlt hinj n (by omega)
    simp only [sumTo]
    by_cases hjn : j = n
    · subst hjn
      have hlt' : ∀ i, i < j → σ i < j := by
        intro i hi
        have := hlt i (by omega)
        have : σ i ≠ j := fun e => by
          have := hinj i j (by omega) (by omega) (e.trans hσj.symm); omega
        omega
      rw [ih σ hlt' (fun i k hi hk => hinj i k (by omega) (by omega)), hσj]
    · let σ' := fun i => if i = j then σ n else σ i
      have hσn : σ n ≠ n := fun e => by
        have := hinj n j (by omega) (by omega) (e.trans hσj.symm); omega
      have hlt' : ∀ i, i < n → σ' i < n := by
        intro i hi
        simp only [σ']
        split
        · have := hlt n (by omega); omega
        · rename_i hij
          have := hlt i (by omega)
          have : σ i ≠ n := fun e =>
            hij (hinj i j (by omega) hj (e.trans hσj.symm))
          omega
      have hinj' : ∀ i k, i < n → k < n → σ' i = σ' k → i = k := by
        intro i k hi hk hik
        simp only [σ'] at hik
        split at hik <;> split at hik
        · omega
        · have := hinj n k (by omega) (by omega) hik; omega
        · have := hinj i n (by omega) (by omega) hik; omega
        · exact hinj i k (by omega) (by omega) hik
      have hupd := sumTo_update (f := fun i => f (σ i)) (f' := fun i => f (σ' i))
        (j := j) (n := n) (by omega)
        (fun i _ hij => by simp only [σ']; rw [ite_eq_right hij])
      have hσ'j : σ' j = σ n := by simp [σ']
      simp only [hσ'j, hσj] at hupd
      rw [ih σ' hlt' hinj'] at hupd
      omega

/-- Splitting a sum at `m`. -/
theorem sumTo_append (h : Nat → Nat) (m : Nat) :
    ∀ k, sumTo h (m + k) = sumTo h m + sumTo (fun r => h (m + r)) k
  | 0 => rfl
  | k + 1 => by
    show sumTo h (m + k) + h (m + k) = _
    rw [sumTo_append h m k]
    simp only [sumTo]; omega

/-- A sum over the `a × b` grid, cell `r + a s`, row by row. -/
theorem sumTo_grid (h : Nat → Nat) (a : Nat) :
    ∀ b, sumTo h (a * b) = sumTo (fun s => sumTo (fun r => h (r + a * s)) a) b
  | 0 => by simp [sumTo]
  | b + 1 => by
    rw [Nat.mul_succ, sumTo_append, sumTo_grid h a b]
    simp only [sumTo]
    congr 1
    apply sumTo_congr
    intro r _
    rw [Nat.add_comm]

theorem sumTo_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ n, sumTo (fun i => c * f i) n = c * sumTo f n
  | 0 => rfl
  | n + 1 => by simp only [sumTo]; rw [sumTo_mul_left c f n, Nat.mul_add]

/-! ### Euler's totient -/

/-- `φ(n)`: the number of `k < n` coprime to `n`, i.e. of units of `ℤ/n`. -/
def totient (n : Nat) : Nat := sumTo (fun k => if Nat.Coprime k n then 1 else 0) n

/-- **`φ(ab) = φ(a) φ(b)` for coprime `a, b`.** The residues `x < ab` are
    matched with the cells `r + a s` of the `a × b` grid, as in the counting
    proof of Theorem 2; a residue is a unit exactly when both of its
    remainders are, so the units fill a `φ(a) × φ(b)` block of cells. -/
theorem totient_mul {a b : Nat} (h : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    totient (a * b) = totient a * totient b := by
  let ind := fun (P : Prop) [Decidable P] => if P then 1 else 0
  let H := fun c => ind (Nat.Coprime (c % a) a) * ind (Nat.Coprime (c / a) b)
  let σ := fun x => x % a + a * (x % b)
  have hmod : ∀ r s, r < a → (r + a * s) % a = r := fun r s hr => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hdiv : ∀ r s, r < a → (r + a * s) / a = s := fun r s hr => by
    rw [Nat.add_mul_div_left r s ha, Nat.div_eq_of_lt hr, Nat.zero_add]
  -- step 1: each term of φ(ab) is H of the cell of x
  have step1 : totient (a * b) = sumTo (fun x => H (σ x)) (a * b) := by
    unfold totient
    apply sumTo_congr
    intro x _
    simp only [H, σ, ind]
    rw [hmod _ _ (Nat.mod_lt x ha), hdiv _ _ (Nat.mod_lt x ha)]
    by_cases h1 : Nat.Coprime x a <;> by_cases h2 : Nat.Coprime x b
    · rw [ite_eq_left (coprime_mul_iff.mpr ⟨h1, h2⟩),
        ite_eq_left (coprime_mod_iff.mpr h1), ite_eq_left (coprime_mod_iff.mpr h2)]
    · rw [ite_eq_right (fun c => h2 (coprime_mul_iff.mp c).2),
        ite_eq_right (fun c => h2 (coprime_mod_iff.mp c)), Nat.mul_zero]
    · rw [ite_eq_right (fun c => h1 (coprime_mul_iff.mp c).1),
        ite_eq_right (fun c => h1 (coprime_mod_iff.mp c)), Nat.zero_mul]
    · rw [ite_eq_right (fun c => h1 (coprime_mul_iff.mp c).1),
        ite_eq_right (fun c => h1 (coprime_mod_iff.mp c)), Nat.zero_mul]
  -- step 2: the cells are a rearrangement of 0, …, ab - 1
  have hlt : ∀ x, x < a * b → σ x < a * b := fun x _ =>
    cell_lt (Nat.mod_lt x ha) (Nat.mod_lt x hb)
  have hinj : ∀ x y, x < a * b → y < a * b → σ x = σ y → x = y := by
    intro x y hx hy hxy
    obtain ⟨h1, h2⟩ := cell_inj (Nat.mod_lt x ha) (Nat.mod_lt y ha) hxy
    have := crt_unique h h1 h2
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  rw [step1, sumTo_perm H (a * b) σ hlt hinj, sumTo_grid]
  -- step 3: row s contributes φ(a) · [s coprime to b]
  have row : ∀ s, sumTo (fun r => H (r + a * s)) a
      = totient a * ind (Nat.Coprime s b) := by
    intro s
    rw [Nat.mul_comm (totient a), totient, ← sumTo_mul_left]
    apply sumTo_congr
    intro r hr
    simp only [H]
    rw [hmod r s hr, hdiv r s hr, Nat.mul_comm]
  rw [sumTo_congr (fun s _ => row s), sumTo_mul_left]
  rfl

/-- Examples: φ(10) = 4 = φ(2) φ(5), φ(30) = 8 = φ(2) φ(3) φ(5); 3 is a unit
    mod 10 (3 · 7 = 21 ≡ 1) and 4 is not. -/
theorem totient_examples :
    totient 10 = 4 ∧ totient 2 = 1 ∧ totient 5 = 4 ∧ totient 30 = 8 ∧
    totient 3 = 2 ∧ totient 1 = 1 ∧ 3 * 7 % 10 = 1 ∧
    ¬ Nat.Coprime 4 10 := by
  decide +kernel


/-! ## CRT for n moduli that are not coprime

A system of congruences `x ≡ rᵢ (mod mᵢ)`, given as a list of pairs
`(mᵢ, rᵢ)`, has a solution exactly when every two of its congruences agree
modulo the gcd of their moduli, and the solution is then unique modulo the
lcm of all the moduli. For two moduli this is `crt_general`. Going from two to
`n` needs one fact about divisibility: `gcd(m, lcm(m₁, …, mₖ))` divides any
number that every `gcd(m, mᵢ)` divides. It is proved one prime power at a
time. -/

/-- `a = p ^ v p a · a'` with `p ∤ a'`. -/
theorem split_pow_v {p a : Nat} (hp : Prime p) (ha : 0 < a) :
    ∃ a', a = p ^ v p a * a' ∧ ¬ p ∣ a' := by
  have hp1 : 1 < p := by have := hp.1; omega
  obtain ⟨a', ha'⟩ := pow_v_dvd p a
  refine ⟨a', ha', fun ⟨k, hk⟩ => not_pow_succ_v_dvd hp1 a ha ⟨k, ?_⟩⟩
  rw [Nat.pow_succ, Nat.mul_assoc, ← hk]
  exact ha'

/-- A prime power dividing `lcm a b` divides `a` or `b`. -/
theorem prime_pow_dvd_lcm {p e a b : Nat} (hp : Prime p) (ha : 0 < a) (hb : 0 < b)
    (h : p ^ e ∣ Nat.lcm a b) : p ^ e ∣ a ∨ p ^ e ∣ b := by
  have hp1 : 1 < p := by have := hp.1; omega
  by_cases h1 : p ^ e ∣ a
  · exact Or.inl h1
  by_cases h2 : p ^ e ∣ b
  · exact Or.inr h2
  exfalso
  obtain ⟨i, hi⟩ : ∃ i, v p a = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, v p b = j := ⟨_, rfl⟩
  have hie : i < e := by
    apply Classical.byContradiction; intro hle
    exact h1 ((pow_dvd_iff_le_v hp1 ha).mpr (by omega))
  have hje : j < e := by
    apply Classical.byContradiction; intro hle
    exact h2 ((pow_dvd_iff_le_v hp1 hb).mpr (by omega))
  obtain ⟨a', ha', hpa⟩ := split_pow_v hp ha
  obtain ⟨b', hb', hpb⟩ := split_pow_v hp hb
  rw [hi] at ha'; rw [hj] at hb'
  -- a common multiple of a and b in which p occurs only max(i, j) times
  have hac : a ∣ p ^ (max i j) * (a' * b') := by
    rw [ha']
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (Nat.le_max_left i j))
      (Nat.dvd_mul_right a' b')
  have hbc : b ∣ p ^ (max i j) * (a' * b') := by
    rw [hb']
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (Nat.le_max_right i j))
      (Nat.dvd_mul_left b' a')
  have hc : p ^ e ∣ p ^ (max i j) * (a' * b') :=
    Nat.dvd_trans h (Nat.lcm_dvd hac hbc)
  have hcop : Nat.Coprime (p ^ e) (a' * b') :=
    Nat.Coprime.pow_left e (Nat.Coprime.mul_right
      (hp.coprime_of_not_dvd hpa) (hp.coprime_of_not_dvd hpb))
  have hle := (pow_dvd_iff_le_v hp1 (Nat.pow_pos (n := max i j) (by omega))).mp
    (hcop.dvd_of_dvd_mul_right hc)
  rw [v_pow_self hp1] at hle
  omega

/-- `d ∣ N` as soon as every prime power dividing `d` divides `N`. -/
theorem dvd_of_prime_pow_dvd {N : Nat} : ∀ {d : Nat}, 0 < d →
    (∀ p e, Prime p → p ^ e ∣ d → p ^ e ∣ N) → d ∣ N := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro hd h
  by_cases h1 : d = 1
  · subst h1; exact Nat.one_dvd N
  obtain ⟨p, hp, hpd⟩ := exists_prime_dvd d (by omega)
  have hp1 : 1 < p := by have := hp.1; omega
  obtain ⟨d', hd', hpd'⟩ := split_pow_v hp hd
  obtain ⟨i, hi⟩ : ∃ i, v p d = i := ⟨_, rfl⟩
  rw [hi] at hd'
  have hi1 : 1 ≤ i := by
    rw [← hi]; exact (pow_dvd_iff_le_v hp1 hd).mp (by rwa [Nat.pow_one])
  have hd'0 : 0 < d' := by
    apply Nat.pos_of_ne_zero; rintro rfl; rw [Nat.mul_zero] at hd'; omega
  have hpi : 2 ≤ p ^ i :=
    Nat.le_trans hp.1 (by
      have := Nat.pow_le_pow_right (by omega : 0 < p) hi1
      rwa [Nat.pow_one] at this)
  have hlt : d' < d := by
    have : 2 * d' ≤ p ^ i * d' := Nat.mul_le_mul_right d' hpi
    omega
  have hdd : d' ∣ d := ⟨p ^ i, by rw [hd', Nat.mul_comm]⟩
  have h'N : d' ∣ N :=
    ih d' hlt hd'0 (fun q e hq hqe => h q e hq (Nat.dvd_trans hqe hdd))
  have hpN : p ^ i ∣ N := h p i hp ⟨d', hd'⟩
  rw [hd']
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.Coprime.pow_left i (hp.coprime_of_not_dvd hpd')) hpN h'N

/-- Equal remainders mod `g`, as divisibility of the difference. -/
theorem nat_mod_eq_iff_dvd {r x g : Nat} :
    r % g = x % g ↔ g ∣ ((x : Int) - r).natAbs := by
  rw [← Int.ofNat_dvd_left, ← int_emod_eq_iff_dvd]
  constructor
  · intro h
    have : ((r % g : Nat) : Int) = ((x % g : Nat) : Int) := by rw [h]
    rwa [Int.natCast_emod, Int.natCast_emod] at this
  · intro h
    have : ((r % g : Nat) : Int) = ((x % g : Nat) : Int) := by
      rw [Int.natCast_emod, Int.natCast_emod]; exact h
    exact_mod_cast this

/-! ### Systems of congruences -/

/-- The lcm of the moduli of a system. -/
def lcmL : List (Nat × Nat) → Nat
  | [] => 1
  | q :: s => Nat.lcm q.1 (lcmL s)

/-- `x` solves every congruence `x ≡ r (mod m)` of the system. -/
def Solves (x : Nat) (s : List (Nat × Nat)) : Prop := ∀ q ∈ s, x % q.1 = q.2 % q.1

/-- Every two congruences agree modulo the gcd of their moduli. -/
def Compatible (s : List (Nat × Nat)) : Prop :=
  ∀ q ∈ s, ∀ q' ∈ s, q.2 % Nat.gcd q.1 q'.1 = q'.2 % Nat.gcd q.1 q'.1

theorem lcmL_pos : ∀ {s : List (Nat × Nat)}, (∀ q ∈ s, 0 < q.1) → 0 < lcmL s
  | [], _ => by simp [lcmL]
  | q :: s, h => by
    simp only [lcmL]
    exact Nat.lcm_pos (h q (by simp)) (lcmL_pos fun q' hq' => h q' (by simp [hq']))

theorem dvd_lcmL : ∀ {s : List (Nat × Nat)} {q}, q ∈ s → q.1 ∣ lcmL s
  | [], _, h => absurd h (by simp)
  | q' :: s, q, h => by
    simp only [lcmL]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (dvd_lcmL h) (Nat.dvd_lcm_right _ _)

/-- A prime power `pᵉ`, `e ≥ 1`, dividing the lcm divides one of the moduli. -/
theorem prime_pow_dvd_lcmL {p e : Nat} (hp : Prime p) (he : 0 < e) :
    ∀ {s : List (Nat × Nat)}, (∀ q ∈ s, 0 < q.1) → p ^ e ∣ lcmL s →
      ∃ q ∈ s, p ^ e ∣ q.1
  | [], _, h => by
    simp only [lcmL] at h
    have h1 := Nat.eq_one_of_dvd_one h
    have : p ≤ p ^ e := by
      have := Nat.pow_le_pow_right (by have := hp.1; omega : 0 < p) he
      rwa [Nat.pow_one] at this
    have := hp.1; omega
  | q :: s, hpos, h => by
    simp only [lcmL] at h
    have hs : ∀ q' ∈ s, 0 < q'.1 := fun q' hq' => hpos q' (by simp [hq'])
    rcases prime_pow_dvd_lcm hp (hpos q (by simp)) (lcmL_pos hs) h with h | h
    · exact ⟨q, by simp, h⟩
    · obtain ⟨q', hq', h'⟩ := prime_pow_dvd_lcmL hp he hs h
      exact ⟨q', by simp [hq'], h'⟩

/-- Any solution makes the system compatible. -/
theorem crtL_necessary {x : Nat} {s : List (Nat × Nat)} (hx : Solves x s) :
    Compatible s :=
  fun q hq q' hq' => crt_gen_necessary ⟨hx q hq, hx q' hq'⟩

/-- Solutions agree modulo the lcm of the moduli. -/
theorem crtL_unique {x y : Nat} : ∀ {s : List (Nat × Nat)},
    Solves x s → Solves y s → x % lcmL s = y % lcmL s
  | [], _, _ => by simp [lcmL, Nat.mod_one]
  | q :: s, hx, hy => by
    simp only [lcmL]
    apply determined_mod_lcm
    · exact (hx q (by simp)).trans (hy q (by simp)).symm
    · exact crtL_unique (fun q' hq' => hx q' (by simp [hq']))
        (fun q' hq' => hy q' (by simp [hq']))

/-- A compatible system with positive moduli has a solution. -/
theorem crtL_sufficient : ∀ {s : List (Nat × Nat)}, (∀ q ∈ s, 0 < q.1) →
    Compatible s → ∃ x, Solves x s
  | [], _, _ => ⟨0, fun q hq => absurd hq (by simp)⟩
  | q :: s, hpos, hc => by
    have hs : ∀ q' ∈ s, 0 < q'.1 := fun q' hq' => hpos q' (by simp [hq'])
    have hcs : Compatible s := fun a ha b hb =>
      hc a (by simp [ha]) b (by simp [hb])
    obtain ⟨x0, hx0⟩ := crtL_sufficient hs hcs
    have hm : 0 < q.1 := hpos q (by simp)
    -- the new congruence agrees with x0 modulo gcd(m, lcm of the others)
    have key : q.2 % Nat.gcd q.1 (lcmL s) = x0 % Nat.gcd q.1 (lcmL s) := by
      rw [nat_mod_eq_iff_dvd]
      apply dvd_of_prime_pow_dvd (Nat.gcd_pos_of_pos_left _ hm)
      intro p e hp hpe
      rcases Nat.eq_zero_or_pos e with he | he
      · rw [he, Nat.pow_zero]; exact Nat.one_dvd _
      obtain ⟨q', hq', hdq⟩ := prime_pow_dvd_lcmL hp he hs
        (Nat.dvd_trans hpe (Nat.gcd_dvd_right _ _))
      have hpg : p ^ e ∣ Nat.gcd q.1 q'.1 :=
        Nat.dvd_gcd (Nat.dvd_trans hpe (Nat.gcd_dvd_left _ _)) hdq
      apply Nat.dvd_trans hpg
      rw [← nat_mod_eq_iff_dvd]
      have h1 := hc q (by simp) q' (by simp [hq'])
      have h2 : x0 % Nat.gcd q.1 q'.1 = q'.2 % Nat.gcd q.1 q'.1 := by
        rw [← Nat.mod_mod_of_dvd x0 (Nat.gcd_dvd_right q.1 q'.1), hx0 q' hq',
          Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)]
      rw [h1, h2]
    obtain ⟨y, -, hy1, hy2⟩ := crt_gen_sufficient hm (lcmL_pos hs) key
    refine ⟨y, fun q' hq' => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact hy1
    · have hd := dvd_lcmL hq'
      rw [← Nat.mod_mod_of_dvd y hd, hy2, Nat.mod_mod_of_dvd x0 hd, hx0 q' hq']

/-- **CRT for any n moduli.** A system of congruences with positive moduli is
    solvable exactly when every two congruences agree modulo the gcd of their
    moduli; the solution is then unique modulo the lcm of all the moduli. -/
theorem crt_general_list {s : List (Nat × Nat)} (hpos : ∀ q ∈ s, 0 < q.1) :
    ((∃ x, Solves x s) ↔ Compatible s) ∧
    (∀ x y, Solves x s → Solves y s → x % lcmL s = y % lcmL s) :=
  ⟨⟨fun ⟨_, hx⟩ => crtL_necessary hx, crtL_sufficient hpos⟩,
    fun _ _ hx hy => crtL_unique hx hy⟩

/-- Examples. Moduli 4, 6, 10 share factors: x ≡ 1, 3, 5 is solved by 45,
    unique mod lcm 60. x ≡ 1, 3, 1 (mod 4, 6, 9) has no solution: 3 and 1
    differ mod gcd(6, 9) = 3. -/
theorem crt_general_list_examples :
    Solves 45 [(4, 1), (6, 3), (10, 5)] ∧ lcmL [(4, 1), (6, 3), (10, 5)] = 60 ∧
    ¬ ∃ x, Solves x [(4, 1), (6, 3), (9, 1)] := by
  refine ⟨by unfold Solves; decide, by decide, fun h => ?_⟩
  have := crtL_necessary h.choose_spec (6, 3) (by simp) (9, 1) (by simp)
  exact absurd this (by decide)


/-! ## Units as a group isomorphism (ℤ/ab)× ≅ (ℤ/a)× × (ℤ/b)×

`UnitsMod n` is the group of units of `ℤ/n`: the residues `x < n` coprime to
`n`, multiplied mod `n`. (Each has an inverse, by `unit_iff_coprime`.) A
`FinUnitsIso n a b` bundles a bijection between `UnitsMod n` and
`UnitsMod a × UnitsMod b` that respects `×` and `1`. `crtUnitsIso` builds
one for coprime `a, b` by restricting `crtIso`. -/

/-- The units of `ℤ/n`: residues coprime to `n`. -/
def UnitsMod (n : Nat) : Type := { x : Fin n // Nat.Coprime x.val n }

/-- Multiplication of units: the product mod `n` is again a unit. -/
def UnitsMod.mul {n : Nat} (x y : UnitsMod n) : UnitsMod n :=
  ⟨x.1 * y.1, by
    show Nat.Coprime ((x.1.val * y.1.val) % n) n
    exact coprime_mod_iff.mpr
      (Nat.Coprime.mul_right x.2.symm y.2.symm).symm⟩

/-- Every unit has an inverse among the units. -/
theorem UnitsMod.inv_exists {n : Nat} (x : UnitsMod n) :
    ∃ y : UnitsMod n, (UnitsMod.mul x y).1.val = 1 % n := by
  have hn : 0 < n := by have := x.1.isLt; omega
  refine ⟨⟨⟨modInv x.1.val n % n, Nat.mod_lt _ hn⟩, ?_⟩, ?_⟩
  · show Nat.Coprime (modInv x.1.val n % n) n
    rw [coprime_mod_iff]
    have hu : ∃ y, modInv x.1.val n * y % n = 1 % n :=
      ⟨x.1.val, by rw [Nat.mul_comm]; exact modInv_spec x.2 hn⟩
    exact (unit_iff_coprime hn).mp hu
  · show (x.1.val * (modInv x.1.val n % n)) % n = 1 % n
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact modInv_spec x.2 hn

structure FinUnitsIso (n a b : Nat) where
  toFun : UnitsMod n → UnitsMod a × UnitsMod b
  invFun : UnitsMod a × UnitsMod b → UnitsMod n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ p, toFun (invFun p) = p
  map_mul : ∀ x y, toFun (UnitsMod.mul x y)
    = (UnitsMod.mul (toFun x).1 (toFun y).1, UnitsMod.mul (toFun x).2 (toFun y).2)
  map_one : ∀ x : UnitsMod n, x.1.val = 1 % n →
    (toFun x).1.1.val = 1 % a ∧ (toFun x).2.1.val = 1 % b

/-- **CRT for units, as one group isomorphism** `(ℤ/ab)× ≅ (ℤ/a)× × (ℤ/b)×`,
    for coprime `a, b > 0`: `crtIso` restricted to the units. -/
def crtUnitsIso {a b : Nat} (h : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    FinUnitsIso (a * b) a b where
  toFun x :=
    (⟨((crtIso h ha hb).toFun x.1).1, by
        show Nat.Coprime (x.1.val % a) a
        exact coprime_mod_iff.mpr (coprime_mul_iff.mp x.2).1⟩,
     ⟨((crtIso h ha hb).toFun x.1).2, by
        show Nat.Coprime (x.1.val % b) b
        exact coprime_mod_iff.mpr (coprime_mul_iff.mp x.2).2⟩)
  invFun p :=
    ⟨(crtIso h ha hb).invFun (p.1.1, p.2.1), by
      show Nat.Coprime (crt a b p.1.1.val p.2.1.val) (a * b)
      rw [coprime_mul_iff, ← coprime_mod_iff (a := a), ← coprime_mod_iff (a := b),
        crt_mod_left _ _ h ha hb, crt_mod_right _ _ h ha hb,
        Nat.mod_eq_of_lt p.1.1.isLt, Nat.mod_eq_of_lt p.2.1.isLt]
      exact ⟨p.1.2, p.2.2⟩⟩
  left_inv x := Subtype.ext ((crtIso h ha hb).left_inv x.1)
  right_inv p := by
    have e := (crtIso h ha hb).right_inv (p.1.1, p.2.1)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e))
      (Subtype.ext (congrArg Prod.snd e))
  map_mul x y := by
    have e := (crtIso h ha hb).map_mul x.1 y.1
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e))
      (Subtype.ext (congrArg Prod.snd e))
  map_one x hx := (crtIso h ha hb).map_one x.1 hx

/-- A units isomorphism is a bijection. -/
theorem FinUnitsIso.bijective {n a b : Nat} (e : FinUnitsIso n a b) :
    (∀ x y, e.toFun x = e.toFun y → x = y) ∧ (∀ p, ∃ x, e.toFun x = p) :=
  ⟨fun x y hxy => by rw [← e.left_inv x, hxy, e.left_inv],
    fun p => ⟨e.invFun p, e.right_inv p⟩⟩

/-- Example in (ℤ/10)× ≅ (ℤ/2)× × (ℤ/5)×: 3 ↦ (1, 3), 7 ↦ (1, 2), and
    3 · 7 = 21 ≡ 1 ↦ (1, 1) = (1 · 1, 3 · 2 mod 5). -/
theorem crtUnitsIso_example :
    let e := crtUnitsIso (a := 2) (b := 5) (by decide) (by decide) (by decide)
    let u3 : UnitsMod (2 * 5) := ⟨⟨3, by decide⟩, by decide⟩
    let u7 : UnitsMod (2 * 5) := ⟨⟨7, by decide⟩, by decide⟩
    (e.toFun u3).1.1.val = 1 ∧ (e.toFun u3).2.1.val = 3 ∧
    (e.toFun u7).2.1.val = 2 ∧ (UnitsMod.mul u3 u7).1.val = 1 ∧
    (e.toFun (UnitsMod.mul u3 u7)).2.1.val = 1 := by
  decide +kernel


/-! ## The n-moduli CRT for indexed families

Families `m : Fin k → ℕ`, read off from the list versions via `List.ofFn`. -/

/-- The product `∏ i, m i` of a family of moduli. -/
def prodFin {k : Nat} (m : Fin k → Nat) : Nat := prod (List.ofFn m)

theorem pairwise_ofFn {k : Nat} {m : Fin k → Nat}
    (hp : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) :
    (List.ofFn m).Pairwise Nat.Coprime := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact hp _ _ (fun h => by simp [Fin.ext_iff] at h; omega)

theorem pos_ofFn {k : Nat} {m : Fin k → Nat} (hpos : ∀ i, 0 < m i) :
    ∀ n ∈ List.ofFn m, 0 < n := by
  intro n hn
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
  exact hpos i

/-- **Theorem 4 for families.** For pairwise coprime positive moduli
    `m : Fin k → ℕ` and any remainders `r`, there is exactly one residue below
    `∏ i, m i` with remainder `r i` modulo each `m i`; `crtList` computes it. -/
theorem crtFin {k : Nat} (m r : Fin k → Nat)
    (hp : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) (hpos : ∀ i, 0 < m i) :
    (crtList (List.ofFn m) (List.ofFn r) < prodFin m ∧
      ∀ i, crtList (List.ofFn m) (List.ofFn r) % m i = r i % m i) ∧
    (∀ x y, (∀ i, x % m i = y % m i) → x % prodFin m = y % prodFin m) := by
  have hp' := pairwise_ofFn hp
  have hpos' := pos_ofFn hpos
  refine ⟨⟨crtList_lt hpos', fun i => ?_⟩, fun x y hxy => ?_⟩
  · have := crtList_mod (rs := List.ofFn r) hp' hpos' (by simp) i.val (by simp)
    simpa [List.getElem_ofFn] using this
  · apply crtList_unique hp'
    intro n hn
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
    exact hxy i

/-- **CRT for families, moduli not necessarily coprime.** The congruences
    `x ≡ r i (mod m i)` have a common solution exactly when every two agree
    modulo `gcd (m i) (m j)`; solutions then agree modulo the lcm of the
    moduli. -/
theorem crt_general_fin {k : Nat} (m r : Fin k → Nat) (hpos : ∀ i, 0 < m i) :
    ((∃ x, ∀ i, x % m i = r i % m i) ↔
      ∀ i j, r i % Nat.gcd (m i) (m j) = r j % Nat.gcd (m i) (m j)) ∧
    (∀ x y, (∀ i, x % m i = r i % m i) → (∀ i, y % m i = r i % m i) →
      x % lcmL (List.ofFn fun i => (m i, r i))
        = y % lcmL (List.ofFn fun i => (m i, r i))) := by
  let s := List.ofFn fun i => (m i, r i)
  have hsolves : ∀ x, Solves x s ↔ ∀ i, x % m i = r i % m i := by
    intro x
    constructor
    · intro h i
      exact h (m i, r i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · intro h q hq
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      exact h i
  have hcompat : Compatible s ↔
      ∀ i j, r i % Nat.gcd (m i) (m j) = r j % Nat.gcd (m i) (m j) := by
    constructor
    · intro h i j
      exact h (m i, r i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
        (m j, r j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    · intro h q hq q' hq'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq'
      exact h i j
  have hpos' : ∀ q ∈ s, 0 < q.1 := by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hpos i
  obtain ⟨h1, h2⟩ := crt_general_list hpos'
  refine ⟨?_, fun x y hx hy => h2 x y ((hsolves x).mpr hx) ((hsolves y).mpr hy)⟩
  rw [← hcompat, ← h1]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, (hsolves x).mpr hx⟩,
    fun ⟨x, hx⟩ => ⟨x, (hsolves x).mp hx⟩⟩

/-- Example: the family `m = (2, 3, 5)`, `r = (1, 2, 2)` gives 17 < 30. -/
theorem crtFin_example :
    crtList (List.ofFn fun i : Fin 3 => [2, 3, 5][i])
      (List.ofFn fun i : Fin 3 => [1, 2, 2][i]) = 17 ∧
    prodFin (fun i : Fin 3 => [2, 3, 5][i]) = 30 := by
  decide +kernel

/-! ## Integer moduli, and n integer congruences

`x % a` depends only on `|a|`, so Theorem 2 holds for nonzero integer moduli. -/

/-- `x % a = x % |a|` for integers. -/
theorem emod_natAbs (x a : Int) : x % (a.natAbs : Int) = x % a := by
  rcases Int.natAbs_eq a with h | h
  · conv => rhs; rw [h]
  · conv => rhs; rw [h, Int.emod_neg]

/-- **Theorem 2 for integer moduli.** For nonzero integers `a, b` with
    `gcd(a, b) = 1`, any integer remainders are reached by some `x`, and two
    integers with the same remainders agree modulo `a b`. -/
theorem crt_int_moduli {a b : Int} (h : Nat.Coprime a.natAbs b.natAbs)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ r s : Int, ∃ x : Int, x % a = r % a ∧ x % b = s % b) ∧
    (∀ x y : Int, x % a = y % a → x % b = y % b → x % (a * b) = y % (a * b)) := by
  have ha' : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hb' : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  refine ⟨fun r s => ?_, fun x y hx hy => ?_⟩
  · obtain ⟨x, -, -, hx1, hx2⟩ := crt_int_exists h ha' hb' r s
    refine ⟨x, ?_, ?_⟩
    · rw [← emod_natAbs x a, ← emod_natAbs r a]; exact hx1
    · rw [← emod_natAbs x b, ← emod_natAbs s b]; exact hx2
  · rw [← emod_natAbs x a, ← emod_natAbs y a] at hx
    rw [← emod_natAbs x b, ← emod_natAbs y b] at hy
    have := crt_int_unique h hx hy
    rw [← emod_natAbs x (a * b), ← emod_natAbs y (a * b), Int.natAbs_mul]
    exact_mod_cast this

/-- n integer congruences `x ≡ rᵢ (mod mᵢ)`: a list of pairs `(mᵢ, rᵢ)` with
    natural-number moduli and integer remainders. -/
theorem crtListInt_exists : ∀ {s : List (Nat × Int)},
    (s.map (·.1)).Pairwise Nat.Coprime → (∀ q ∈ s, 0 < q.1) →
    ∃ x : Int, ∀ q ∈ s, x % (q.1 : Int) = q.2 % (q.1 : Int)
  | [], _, _ => ⟨0, fun q hq => absurd hq (by simp)⟩
  | q :: s, hp, hpos => by
    rw [List.map_cons, List.pairwise_cons] at hp
    have hs : ∀ q' ∈ s, 0 < q'.1 := fun q' hq' => hpos q' (by simp [hq'])
    obtain ⟨x0, hx0⟩ := crtListInt_exists hp.2 hs
    have hM : 0 < prod (s.map (·.1)) := prod_pos (by
      intro n hn
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hn
      exact hs q' hq')
    obtain ⟨x, -, -, hx1, hx2⟩ :=
      crt_int_exists (coprime_prod hp.1) (hpos q (by simp)) hM q.2 x0
    refine ⟨x, fun q' hq' => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact hx1
    · have hd : ((q'.1 : Nat) : Int) ∣ ((prod (s.map (·.1)) : Nat) : Int) :=
        Int.natCast_dvd_natCast.mpr
          (crtList_exists.dvd_prod (List.mem_map.mpr ⟨q', hq', rfl⟩))
      rw [← Int.emod_emod_of_dvd x hd, hx2, Int.emod_emod_of_dvd x0 hd, hx0 q' hq']

/-- Integer solutions of n coprime congruences agree modulo the product. -/
theorem crtListInt_unique {x y : Int} : ∀ {s : List (Nat × Int)},
    (s.map (·.1)).Pairwise Nat.Coprime →
    (∀ q ∈ s, x % (q.1 : Int) = y % (q.1 : Int)) →
    x % ((prod (s.map (·.1)) : Nat) : Int) = y % ((prod (s.map (·.1)) : Nat) : Int)
  | [], _, _ => by simp [prod]
  | q :: s, hp, h => by
    rw [List.map_cons, List.pairwise_cons] at hp
    simp only [List.map_cons, prod]
    exact crt_int_unique (coprime_prod hp.1) (h q (by simp))
      (crtListInt_unique hp.2 fun q' hq' => h q' (by simp [hq']))

/-- Examples: 17 and 2 agree modulo -3 and modulo 5, hence modulo -15; and 17
    solves x ≡ -1, 2, 2 (mod 2, 3, 5). -/
theorem crt_int_moduli_example :
    (17 : Int) % (-3) = 2 % (-3) ∧ (17 : Int) % 5 = 2 % 5 ∧
    (17 : Int) % (-15) = 2 % (-15) ∧
    (17 : Int) % 2 = (-1) % 2 ∧ (17 : Int) % 3 = 2 % 3 := by
  decide

end CRTPairing
