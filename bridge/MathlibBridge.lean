/-
  Bridge between CRT.lean and Mathlib.

  STATUS: compiled and checked against Mathlib v4.36.0 (Lean 4.36.0), with
  no `sorry` and only the standard axioms. CRT.lean itself needs no Mathlib.

  To check it (downloads Mathlib v4.36.0 and its prebuilt cache, several GB):
      cd bridge
      lake exe cache get
      lake build
  The first build takes several minutes (it loads all of Mathlib).

  What it shows: the definitions in CRT.lean agree with Mathlib's, so that
  Mathlib users can apply the paper's results, including Theorems 5 and 6.

    CRT.lean                      Mathlib
    `Prime p`                     `Nat.Prime p`                 `prime_iff`
    `v p m`                       `multiplicity`, `padicValNat` `v_eq_multiplicity`,
                                                                `v_eq_padicValNat`
    `prod ps`                     `ps.prod`                     `prod_eq`
    `totient n`                   `Nat.totient n`               `totient_eq`
    `crt a b r s`                 `Nat.chineseRemainder`        `crt_eq_chineseRemainder`
    `crtIso`                      `ZMod.chineseRemainder`       `crtIso_eq_chineseRemainder`
    `crtList`                     `Nat.chineseRemainderOfList`  `crtList_eq_chineseRemainderOfList`
    integer CRT                   `Int.ModEq` (`[ZMOD m]`)      `crt_int_modEq`, `crtListInt_modEq`
    `crtPiIso`                    `ZMod.prodEquivPi`            `crtPiIso_eq_prodEquivPi`
    `crtUnitsIso`, `UnitsMod`     `(ZMod n)ˣ`, `prodUnits`      `crtUnitsIso_eq_prodUnits`,
                                                                `unitsMod_iff_isUnit`
    `crt_general_list`            `Nat.ModEq`,                  `crt_general_modEq`,
                                  `Nat.chineseRemainder'`       `chineseRemainder'_solves`
    `g (2k+1)`                    `(2k+1)‼`                     `g_odd_eq_doubleFactorial`
    factorisation                 `Nat.primeFactorsList`        `perm_primeFactorsList`
    `sumTo`, `prodTo`             `∑`, `∏` over `Finset.range`  `sumTo_eq`, `prodTo_eq`
    `oddLcm x`                    `Finset.lcm` of odd numbers   `oddLcm_eq`
    `R x`                         `∏` over odd primes           `R_eq`
    Theorem 5                     in Finset terms               `theorem5`
    Theorem 6 (jump rule)         stated with `Nat.Prime`       `R_jump_iff_natPrime`
    Theorem 6                     in Finset terms               `theorem6`
    a prime always waits          Bertrand's postulate          `exists_waiting_prime`,
      (CRT.lean checks x < 10⁴)   (`Nat.exists_prime_lt_and_le_two_mul`) `waitingCount_pos`,
                                                                `primeCountR_lt_oddPrimeCount`

  Mathlib contributions (in preparation, not yet submitted). The proofs in this file
  rely on CRT.lean, which Mathlib cannot import. Several of the results translated here
  are not in Mathlib, so they have also been rewritten as proposed Mathlib
  additions with new, self-contained proofs (see README.md in this folder):

    Bridge theorem                Proposed Mathlib theorem
    `crt_general_modEq`           `Nat.exists_modEq_list_iff`,
                                  `Nat.exists_modEq_finset_iff`
    `theorem5`                    `Nat.prod_filter_odd_eq_lcm_mul_oddProdLcmRatio`
    `theorem6`                    `Nat.oddProdLcmRatio_succ_ne_iff`
    `exists_waiting_prime`        `Nat.exists_prime_odd_div_three_lt_le`
    `primeCountR_lt_oddPrimeCount` `Nat.card_primeFactors_oddProdLcmRatio_lt`
    (Theorems 7, 8 and the rest of 9 are added there as
     `Nat.Prime.dvd_oddProdLcmRatio_iff`, `Nat.primeFactors_oddProdLcmRatio`,
     `Nat.primeFactors_oddProdLcmRatio_three_mul`, `Nat.card_filter_prime_odd_eq`.)

  They target current Mathlib `master`, not the v4.36.0 used here. If they are
  merged, these bridge theorems could be derived from the Mathlib ones.
-/

import Mathlib
import CRT

namespace CRTPairing.Bridge

open CRTPairing
open scoped Nat

/-! ## Primes and exponents -/

/-- `Prime` in CRT.lean is Mathlib's `Nat.Prime`. -/
theorem prime_iff (p : ℕ) : CRTPairing.Prime p ↔ Nat.Prime p := by
  rw [Nat.prime_def_lt']
  unfold CRTPairing.Prime
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmp => h m hmp hm⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun d hdp hd => h d hd hdp⟩

/-- The exponent `v p m` in CRT.lean is Mathlib's `multiplicity p m`. -/
theorem v_eq_multiplicity {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) :
    v p m = multiplicity p m := by
  apply le_antisymm
  · exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hm.ne').mp (pow_v_dvd p m)
  · exact (pow_dvd_iff_le_v hp.one_lt hm).mp (pow_multiplicity_dvd p m)

/-- The exponent `v p m` in CRT.lean is Mathlib's `padicValNat p m`. -/
theorem v_eq_padicValNat {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m) :
    v p m = padicValNat p m := by
  rw [v_eq_multiplicity hp hm, Nat.padicValNat_def]

/-! ## Products, factorisation and the totient -/

/-- `prod` in CRT.lean is `List.prod`. -/
theorem prod_eq : ∀ ps : List ℕ, CRTPairing.prod ps = ps.prod
  | [] => rfl
  | p :: ps => by simp [CRTPairing.prod, prod_eq ps]

/-- A list of primes with product `n` is a rearrangement of Mathlib's
    `Nat.primeFactorsList n`. -/
theorem perm_primeFactorsList {ps : List ℕ} {n : ℕ}
    (hps : ∀ p ∈ ps, CRTPairing.Prime p) (h : CRTPairing.prod ps = n) :
    ps.Perm n.primeFactorsList := by
  rw [prod_eq] at h
  exact Nat.primeFactorsList_unique h fun p hp => (prime_iff p).mp (hps p hp)

/-- A sum of 0/1 terms counts the elements of a filtered range. -/
theorem sumTo_ite_eq_card (P : ℕ → Prop) [DecidablePred P] :
    ∀ m, sumTo (fun k => if P k then 1 else 0) m = ((Finset.range m).filter P).card
  | 0 => by simp [sumTo]
  | m + 1 => by
    rw [sumTo, sumTo_ite_eq_card P m, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

/-- `totient` in CRT.lean is Mathlib's `Nat.totient`. -/
theorem totient_eq (n : ℕ) : CRTPairing.totient n = Nat.totient n := by
  rw [CRTPairing.totient, sumTo_ite_eq_card, Nat.totient]
  congr 1
  ext k
  simp [Nat.coprime_comm]

/-- So `totient_mul` gives Mathlib's `Nat.totient_mul` again, by the paper's
    counting. -/
example {a b : ℕ} (h : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    Nat.totient (a * b) = Nat.totient a * Nat.totient b := by
  rw [← totient_eq, ← totient_eq, ← totient_eq]
  exact totient_mul h ha hb

/-! ## The Chinese remainder theorem -/

/-- `crt a b r s` is the value of Mathlib's `Nat.chineseRemainder`. -/
theorem crt_eq_chineseRemainder {a b : ℕ} (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) (r s : ℕ) :
    crt a b r s = (Nat.chineseRemainder h r s : ℕ) := by
  have hk := (Nat.chineseRemainder h r s).2
  exact (crt_eq_of_mod h ha hb
    (Nat.chineseRemainder_lt_mul h r s ha.ne' hb.ne') hk.1 hk.2).symm

/-- `crtIso` agrees with Mathlib's ring isomorphism `ZMod.chineseRemainder`:
    both send `x` to its remainders mod `a` and mod `b`. -/
theorem crtIso_eq_chineseRemainder {a b : ℕ} (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) (x : Fin (a * b)) :
    ZMod.chineseRemainder h (x.val : ZMod (a * b))
      = ((((crtIso h ha hb).toFun x).1.val : ZMod a),
         (((crtIso h ha hb).toFun x).2.val : ZMod b)) := by
  show ZMod.chineseRemainder h (x.val : ZMod (a * b))
    = (((x.val % a : ℕ) : ZMod a), ((x.val % b : ℕ) : ZMod b))
  rw [ZMod.natCast_mod, ZMod.natCast_mod]
  ext <;> simp [ZMod.chineseRemainder]

/-! ## Section 13 in Mathlib terms -/

/-- The odd product `g(2k+1) = 1 · 3 ⋯ (2k+1)` is the double factorial. -/
theorem oddProd_eq_doubleFactorial : ∀ k : ℕ, oddProd k = (2 * k + 1)‼
  | 0 => rfl
  | k + 1 => by
    rw [oddProd, oddProd_eq_doubleFactorial k,
      show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Nat.doubleFactorial_add_two]
    ring

theorem g_odd_eq_doubleFactorial (k : ℕ) : g (2 * k + 1) = (2 * k + 1)‼ := by
  have hg : g (2 * k + 1) = oddProd k := by
    simp only [g]; congr 1; omega
  rw [hg, oddProd_eq_doubleFactorial]

/-! ## Theorem 5 in Mathlib terms -/

/-- `sumTo f n` is `∑ i ∈ range n, f i`. -/
theorem sumTo_eq (f : ℕ → ℕ) : ∀ n, sumTo f n = ∑ i ∈ Finset.range n, f i
  | 0 => by simp [sumTo]
  | n + 1 => by rw [sumTo, sumTo_eq f n, Finset.sum_range_succ]

/-- `prodTo f n` is `∏ i ∈ range n, f i`. -/
theorem prodTo_eq (f : ℕ → ℕ) : ∀ n, prodTo f n = ∏ i ∈ Finset.range n, f i
  | 0 => by simp [prodTo]
  | n + 1 => by rw [prodTo, prodTo_eq f n, Finset.prod_range_succ]

/-- `OddPrime` in CRT.lean is "a prime other than 2" in Mathlib's terms. -/
theorem oddPrime_iff (p : ℕ) : OddPrime p ↔ Nat.Prime p ∧ p % 2 = 1 := by
  unfold OddPrime; rw [prime_iff]

/-- `L(x) = oddLcm x` is the `Finset.lcm` of the odd numbers `≤ x`. -/
theorem oddLcm_eq : ∀ x, oddLcm x = ((Finset.range (x + 1)).filter Odd).lcm id
  | 0 => by decide
  | x + 1 => by
    have ih := oddLcm_eq x
    rw [oddLcm, Finset.range_add_one, Finset.filter_insert]
    by_cases h : (x + 1) % 2 = 1
    · have ho : Odd (x + 1) := Nat.odd_iff.mpr h
      rw [ite_eq_left h, ite_eq_left ho, Finset.lcm_insert, ← ih]
      exact Nat.lcm_comm _ _
    · have ho : ¬ Odd (x + 1) := fun ho => h (Nat.odd_iff.mp ho)
      rw [ite_eq_right h, ite_eq_right ho, ← ih]

/-- `e_P(x)` as a `Finset` sum: `Σ_{i ≥ 1} max(N_i − 1, 0)` with
    `N_i = ⌊(⌊x/Pⁱ⌋ + 1)/2⌋`, terms with `i > x` being `0`. -/
theorem e_eq (p x : ℕ) :
    e p x = ∑ i ∈ Finset.range x, ((x / p ^ (i + 1) + 1) / 2 - 1) := by
  rw [e, sumTo_eq]; rfl

/-- `R(x)` is the product of `P ^ e_P(x)` over the odd primes `P ≤ x`. -/
theorem R_eq (x : ℕ) :
    R x = ∏ p ∈ (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ p % 2 = 1),
      p ^ e p x := by
  rw [R, prodTo_eq, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : OddPrime p
  · rw [ite_eq_left h, ite_eq_left ((oddPrime_iff p).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((oddPrime_iff p).mpr h'))]

/-- `g(x)` is the product of the odd numbers `≤ x`, as a `Finset` product. -/
theorem g_eq_prod_odd : ∀ x, g x = ∏ k ∈ (Finset.range (x + 1)).filter Odd, k
  | 0 => by decide
  | x + 1 => by
    have ih := g_eq_prod_odd x
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : (x + 1) % 2 = 1
    · -- x + 1 is odd: g gains the factor x + 1
      have ho : Odd (x + 1) := Nat.odd_iff.mpr h
      rw [ite_eq_left ho, Finset.prod_insert (by simp), ← ih]
      obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
      cases k with
      | zero => decide
      | succ k =>
        have h1 : g (2 * (k + 1) + 1) = oddProd (k + 1) := by
          simp only [g]; congr 1; omega
        have h2 : g (2 * (k + 1)) = oddProd k := by
          simp only [g]; congr 1; omega
        rw [h1, h2, oddProd]; ring
    · -- x + 1 is even: g is unchanged
      have ho : ¬ Odd (x + 1) := fun ho => h (Nat.odd_iff.mp ho)
      rw [ite_eq_right ho, ← ih]
      simp only [g]; congr 1; omega

/-- **Theorem 5 in Mathlib terms.** The product of the odd numbers up to `x`
    is their lcm times `∏ P ^ e_P(x)` over the odd primes `P ≤ x`, with
    `e_P(x) = Σ_{i ≥ 1} max(⌊(⌊x/Pⁱ⌋ + 1)/2⌋ − 1, 0)`. -/
theorem theorem5 (x : ℕ) :
    ∏ k ∈ (Finset.range (x + 1)).filter Odd, k
      = ((Finset.range (x + 1)).filter Odd).lcm id *
        ∏ p ∈ (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ p % 2 = 1),
          p ^ (∑ i ∈ Finset.range x, ((x / p ^ (i + 1) + 1) / 2 - 1)) := by
  rw [← g_eq_prod_odd, g_eq_oddLcm_mul_R, oddLcm_eq, R_eq]
  simp only [e_eq]

/-- **Theorem 6 with Mathlib's primes.** The ratio `R(x) = g(x)/L(x)` changes
    from `x` to `x + 1` exactly when `x + 1` is an odd composite number. -/
theorem R_jump_iff_natPrime (x : ℕ) :
    R (x + 1) ≠ R x ↔ ((x + 1) % 2 = 1 ∧ 1 < x + 1 ∧ ¬ Nat.Prime (x + 1)) := by
  rw [R_jump_iff, prime_iff]

/-- The ratio `g(x)/L(x)` written in Mathlib terms only:
    `∏ P ^ e_P(x)` over the odd primes `P ≤ x`. -/
def ratio (x : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ p % 2 = 1),
    p ^ (∑ i ∈ Finset.range x, ((x / p ^ (i + 1) + 1) / 2 - 1))

theorem ratio_eq_R (x : ℕ) : ratio x = R x := by
  rw [ratio, R_eq]
  simp only [e_eq]

/-- Theorem 5 with the ratio named: `∏ odd k ≤ x = lcm · ratio x`. -/
theorem theorem5' (x : ℕ) :
    ∏ k ∈ (Finset.range (x + 1)).filter Odd, k
      = ((Finset.range (x + 1)).filter Odd).lcm id * ratio x := by
  rw [ratio_eq_R, ← oddLcm_eq, ← g_eq_prod_odd, g_eq_oddLcm_mul_R]

/-- **Theorem 6 in Mathlib terms.** The ratio changes from `x` to `x + 1`
    exactly when `x + 1` is an odd composite number. -/
theorem theorem6 (x : ℕ) :
    ratio (x + 1) ≠ ratio x ↔ (Odd (x + 1) ∧ 1 < x + 1 ∧ ¬ Nat.Prime (x + 1)) := by
  rw [ratio_eq_R, ratio_eq_R, R_jump_iff_natPrime, Nat.odd_iff]

/-! ## Theorem 4 as one ring isomorphism: `crtPiIso` and `ZMod.prodEquivPi` -/

/-- A pairwise coprime list gives a pairwise coprime family `i ↦ ms[i]`. -/
theorem pairwise_coprime_get {ms : List ℕ} (hp : ms.Pairwise Nat.Coprime) :
    Pairwise (Function.onFun Nat.Coprime fun i : Fin ms.length => ms[i]) := by
  intro i j hij
  show Nat.Coprime ms[i] ms[j]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact List.pairwise_iff_getElem.mp hp _ _ _ _ h
  · exact (List.pairwise_iff_getElem.mp hp _ _ _ _ h).symm

/-- `prod ms` is Mathlib's `∏ i, ms[i]`. -/
theorem prod_eq_prod_get (ms : List ℕ) :
    CRTPairing.prod ms = ∏ i : Fin ms.length, ms[i] := by
  rw [prod_eq, ← List.prod_ofFn]
  simp only [Fin.getElem_fin, List.ofFn_getElem]

/-- `crtPiIso` agrees with Mathlib's ring isomorphism
    `ZMod.prodEquivPi : ZMod (∏ i, mᵢ) ≃+* Π i, ZMod mᵢ`: both send `x` to its
    remainders modulo every `mᵢ`. -/
theorem crtPiIso_eq_prodEquivPi {ms : List ℕ} (hp : ms.Pairwise Nat.Coprime)
    (hpos : ∀ m ∈ ms, 0 < m) (x : Fin (CRTPairing.prod ms)) (i : Fin ms.length) :
    ZMod.prodEquivPi (fun i : Fin ms.length => ms[i]) (pairwise_coprime_get hp)
        (x.val : ZMod (∏ i : Fin ms.length, ms[i])) i
      = (((crtPiIso hp hpos).toFun x i).val : ZMod ms[i]) := by
  rw [ZMod.prodEquivPi_apply, ZMod.castHom_apply,
    ZMod.cast_natCast (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))]
  show (x.val : ZMod ms[i]) = ((x.val % ms[i] : ℕ) : ZMod ms[i])
  rw [ZMod.natCast_mod]

/-! ## Units: `crtUnitsIso` and `(ZMod n)ˣ` -/

/-- `UnitsMod n` holds exactly the `x` that are units of `ZMod n`. -/
theorem unitsMod_iff_isUnit (x n : ℕ) :
    Nat.Coprime x n ↔ IsUnit (x : ZMod n) :=
  (ZMod.isUnit_iff_coprime x n).symm

/-- `crtUnitsIso` agrees with Mathlib's units isomorphism
    `(ZMod (a b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ`, made from `ZMod.chineseRemainder`
    and `MulEquiv.prodUnits`: both send a unit `u` to its remainders. -/
theorem crtUnitsIso_eq_prodUnits {a b : ℕ} (h : Nat.Coprime a b)
    (ha : 0 < a) (hb : 0 < b) (u : UnitsMod (a * b)) :
    let U : (ZMod (a * b))ˣ := ZMod.unitOfCoprime u.1.val u.2
    let V := MulEquiv.prodUnits
      (Units.map (ZMod.chineseRemainder h).toRingHom.toMonoidHom U)
    ((V.1 : ZMod a), (V.2 : ZMod b))
      = ((((crtUnitsIso h ha hb).toFun u).1.1.val : ZMod a),
         (((crtUnitsIso h ha hb).toFun u).2.1.val : ZMod b)) := by
  intro U V
  have key := crtIso_eq_chineseRemainder h ha hb u.1
  simp only [V, U, MulEquiv.prodUnits, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    MonoidHom.prod_apply, Units.coe_map, MonoidHom.coe_fst, MonoidHom.coe_snd,
    ZMod.coe_unitOfCoprime, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [key]
  rfl

/-! ## CRT for n moduli, not necessarily coprime, in `Nat.ModEq` terms -/

/-- `Solves x s` is a list of Mathlib congruences `x ≡ r [MOD m]`. -/
theorem solves_iff (x : ℕ) (s : List (ℕ × ℕ)) :
    Solves x s ↔ ∀ q ∈ s, x ≡ q.2 [MOD q.1] := Iff.rfl

/-- `Compatible s`: every two remainders agree modulo the gcd of their moduli. -/
theorem compatible_iff (s : List (ℕ × ℕ)) :
    Compatible s ↔ ∀ q ∈ s, ∀ q' ∈ s, q.2 ≡ q'.2 [MOD Nat.gcd q.1 q'.1] := Iff.rfl

/-- `lcmL s` is the lcm of the moduli, as a `List.foldr`. -/
theorem lcmL_eq : ∀ s : List (ℕ × ℕ), lcmL s = (s.map Prod.fst).foldr Nat.lcm 1
  | [] => rfl
  | q :: s => by simp [lcmL, lcmL_eq s]

/-- **CRT for n moduli, not necessarily coprime, in Mathlib terms.** For
    positive moduli, the congruences `x ≡ rᵢ [MOD mᵢ]` have a common solution
    exactly when `rᵢ ≡ rⱼ [MOD gcd mᵢ mⱼ]` for all `i, j`, and any two
    solutions agree modulo the lcm of the moduli. -/
theorem crt_general_modEq {s : List (ℕ × ℕ)} (hpos : ∀ q ∈ s, 0 < q.1) :
    ((∃ x, ∀ q ∈ s, x ≡ q.2 [MOD q.1]) ↔
      ∀ q ∈ s, ∀ q' ∈ s, q.2 ≡ q'.2 [MOD Nat.gcd q.1 q'.1]) ∧
    (∀ x y, (∀ q ∈ s, x ≡ q.2 [MOD q.1]) → (∀ q ∈ s, y ≡ q.2 [MOD q.1]) →
      x ≡ y [MOD (s.map Prod.fst).foldr Nat.lcm 1]) := by
  obtain ⟨h1, h2⟩ := crt_general_list hpos
  refine ⟨h1, fun x y hx hy => ?_⟩
  rw [← lcmL_eq]
  exact h2 x y hx hy

/-- For two moduli this is Mathlib's `Nat.chineseRemainder'`: its hypothesis
    is CRT.lean's compatibility condition, and its value solves the system. -/
theorem chineseRemainder'_solves {a b r s : ℕ} (h : r ≡ s [MOD Nat.gcd a b]) :
    Compatible [(a, r), (b, s)] ∧
      Solves (Nat.chineseRemainder' h : ℕ) [(a, r), (b, s)] := by
  constructor
  · intro q hq q' hq'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq hq'
    rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact Nat.ModEq.refl _
    · exact h
    · rw [Nat.gcd_comm]; exact h.symm
    · exact Nat.ModEq.refl _
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (Nat.chineseRemainder' h).2.1
    · exact (Nat.chineseRemainder' h).2.2

/-! ## n coprime moduli: `crtList` and `Nat.chineseRemainderOfList` -/

/-- The moduli `ms[i]`, read over `List.finRange`, multiply to `prod ms`. -/
theorem map_finRange_prod (ms : List ℕ) :
    ((List.finRange ms.length).map fun i : Fin ms.length => ms[i]).prod
      = CRTPairing.prod ms := by
  rw [← List.ofFn_eq_map, prod_eq]
  simp only [Fin.getElem_fin, List.ofFn_getElem]

/-- `crtList ms rs` is the value of Mathlib's `Nat.chineseRemainderOfList`, for
    pairwise coprime positive moduli and as many remainders as moduli: both
    are the unique solution below the product. -/
theorem crtList_eq_chineseRemainderOfList {ms rs : List ℕ}
    (hp : ms.Pairwise Nat.Coprime) (hpos : ∀ m ∈ ms, 0 < m)
    (hl : rs.length = ms.length) :
    crtList ms rs
      = (Nat.chineseRemainderOfList
          (fun i : Fin ms.length => rs[i.val]'(by have := i.isLt; omega))
          (fun i : Fin ms.length => ms[i]) (List.finRange ms.length)
          ((List.nodup_finRange _).pairwise_of_forall_ne
            fun i _ j _ hij => pairwise_coprime_get hp hij) : ℕ) := by
  set k := Nat.chineseRemainderOfList
    (fun i : Fin ms.length => rs[i.val]'(by have := i.isLt; omega))
    (fun i : Fin ms.length => ms[i]) (List.finRange ms.length)
    ((List.nodup_finRange _).pairwise_of_forall_ne
      fun i _ j _ hij => pairwise_coprime_get hp hij)
  have hk_lt : (k : ℕ) < CRTPairing.prod ms := by
    rw [← map_finRange_prod]
    apply Nat.chineseRemainderOfList_lt_prod
    intro i _
    exact (hpos _ (List.getElem_mem _)).ne'
  have hsame : crtList ms rs % CRTPairing.prod ms = (k : ℕ) % CRTPairing.prod ms := by
    apply crtList_unique hp
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    rw [crtList_mod hp hpos hl i hi]
    exact (k.2 ⟨i, hi⟩ (List.mem_finRange _)).symm
  rw [Nat.mod_eq_of_lt (crtList_lt hpos)] at hsame
  rw [hsame]
  exact Nat.mod_eq_of_lt hk_lt

/-! ## Integers: `[ZMOD m]` -/

/-- **Theorem 2 for integer moduli, with Mathlib's `Int.ModEq`.** For nonzero
    integers `a, b` with `gcd(|a|, |b|) = 1`: any two remainders are reached,
    and agreement mod `a` and `b` gives agreement mod `a b`. -/
theorem crt_int_modEq {a b : ℤ} (h : Nat.Coprime a.natAbs b.natAbs)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ r s : ℤ, ∃ x : ℤ, x ≡ r [ZMOD a] ∧ x ≡ s [ZMOD b]) ∧
    (∀ x y : ℤ, x ≡ y [ZMOD a] → x ≡ y [ZMOD b] → x ≡ y [ZMOD a * b]) :=
  crt_int_moduli h ha hb

/-- The uniqueness half is Mathlib's `Int.modEq_and_modEq_iff_modEq_mul`. -/
example {a b : ℤ} (h : Nat.Coprime a.natAbs b.natAbs) (ha : a ≠ 0) (hb : b ≠ 0)
    (x y : ℤ) (hx : x ≡ y [ZMOD a]) (hy : x ≡ y [ZMOD b]) :
    (crt_int_modEq h ha hb).2 x y hx hy
      = (Int.modEq_and_modEq_iff_modEq_mul h).mp ⟨hx, hy⟩ := rfl

/-- n integer congruences with pairwise coprime positive moduli have a common
    solution, in Mathlib's `[ZMOD m]` notation. -/
theorem crtListInt_modEq {s : List (ℕ × ℤ)}
    (hp : (s.map (·.1)).Pairwise Nat.Coprime) (hpos : ∀ q ∈ s, 0 < q.1) :
    ∃ x : ℤ, ∀ q ∈ s, x ≡ q.2 [ZMOD q.1] :=
  crtListInt_exists hp hpos

/-- ... and its solutions agree modulo the product of the moduli. -/
theorem crtListInt_modEq_unique {s : List (ℕ × ℤ)} {x y : ℤ}
    (hp : (s.map (·.1)).Pairwise Nat.Coprime)
    (h : ∀ q ∈ s, x ≡ y [ZMOD q.1]) :
    x ≡ y [ZMOD ((s.map (·.1)).prod : ℕ)] := by
  have := crtListInt_unique hp h
  rwa [prod_eq] at this

/-! ## The vertical gap between the two staircases

`CRT.lean` proves that the odd primes up to `x` split into those dividing the
ratio `R x` and those still waiting, the odd primes in `(x / 3, x]`, and checks
up to `x < 10000` that one is always waiting. Bertrand's postulate, which
Mathlib has, gives this for every `x`. -/

/-- **Theorem 9, third part (a prime is always waiting)**, as stated in Appendix D
    of the paper: for every `x ≥ 3` there is an odd prime `p`
    with `x / 3 < p ≤ x`. From Bertrand's postulate applied to `x / 3`. -/
theorem exists_waiting_prime {x : ℕ} (hx : 3 ≤ x) :
    ∃ p, x / 3 < p ∧ p ≤ x ∧ OddPrime p := by
  by_cases h : x / 3 = 1
  · exact ⟨3, by omega, by omega, by decide⟩
  · obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (x / 3) (by omega)
    refine ⟨p, h1, by omega, (oddPrime_iff p).mpr ⟨hp, ?_⟩⟩
    rcases hp.eq_two_or_odd with h2' | h2'
    · omega
    · exact h2'

/-- For every `x ≥ 3` some prime is waiting to enter the ratio. -/
theorem waitingCount_pos {x : ℕ} (hx : 3 ≤ x) : 0 < waitingCount x := by
  obtain ⟨p, h1, h2, hp⟩ := exists_waiting_prime hx
  have := le_sumTo (f := fun p => if OddPrime p ∧ x / 3 < p then 1 else 0)
    (n := x + 1) (i := p) (by omega)
  rw [ite_eq_left ⟨hp, h1⟩] at this
  unfold waitingCount
  omega

/-- So from `x = 3` on, the blue staircase (the primes dividing `R x`) stays
    strictly below the black one (the odd primes up to `x`). -/
theorem primeCountR_lt_oddPrimeCount {x : ℕ} (hx : 3 ≤ x) :
    primeCountR x < oddPrimeCount x := by
  rw [oddPrimeCount_eq_primeCountR_add_waiting]
  have := waitingCount_pos hx
  omega

end CRTPairing.Bridge
