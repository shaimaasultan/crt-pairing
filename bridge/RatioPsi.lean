/-
  The CRT ratio and Chebyshev's ψ.

  `ratio x` (Theorem 5: the product of the odd numbers up to `x` is their lcm times `ratio x`) is
  tied to Chebyshev's function `ψ` from Mathlib's `Mathlib.NumberTheory.Chebyshev` by an exact
  identity:

      log (ratio x) = log (∏ odd k ≤ x, k) - ψ x + ⌊log₂ x⌋ · log 2.

  It comes from `ψ n = log (lcm 1..n)` (Mathlib's `Chebyshev.psi_eq_log_lcmUpto`) and
  `lcm 1..x = 2 ^ ⌊log₂ x⌋ · lcm (odd k ≤ x)`, proved here.

  Hence the error `ratioError x = log (ratio x) - (log (∏ odd k ≤ x, k) - x)` differs from
  `x - ψ x` by a term between `0` and `log x`, so the two have the same `O`-size for any bound at
  least `log x`. Von Koch's theorem (RH ↔ ψ(x) = x + O(√x log² x)) is not in Mathlib. Taking it as
  an explicit hypothesis, `rh_iff_ratioError_of_vonKoch` states RH as a growth bound on the CRT
  ratio. This is a restatement of RH, not progress towards proving it.
-/
import MathlibBridge

namespace CRTPairing.Bridge

open Finset Real Asymptotics Filter
open scoped Chebyshev

/-- The lcm of the odd numbers up to `x`, as in Theorem 5. -/
def oddLcmM (x : ℕ) : ℕ := ((range (x + 1)).filter Odd).lcm id

theorem oddLcmM_dvd_prod (x : ℕ) : oddLcmM x ∣ ∏ k ∈ (range (x + 1)).filter Odd, k :=
  Finset.lcm_dvd fun _ hk => Finset.dvd_prod_of_mem _ hk

theorem prod_odd_ne_zero (x : ℕ) : ∏ k ∈ (range (x + 1)).filter Odd, k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hk => (Finset.mem_filter.mp hk).2.pos.ne'

theorem not_two_dvd_oddLcmM (x : ℕ) : ¬ 2 ∣ oddLcmM x := by
  intro h
  obtain ⟨k, hk, h2⟩ :=
    (Nat.prime_two.prime.dvd_finsetProd_iff _).mp (h.trans (oddLcmM_dvd_prod x))
  exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hk).2) (even_iff_two_dvd.mpr h2)

theorem oddLcmM_ne_zero (x : ℕ) : oddLcmM x ≠ 0 := fun h =>
  not_two_dvd_oddLcmM x (h ▸ dvd_zero 2)

/-- `lcm 1..x = 2 ^ ⌊log₂ x⌋ · lcm (odd k ≤ x)`. -/
theorem lcmUpto_eq (x : ℕ) : Nat.lcmUpto x = 2 ^ Nat.log 2 x * oddLcmM x := by
  rcases eq_or_ne x 0 with rfl | hx
  · decide
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun k hk => ?_
    obtain ⟨hk1, hkx⟩ := Finset.mem_Icc.mp hk
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
    have hm1 : 1 ≤ m := hm.pos
    have ha : 2 ^ a ≤ x := le_trans (Nat.le_mul_of_pos_right _ hm1) hkx
    have hmx : m ≤ x := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hkx
    exact mul_dvd_mul (pow_dvd_pow 2 (Nat.le_log_of_pow_le one_lt_two ha))
      (Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩))
  · have hcop : Nat.Coprime (2 ^ Nat.log 2 x) (oddLcmM x) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_oddLcmM x)).pow_left _
    refine hcop.mul_dvd_of_dvd_of_dvd ?_ ?_
    · exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr
        ⟨Nat.one_le_two_pow, Nat.pow_log_le_self 2 hx⟩)
    · refine Finset.lcm_dvd fun k hk => ?_
      obtain ⟨hkr, hko⟩ := Finset.mem_filter.mp hk
      exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr
        ⟨hko.pos, Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)⟩)

/-- `ψ x = ⌊log₂ x⌋ · log 2 + log (lcm (odd k ≤ x))`. -/
theorem psi_eq_log_oddLcmM (x : ℕ) :
    ψ x = Nat.log 2 x * Real.log 2 + Real.log (oddLcmM x) := by
  rw [Chebyshev.psi_eq_log_lcmUpto, lcmUpto_eq, Nat.cast_mul,
    Real.log_mul (by positivity) (by exact_mod_cast oddLcmM_ne_zero x), Nat.cast_pow,
    Real.log_pow]
  norm_num

/-- **The link.** `log (ratio x) = log (∏ odd k ≤ x, k) - ψ x + ⌊log₂ x⌋ · log 2`. -/
theorem log_ratio_eq (x : ℕ) :
    Real.log (ratio x) =
      Real.log (∏ k ∈ (range (x + 1)).filter Odd, k : ℕ) - ψ x + Nat.log 2 x * Real.log 2 := by
  have h5 := theorem5' x
  have hL := oddLcmM_ne_zero x
  have hr : ratio x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h5
    exact prod_odd_ne_zero x h5
  change _ = oddLcmM x * ratio x at h5
  rw [h5, Nat.cast_mul, Real.log_mul (by exact_mod_cast hL) (by exact_mod_cast hr),
    psi_eq_log_oddLcmM]
  ring

/-- The error of the CRT ratio against `log (∏ odd k ≤ x, k) - x`. -/
noncomputable def ratioError (x : ℕ) : ℝ :=
  Real.log (ratio x) - (Real.log (∏ k ∈ (range (x + 1)).filter Odd, k : ℕ) - x)

theorem ratioError_eq (x : ℕ) :
    ratioError x = ((x : ℝ) - ψ x) + Nat.log 2 x * Real.log 2 := by
  rw [ratioError, log_ratio_eq]; ring

/-- The difference from `x - ψ x` lies between `0` and `log x`. -/
theorem log_two_mul_log_le (x : ℕ) : 0 ≤ (Nat.log 2 x : ℝ) * Real.log 2 ∧
    (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log x := by
  refine ⟨by positivity, ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hx)

/-- For any bound at least `log x`, the ratio error and `x - ψ x` have the same `O`-size. -/
theorem isBigO_ratioError_iff {f : ℕ → ℝ}
    (hf : (fun x : ℕ => Real.log x) =O[atTop] f) :
    ratioError =O[atTop] f ↔ (fun x : ℕ => (x : ℝ) - ψ x) =O[atTop] f := by
  have hh : (fun x : ℕ => (Nat.log 2 x : ℝ) * Real.log 2) =O[atTop] f := by
    refine IsBigO.trans ?_ hf
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    obtain ⟨h0, h1⟩ := log_two_mul_log_le x
    have hl : 0 ≤ Real.log x := Real.log_natCast_nonneg x
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg hl, one_mul]
    exact h1
  have he : ratioError = fun x : ℕ => ((x : ℝ) - ψ x) + Nat.log 2 x * Real.log 2 :=
    funext ratioError_eq
  constructor
  · intro h
    have := h.sub hh
    rw [he] at this
    simpa using this
  · intro h
    rw [he]
    exact h.add hh

/-- `log x = O(√x · log² x)`. -/
theorem log_isBigO_sqrt_mul_log_sq :
    (fun x : ℕ => Real.log x) =O[atTop] (fun x : ℕ => Real.sqrt x * Real.log x ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 3] with x hx
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have he : Real.exp 1 ≤ x := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hx3
  have hl1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have hs1 : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity), one_mul]
  calc Real.log x ≤ Real.log x * Real.log x := le_mul_of_one_le_right (by linarith) hl1
    _ = 1 * Real.log x ^ 2 := by ring
    _ ≤ Real.sqrt x * Real.log x ^ 2 := by gcongr

/-- **RH for the CRT ratio, given von Koch's theorem.** Von Koch's theorem, RH ↔
`ψ(x) = x + O(√x log² x)`, is not in Mathlib and is taken here as the hypothesis `hK`. With it, RH
is equivalent to `log (ratio x) = log (∏ odd k ≤ x, k) - x + O(√x log² x)`. -/
theorem rh_iff_ratioError_of_vonKoch
    (hK : RiemannHypothesis ↔
      (fun x : ℕ => (x : ℝ) - ψ x) =O[atTop] (fun x : ℕ => Real.sqrt x * Real.log x ^ 2)) :
    RiemannHypothesis ↔
      ratioError =O[atTop] (fun x : ℕ => Real.sqrt x * Real.log x ^ 2) :=
  hK.trans (isBigO_ratioError_iff log_isBigO_sqrt_mul_log_sq).symm

end CRTPairing.Bridge

#print axioms CRTPairing.Bridge.lcmUpto_eq
#print axioms CRTPairing.Bridge.log_ratio_eq
#print axioms CRTPairing.Bridge.isBigO_ratioError_iff
#print axioms CRTPairing.Bridge.rh_iff_ratioError_of_vonKoch
