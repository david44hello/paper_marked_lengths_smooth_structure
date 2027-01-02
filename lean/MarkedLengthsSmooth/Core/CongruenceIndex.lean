-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.Subgroup.Lattice

@[expose] public section

/-!
# Unconditional Group-Theoretic Core for Corollary 1.4(b) (`sm:exotic`)

In the proof of Corollary 1.4(b) of Paper 366-CS, one constructs a closed oriented
real hyperbolic manifold `M₁ = ℍⁿ / Λ₂` whose Euler characteristic is divisible by `|Θₙ|`:
starting from a normal torsion-free finite-index subgroup `Λ₁` of the arithmetic lattice
`Λ ≤ O(q; ℤ[√2])`, for each prime `p` the congruence subgroups `Λ₁(p^k)` satisfy:
1. `Λ₁(p^{k+1}) ≤ Λ₁(p^k)` with finite index in `Λ₁`,
2. `Λ₁(p^k) / Λ₁(p^{k+1})` is a finite `p`-group,
3. `⋂_k Λ₁(p^k) = {1}`.

Since `Λ₁` is infinite, infinitely many steps are strict, so `p^m ∣ [Λ₁ : Λ₁(p^k)]` for
large `k`. Taking the finite intersection `Λ₂ = ⋂_{p ∣ N₀} Λ₁(p^{k(p)})` yields
`N₀ ∣ [Λ₁ : Λ₂]`, hence `N₀ ∣ χ(M₁)` and `χ(M) • A = 0` in any finite abelian group
`Θ` of order `N₀` for every finite cover `M` of `M₁`.

Every theorem in this file is proved unconditionally from Lean's standard axioms.
-/

namespace MarkedLengthsSmooth.Core.CongruenceIndex

/-- A descending chain of finite-index normal subgroups of `Γ` whose successive
quotients are `p`-groups and whose intersection is trivial. -/
structure PrimeCongruenceChain {Γ : Type*} [Group Γ] (p : ℕ) where
  sub : ℕ → Subgroup Γ
  normal : ∀ k, (sub k).Normal
  finiteIndex : ∀ k, (sub k).index ≠ 0
  antitone : ∀ k, sub (k + 1) ≤ sub k
  step_pgroup : ∀ k,
    haveI : (sub (k + 1)).Normal := normal (k + 1)
    haveI : ((sub (k + 1)).subgroupOf (sub k)).Normal :=
      ⟨fun n hn g => (normal (k + 1)).conj_mem n.1 hn g.1⟩
    IsPGroup p (sub k ⧸ (sub (k + 1)).subgroupOf (sub k))
  iInf_eq_bot : (⨅ k, sub k) = ⊥

/-- In an infinite group, a descending chain of finite-index subgroups with trivial
intersection cannot stabilize. -/
theorem exists_strict_step {Γ : Type*} [Group Γ] [Infinite Γ] {p : ℕ}
    (C : PrimeCongruenceChain (Γ := Γ) p) (k₀ : ℕ) :
    ∃ k ≥ k₀, C.sub (k + 1) < C.sub k := by
  by_contra h
  push Not at h
  have hle : ∀ m, C.sub k₀ ≤ C.sub (k₀ + m) := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hstep : C.sub (k₀ + m) ≤ C.sub (k₀ + m + 1) := by
        have hnotlt := h (k₀ + m) (Nat.le_add_right k₀ m)
        exact le_of_eq (eq_of_le_of_not_lt (C.antitone (k₀ + m)) hnotlt).symm
      exact ih.trans hstep
  have hbot : C.sub k₀ = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← C.iInf_eq_bot]
    refine le_iInf fun j => ?_
    by_cases hj : k₀ ≤ j
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      exact hle m
    · have hanti : Antitone C.sub := antitone_nat_of_succ_le C.antitone
      exact hanti (le_of_not_ge hj)
  haveI : (C.sub k₀).FiniteIndex := ⟨C.finiteIndex k₀⟩
  have hfin : Finite (Γ ⧸ C.sub k₀) := inferInstance
  haveI : Finite Γ := by
    rw [hbot] at hfin
    exact Finite.of_equiv (Γ ⧸ (⊥ : Subgroup Γ)) (QuotientGroup.quotientBot.toEquiv)
  exact not_finite Γ

/-- At any strict step `C.sub (k + 1) < C.sub k`, the prime `p` divides the relative index. -/
theorem prime_dvd_relIndex_of_lt {Γ : Type*} [Group Γ] {p : ℕ} (hp : p.Prime)
    (C : PrimeCongruenceChain (Γ := Γ) p) {k : ℕ} (hlt : C.sub (k + 1) < C.sub k) :
    p ∣ (C.sub (k + 1)).relIndex (C.sub k) := by
  haveI : (C.sub (k + 1)).Normal := C.normal (k + 1)
  haveI : ((C.sub (k + 1)).subgroupOf (C.sub k)).Normal :=
    ⟨fun n hn g => (C.normal (k + 1)).conj_mem n.1 hn g.1⟩
  have hpg : IsPGroup p (C.sub k ⧸ (C.sub (k + 1)).subgroupOf (C.sub k)) := C.step_pgroup k
  have hne : (C.sub (k + 1)).relIndex (C.sub k) ≠ 0 := by
    intro h0
    have hmul := Subgroup.relIndex_mul_index (C.antitone k)
    rw [h0, zero_mul] at hmul
    exact C.finiteIndex (k + 1) hmul.symm
  have hcard_eq : Nat.card (C.sub k ⧸ (C.sub (k + 1)).subgroupOf (C.sub k)) =
      (C.sub (k + 1)).relIndex (C.sub k) := by
    rfl
  have hfin : Finite (C.sub k ⧸ (C.sub (k + 1)).subgroupOf (C.sub k)) := by
    exact Nat.finite_of_card_ne_zero (hcard_eq.symm ▸ hne)
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hpg.exists_card_eq
  rw [hcard_eq] at hm
  have hgt1 : 1 < (C.sub (k + 1)).relIndex (C.sub k) := by
    have hne1 : (C.sub (k + 1)).relIndex (C.sub k) ≠ 1 := by
      intro h1
      have hle : C.sub k ≤ C.sub (k + 1) := by
        have htop : (C.sub (k + 1)).subgroupOf (C.sub k) = ⊤ :=
          Subgroup.index_eq_one.mp h1
        intro x hx
        have : (⟨x, hx⟩ : C.sub k) ∈ (C.sub (k + 1)).subgroupOf (C.sub k) := by
          rw [htop]; trivial
        exact this
      exact not_le_of_gt hlt hle
    omega
  rw [hm] at hgt1 ⊢
  cases m with
  | zero => simp at hgt1
  | succ m => exact dvd_pow_self p (Nat.succ_ne_zero m)

/-- For any `m : ℕ`, there exists `k` such that `p ^ m ∣ (C.sub k).index`. -/
theorem exists_prime_pow_dvd_index {Γ : Type*} [Group Γ] [Infinite Γ] {p : ℕ} (hp : p.Prime)
    (C : PrimeCongruenceChain (Γ := Γ) p) (m : ℕ) :
    ∃ k, p ^ m ∣ (C.sub k).index := by
  induction m with
  | zero => exact ⟨0, one_dvd _⟩
  | succ m ih =>
    obtain ⟨k₀, hk₀⟩ := ih
    obtain ⟨k, hge, hlt⟩ := exists_strict_step C k₀
    refine ⟨k + 1, ?_⟩
    have hanti : Antitone C.sub := antitone_nat_of_succ_le C.antitone
    have hle : C.sub k ≤ C.sub k₀ := hanti hge
    have hdiv1 : (C.sub k₀).index ∣ (C.sub k).index := Subgroup.index_dvd_of_le hle
    have hpm : p ^ m ∣ (C.sub k).index := hk₀.trans hdiv1
    have hp1 : p ∣ (C.sub (k + 1)).relIndex (C.sub k) := prime_dvd_relIndex_of_lt hp C hlt
    have hmul : (C.sub (k + 1)).relIndex (C.sub k) * (C.sub k).index = (C.sub (k + 1)).index :=
      Subgroup.relIndex_mul_index (C.antitone k)
    rw [← hmul, pow_succ']
    exact mul_dvd_mul hp1 hpm

/-- Given any nonzero `N₀ : ℕ` and a congruence chain for each prime dividing `N₀`,
the finite intersection `Λ₂ = ⨅ p ∈ N₀.primeFactors, (C p).sub (k p)` is a normal
finite-index subgroup of `Γ` whose index is divisible by `N₀`. -/
theorem exists_normal_finiteIndex_dvd {Γ : Type*} [Group Γ] [Infinite Γ] (N₀ : ℕ) (hN : N₀ ≠ 0)
    (C : ∀ p, p.Prime → PrimeCongruenceChain (Γ := Γ) p) :
    ∃ Λ₂ : Subgroup Γ, Λ₂.Normal ∧ Λ₂.index ≠ 0 ∧ N₀ ∣ Λ₂.index := by
  have hk : ∀ p : ℕ, ∃ k : ℕ,
      ∀ (hp : p.Prime), p ^ (N₀.factorization p) ∣ ((C p hp).sub k).index := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨k, hk⟩ := exists_prime_pow_dvd_index hp (C p hp) (N₀.factorization p)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose k hk using hk
  let S : Finset ℕ := N₀.primeFactors
  let H : ℕ → Subgroup Γ := fun p =>
    if hp : p.Prime then (C p hp).sub (k p) else ⊤
  let Λ₂ : Subgroup Γ := ⨅ p ∈ S, H p
  have hnorm : Λ₂.Normal := by
    refine Subgroup.normal_iInf_normal fun p => Subgroup.normal_iInf_normal fun hpS => ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpS
    simp only [H, hp, ↓reduceDIte]
    exact (C p hp).normal (k p)
  have hfin : Λ₂.index ≠ 0 := by
    have hfin_each : ∀ p ∈ S, (H p).FiniteIndex := by
      intro p hpS
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpS
      simp only [H, hp, ↓reduceDIte]
      exact ⟨(C p hp).finiteIndex (k p)⟩
    have hfin_inf : ∀ T : Finset ℕ, (∀ p ∈ T, (H p).FiniteIndex) → (⨅ p ∈ T, H p).FiniteIndex := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.notMem_empty, iInf_false, iInf_top]
        infer_instance
      | insert a s ha ih =>
        intro hT
        rw [Finset.iInf_insert]
        letI : (H a).FiniteIndex := hT a (Finset.mem_insert_self a s)
        letI : (⨅ p ∈ s, H p).FiniteIndex :=
          ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
        infer_instance
    letI : (⨅ p ∈ S, H p).FiniteIndex := hfin_inf S hfin_each
    exact Subgroup.FiniteIndex.index_ne_zero
  have hdvd : N₀ ∣ Λ₂.index := by
    rw [← Nat.prod_factorization_pow_eq_self hN]
    rw [Finsupp.prod]
    change (∏ p ∈ N₀.primeFactors, p ^ N₀.factorization p) ∣ Λ₂.index
    have hprod_dvd : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        (∀ p ∈ T, p ^ N₀.factorization p ∣ Λ₂.index) →
        (∏ p ∈ T, p ^ N₀.factorization p) ∣ Λ₂.index := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s ha ih =>
        intro hpr hd
        rw [Finset.prod_insert ha]
        have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
        have ha_dvd : a ^ N₀.factorization a ∣ Λ₂.index := hd a (Finset.mem_insert_self a s)
        have hs_dvd : (∏ p ∈ s, p ^ N₀.factorization p) ∣ Λ₂.index :=
          ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
             (fun p hp => hd p (Finset.mem_insert_of_mem hp))
        have hcop : Nat.Coprime (a ^ N₀.factorization a) (∏ p ∈ s, p ^ N₀.factorization p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hp_pr : p.Prime := hpr p (Finset.mem_insert_of_mem hp)
          have hne : a ≠ p := fun h => ha (h ▸ hp)
          exact ((Nat.coprime_primes ha_pr hp_pr).mpr hne).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
    refine hprod_dvd N₀.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) ?_
    intro p hpS
    have hp := Nat.prime_of_mem_primeFactors hpS
    have hle : Λ₂ ≤ (C p hp).sub (k p) := by
      have h1 : Λ₂ ≤ H p := iInf₂_le p hpS
      simpa only [H, hp, ↓reduceDIte] using h1
    exact (hk p hp).trans (Subgroup.index_dvd_of_le hle)
  exact ⟨Λ₂, hnorm, hfin, hdvd⟩

/-- If `|Θ|` divides `χ`, then `χ • A = 0` for every `A` in the finite abelian group `Θ`. -/
theorem zsmul_eq_zero_of_card_dvd {Θ : Type*} [AddCommGroup Θ] [Fintype Θ]
    {χ : ℤ} (h : (Fintype.card Θ : ℤ) ∣ χ) (A : Θ) : χ • A = 0 := by
  obtain ⟨m, rfl⟩ := h
  rw [mul_comm, mul_zsmul]
  have hcard : (Fintype.card Θ : ℤ) • A = 0 := by
    rw [natCast_zsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card
  rw [hcard, zsmul_zero]

end MarkedLengthsSmooth.Core.CongruenceIndex
