import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat

open Filter Asymptotics
open scoped BigOperators Classical

/-- The companion sequence, indexed by g₀ = 0 and g₁ = 1. -/
def AliabadiSlowRecurrences.companion (α β : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => α * AliabadiSlowRecurrences.companion α β (k + 1) +
      β * AliabadiSlowRecurrences.companion α β k

/-- The term at index t + 1 of the walk starting with b, a, for t ≥ 2. -/
def AliabadiSlowRecurrences.value (α β : ℤ) (t : ℕ) (a b : ℤ) : ℤ :=
  a * AliabadiSlowRecurrences.companion α β t +
    β * b * AliabadiSlowRecurrences.companion α β (t - 1)

/-- At indices 1 and 2 any positive integer is attainable. At later
indices the positive initial terms give the representations in equation (2.1). -/
def AliabadiSlowRecurrences.attains (α β : ℤ) (k : ℕ) (n : ℤ) : Prop :=
  ((k = 1 ∨ k = 2) ∧ 0 < n) ∨
    ∃ t : ℕ, 2 ≤ t ∧ k = t + 1 ∧
      ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ AliabadiSlowRecurrences.value α β t a b = n

def AliabadiSlowRecurrences.maxIndex (α β n : ℤ) (k : ℕ) : Prop :=
  AliabadiSlowRecurrences.attains α β k n ∧
    ∀ j : ℕ, AliabadiSlowRecurrences.attains α β j n → j ≤ k

/-- Critical values for Qₘ in the two-pair family, including ties with Pₘ. -/
def AliabadiSlowRecurrences.criticalSet (m : ℕ) : Set ℕ :=
  {n | ∃ q p : ℕ,
    AliabadiSlowRecurrences.maxIndex ((m : ℤ) ^ 2 - 1) ((m : ℤ) ^ 2) (n : ℤ) q ∧
    AliabadiSlowRecurrences.maxIndex ((m : ℤ) - 1) (m : ℤ) (n : ℤ) p ∧ p ≤ q}

/-- The values at indices t + 1, t ≥ 2, in the Qₘ-walk starting with 1, 1. -/
def AliabadiSlowRecurrences.distinguishedValues (m : ℕ) : Set ℕ :=
  {n | ∃ t ≥ 2,
    (AliabadiSlowRecurrences.value ((m : ℤ) ^ 2 - 1) ((m : ℤ) ^ 2) t 1 1).toNat = n}

/-- Distinct positive integers in a set up to a real cutoff. -/
noncomputable def AliabadiSlowRecurrences.window (S : Set ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S)

def AliabadiSlowRecurrences.residueMultiplier (m : ℤ) (r : Fin 4) : ℤ :=
  ![(m + 1) * (1 - m ^ 2), 1 - m ^ 2, m ^ 2 + 1, (m + 1) ^ 2] r

def AliabadiSlowRecurrences.wins (m : ℕ) (r : Fin 4) (c : ℕ) : Prop :=
  let z : ℤ := m
  z * (AliabadiSlowRecurrences.residueMultiplier z r * c % (z * (z ^ 2 + 1))) ≥
    (c : ℤ) * (z + 1) ^ 2

local instance (m : ℕ) (r : Fin 4) (c : ℕ) :
    Decidable (AliabadiSlowRecurrences.wins m r c) := by
  unfold AliabadiSlowRecurrences.wins
  infer_instance

/-- Each qualifying sum c contributes c - 1 ordered positive initial pairs. -/
def AliabadiSlowRecurrences.winnerWeight (m : ℕ) (r : Fin 4) : ℕ :=
  ∑ c ∈ Finset.Icc 2 (m ^ 2 + 1), if AliabadiSlowRecurrences.wins m r c then c - 1 else 0

noncomputable def AliabadiSlowRecurrences.criticalCoefficient (m : ℕ) : ℝ :=
  ((∑ r, AliabadiSlowRecurrences.winnerWeight m r : ℕ) : ℝ) / (8 * Real.log m)

def AliabadiSlowRecurrences.distinguishedWeight (m : ℕ) : ℕ := if m = 3 then 3 else 4

noncomputable def AliabadiSlowRecurrences.distinguishedCoefficient (m : ℕ) : ℝ :=
  (AliabadiSlowRecurrences.distinguishedWeight m : ℝ) / (8 * Real.log m)

noncomputable def AliabadiSlowRecurrences.otherCoefficient (m : ℕ) : ℝ :=
  AliabadiSlowRecurrences.criticalCoefficient m -
    AliabadiSlowRecurrences.distinguishedCoefficient m

open AliabadiSlowRecurrences

/-- Aliabadi's Question 6.2, including the explicit coefficient and the
contribution from critical values outside the distinguished sequence. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    (∃ C : ℝ, C = criticalCoefficient m ∧ 0 < C ∧
      (fun x => ((window (criticalSet m) x).card : ℝ) - C * Real.log x)
        =o[atTop] Real.log) ∧
    (fun x => ((window (criticalSet m \ distinguishedValues m) x).card : ℝ) -
      otherCoefficient m * Real.log x) =o[atTop] Real.log
