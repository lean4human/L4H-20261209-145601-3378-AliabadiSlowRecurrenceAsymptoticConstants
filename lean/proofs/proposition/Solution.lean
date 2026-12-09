-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S1.Recurrence.SlowRecurrence.CriticalSet

open Filter Asymptotics

private theorem companion_eq_g (α β : ℤ) (t : ℕ) :
    AliabadiSlowRecurrences.companion α β t = AliabadiQ62.g α β t := by
  induction t using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more t ih₀ ih₁ =>
    change α * AliabadiSlowRecurrences.companion α β (t + 1) +
        β * AliabadiSlowRecurrences.companion α β t =
      α * AliabadiQ62.g α β (t + 1) + β * AliabadiQ62.g α β t
    rw [ih₀, ih₁]

private theorem qValue_eq (m : ℤ) (t : ℕ) (a b : ℤ) :
    AliabadiQ62.qValue m t a b =
      AliabadiSlowRecurrences.value (m ^ 2 - 1) (m ^ 2) t a b := by
  simp only [AliabadiQ62.qValue, AliabadiQ62.H, AliabadiSlowRecurrences.value, companion_eq_g]

private theorem p_attainment_rep {m : ℤ} (hm : 3 ≤ m) (t : ℕ) (n : ℤ) (ht : 1 ≤ t) :
    AliabadiQ62.Attains (m - 1) m (t + 1) n ↔
      ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ n = AliabadiSlowRecurrences.value (m - 1) m t a b := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hvalue (a b : ℤ) :
      a * AliabadiQ62.G m (u + 1) + b * (m * AliabadiQ62.G m u) =
        AliabadiSlowRecurrences.value (m - 1) m (u + 1) a b := by
    simp only [AliabadiSlowRecurrences.value, companion_eq_g, AliabadiQ62.G,
      show u + 1 - 1 = u by omega]
    ring
  simpa only [hvalue] using (AliabadiQ62.p_attains_iff (n := n) hm u)

private theorem attains_iff_of_rep {α β : ℤ}
    (hrep : ∀ (t : ℕ) (n : ℤ), 1 ≤ t →
      (AliabadiQ62.Attains α β (t + 1) n ↔
        ∃ a b : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ n = AliabadiSlowRecurrences.value α β t a b))
    (k : ℕ) (n : ℤ) :
    AliabadiSlowRecurrences.attains α β k n ↔ AliabadiQ62.Attains α β k n := by
  constructor
  · rintro (⟨hk, hn⟩ | ⟨t, ht, rfl, a, b, ha, hb, hab⟩)
    · have hvalue : AliabadiSlowRecurrences.value α β 1 n 1 = n := by
        simp [AliabadiSlowRecurrences.value, AliabadiSlowRecurrences.companion]
      have htwo : AliabadiQ62.Attains α β 2 n :=
        (hrep 1 n (by decide)).mpr ⟨n, 1, by omega, by decide, hvalue.symm⟩
      exact AliabadiQ62.attains_of_le (by omega) (by omega) htwo
    · exact (hrep t n (by omega)).mpr ⟨a, b, by omega, by omega, hab.symm⟩
  · intro h
    by_cases hsmall : k = 1 ∨ k = 2
    · refine Or.inl ⟨hsmall, ?_⟩
      obtain ⟨hk, w, hw, hval⟩ := h
      have hpos := hw.1 k hk
      omega
    · have hk : 1 ≤ k := h.1
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have ht : 2 ≤ t := by omega
      obtain ⟨a, b, ha, hb, hab⟩ := (hrep t n (by omega)).mp h
      exact Or.inr ⟨t, ht, rfl, a, b, by omega, by omega, hab.symm⟩

private theorem maxIndex_iff_of_attains {α β n : ℤ} {k : ℕ}
    (h : ∀ j, AliabadiSlowRecurrences.attains α β j n ↔ AliabadiQ62.Attains α β j n) :
    AliabadiSlowRecurrences.maxIndex α β n k ↔ AliabadiQ62.MaxIndex α β n k := by
  constructor
  · rintro ⟨hk, hmax⟩
    exact ⟨(h k).mp hk, fun j hj => hmax j ((h j).mpr hj)⟩
  · rintro ⟨hk, hmax⟩
    exact ⟨(h k).mpr hk, fun j hj => hmax j ((h j).mp hj)⟩

private theorem criticalSet_eq {m : ℕ} (hm : 3 ≤ m) :
    AliabadiSlowRecurrences.criticalSet m = AliabadiQ62.criticalSet m := by
  have hm' : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  apply Set.ext
  intro n
  have hp (k : ℕ) :
      AliabadiSlowRecurrences.maxIndex ((m : ℤ) - 1) (m : ℤ) (n : ℤ) k ↔
        AliabadiQ62.MaxIndex ((m : ℤ) - 1) (m : ℤ) (n : ℤ) k :=
    maxIndex_iff_of_attains (fun j => attains_iff_of_rep (p_attainment_rep hm') j (n : ℤ))
  have hq (k : ℕ) :
      AliabadiSlowRecurrences.maxIndex ((m : ℤ) ^ 2 - 1) ((m : ℤ) ^ 2) (n : ℤ) k ↔
        AliabadiQ62.MaxIndex ((m : ℤ) ^ 2 - 1) ((m : ℤ) ^ 2) (n : ℤ) k :=
    maxIndex_iff_of_attains (fun j => attains_iff_of_rep (fun t N ht => by
      simpa only [qValue_eq] using (AliabadiQ62.q_attains_iff (n := N) hm' ht)) j (n : ℤ))
  simp only [AliabadiSlowRecurrences.criticalSet, AliabadiQ62.criticalSet,
    Set.mem_setOf_eq, hq, hp]

private theorem distinguishedValues_eq (m : ℕ) :
    AliabadiSlowRecurrences.distinguishedValues m =
      AliabadiQ62.distinguishedValues (AliabadiQ62.qNatural m) := by
  simp only [AliabadiSlowRecurrences.distinguishedValues, AliabadiQ62.distinguishedValues,
    AliabadiQ62.qNatural, qValue_eq]

private theorem winnerWeight_eq (m : ℕ) (r : Fin 4) :
    AliabadiSlowRecurrences.winnerWeight m r = AliabadiQ62.winnerWeight m r := by
  unfold AliabadiSlowRecurrences.winnerWeight AliabadiQ62.winnerWeight
  apply Finset.sum_congr rfl
  intro c _
  have hw : AliabadiQ62.wins m r c ↔ AliabadiSlowRecurrences.wins m r c := Iff.rfl
  by_cases h : AliabadiSlowRecurrences.wins m r c
  · simp only [if_pos h, if_pos (hw.mpr h)]
  · simp only [if_neg h, if_neg (fun h' => h (hw.mp h'))]

private theorem criticalCoefficient_eq (m : ℕ) :
    AliabadiSlowRecurrences.criticalCoefficient m = AliabadiQ62.criticalCoefficient m := by
  simp only [AliabadiSlowRecurrences.criticalCoefficient, AliabadiQ62.criticalCoefficient,
    winnerWeight_eq]

private theorem otherCoefficient_eq (m : ℕ) :
    AliabadiSlowRecurrences.otherCoefficient m = AliabadiQ62.otherCoefficient m := by
  simp only [AliabadiSlowRecurrences.otherCoefficient, AliabadiQ62.otherCoefficient,
    criticalCoefficient_eq, AliabadiSlowRecurrences.distinguishedCoefficient,
    AliabadiQ62.distinguishedCoefficient, AliabadiSlowRecurrences.distinguishedWeight,
    AliabadiQ62.distinguishedWeight]

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  obtain ⟨hfull, _, _, hother⟩ := AliabadiQ62.criticalSet_counts hm
  constructor
  · simpa only [criticalSet_eq hm, criticalCoefficient_eq,
      AliabadiSlowRecurrences.window, AliabadiQ62.window] using hfull
  · simpa only [criticalSet_eq hm, distinguishedValues_eq, otherCoefficient_eq,
      AliabadiSlowRecurrences.window, AliabadiQ62.window] using
        hother.trans_isLittleO Real.isLittleO_const_log_atTop
