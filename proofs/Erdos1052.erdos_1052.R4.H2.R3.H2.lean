import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3

-- Shorter proof: uses pow_mul and Nat.pow_mod directly instead of manual induction.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R3.H2 := by
  intro n _ p hp
  obtain ⟨hpM, hp2, hge2⟩ := Finset.mem_filter.mp hp
  have hpP := Nat.prime_of_mem_primeFactors hpM
  have hp3 : 3 ≤ p := by have := hpP.two_le; omega
  refine ⟨(Nat.pow_le_pow_left hp3 2).trans (Nat.pow_le_pow_right hpP.pos hge2), ?_⟩
  rcases Nat.even_or_odd (n.factorization p) with ⟨m, hm⟩ | ho
  · left
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
      have := Nat.odd_iff.mp (hpP.odd_of_ne_two hp2); omega
    have hm4 : p ^ (m + m) % 4 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod, sq, Nat.mul_mod]
      rcases hp4 with h | h <;> simp [h]
    refine ⟨⟨m, hm⟩, ?_, ?_⟩
    · rw [hm]
      have hfac (k : ℕ) :=
        Nat.prime_two.pow_dvd_iff_le_factorization (k := k) (n := 1 + p ^ (m + m)) (by positivity)
      have h1 := (hfac 1).1 (by omega)
      have h2 : ¬ 2 ≤ (1 + p ^ (m + m)).factorization 2 := fun h => by
        have := (hfac 2).2 h; omega
      omega
    · rw [hm, pow_add]
      intro h3
      have h0 := Nat.mod_eq_zero_of_dvd h3
      rw [Nat.add_mod, Nat.mul_mod] at h0
      have hmod : p ^ m % 3 = 0 ∨ p ^ m % 3 = 1 ∨ p ^ m % 3 = 2 := by omega
      rcases hmod with h | h | h <;> rw [h] at h0 <;> omega
  · right
    have hge3 : 3 ≤ n.factorization p := by obtain ⟨k, hk⟩ := ho; omega
    exact ⟨ho, hge3, (Nat.pow_le_pow_left hp3 3).trans (Nat.pow_le_pow_right hpP.pos hge3)⟩
