import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R3

/-!
Unitary perfect numbers are even, and the odd prime factors force a power of two to divide twice the number.
-/

open Finset

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R3.H3 := by
  intro n hup
  obtain ⟨hsum, hpos⟩ := hup
  have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  have hdisj : Disjoint (Erdos1052.properUnitaryDivisors n) ({n} : Finset ℕ) := by
    rw [disjoint_singleton_right]
    intro hnmem
    simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico] at hnmem
    omega
  have hunit :
      ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d = 2 * n := by
    have heq :
        n.divisors.filter (fun d => d.Coprime (n / d)) =
          Erdos1052.properUnitaryDivisors n ∪ {n} := by
      ext d
      constructor
      · intro hd
        have hdvd : d ∣ n := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
        have hcop : d.Coprime (n / d) := (mem_filter.mp hd).2
        have hdle : d ≤ n := Nat.le_of_dvd hpos hdvd
        by_cases hdeq : d = n
        · exact mem_union_right _ (mem_singleton.mpr hdeq)
        · apply mem_union_left
          rw [Erdos1052.properUnitaryDivisors]
          refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, lt_of_le_of_ne hdle hdeq⟩, hdvd, hcop⟩
          exact Nat.one_le_iff_ne_zero.mpr
            (Nat.pos_iff_ne_zero.mp (Nat.pos_of_dvd_of_pos hdvd hpos))
      · intro hd
        rcases mem_union.mp hd with hproper | hself
        · rw [Erdos1052.properUnitaryDivisors] at hproper
          have hmem := mem_filter.mp hproper
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hmem.2.1, hn⟩, hmem.2.2⟩
        · have hdeq : d = n := mem_singleton.mp hself
          rw [hdeq]
          refine mem_filter.mpr ⟨Nat.mem_divisors_self n hn, ?_⟩
          rw [Nat.div_self hpos]
          exact (Nat.coprime_one_right_iff n).mpr trivial
    rw [heq, sum_union hdisj, hsum, sum_singleton]
    omega
  let S := n.primeFactors
  let f : ℕ → ℕ := fun p => p ^ n.factorization p
  let g : Finset ℕ → ℕ := fun t => ∏ p ∈ t, f p
  have g_ne : ∀ t ⊆ S, g t ≠ 0 := by
    intro t ht
    refine prod_ne_zero_iff.mpr ?_
    intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht hp)).ne_zero
  have hfac : ∀ (t : Finset ℕ) (ht : t ⊆ S) (q : ℕ),
      (g t).factorization q = ∑ p ∈ t, if p = q then n.factorization p else 0 := by
    intro t ht q
    have hnz : ∀ p ∈ t, f p ≠ 0 := fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht hp)).ne_zero
    rw [Nat.factorization_prod_apply hnz]
    refine sum_congr rfl ?_
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors (ht hp)
    simp [f, hpP.factorization_pow, Finsupp.single_apply, eq_comm]
  have hpf : ∀ t ⊆ S, (g t).primeFactors = t := by
    intro t ht
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac t ht q, sum_ite_eq']
    constructor
    · intro hne
      have hq : q ∈ t := by
        by_contra hq
        simp [hq] at hne
      have hv : 0 < n.factorization q :=
        (Nat.prime_of_mem_primeFactors (ht hq)).factorization_pos_of_dvd hn
          (Nat.dvd_of_mem_primeFactors (ht hq))
      exact hq
    · intro hq
      have hv : 0 < n.factorization q :=
        (Nat.prime_of_mem_primeFactors (ht hq)).factorization_pos_of_dvd hn
          (Nat.dvd_of_mem_primeFactors (ht hq))
      simp [hq, hv.ne']
  have hsplit : ∀ t ⊆ S, g (S \ t) * g t = n := by
    intro t ht
    unfold g
    rw [prod_sdiff ht]
    simpa [f, S] using (Nat.prod_primeFactors_pow_factorization hn).symm
  have hdivgt : ∀ t ⊆ S, n / g t = g (S \ t) := by
    intro t ht
    have hposg : 0 < g t := Nat.pos_of_ne_zero (g_ne t ht)
    rw [← hsplit t ht]
    exact Nat.mul_div_cancel _ hposg
  have hcop : ∀ t ⊆ S, (g t).Coprime (n / g t) := by
    intro t ht
    rw [hdivgt t ht, ← Nat.disjoint_primeFactors (g_ne t ht) (g_ne (S \ t) sdiff_subset)]
    rw [hpf t ht, hpf (S \ t) sdiff_subset]
    exact disjoint_sdiff
  have hdvdg : ∀ t ⊆ S, g t ∣ n := by
    intro t ht
    rw [← hsplit t ht]
    exact dvd_mul_left _ _
  have hinj : Set.InjOn g S.powerset := by
    intro t1 ht1 t2 ht2 heqg
    rw [← hpf t1 (mem_powerset.mp ht1), ← hpf t2 (mem_powerset.mp ht2), heqg]
  have himage :
      S.powerset.image g = n.divisors.filter (fun d => d.Coprime (n / d)) := by
    ext d
    constructor
    · intro hd
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
      have htS : t ⊆ S := mem_powerset.mp ht
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvdg t htS, hn⟩, hcop t htS⟩
    · intro hd
      obtain ⟨hdmem, hcopd⟩ := mem_filter.mp hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hdmem).1
      have hd0 : d ≠ 0 := by
        intro hz
        exact hn ((Nat.zero_dvd).mp (hz ▸ hdvd))
      have hnd0 : n / d ≠ 0 := by
        intro hz
        exact hn (by rw [← Nat.mul_div_cancel' hdvd, hz, mul_zero])
      let t := d.primeFactors
      have htS : t ⊆ S := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq ⊢
        exact ⟨hq.1, dvd_trans hq.2.1 hdvd, hn⟩
      have hexp : ∀ p ∈ t, d.factorization p = n.factorization p := by
        intro p hp
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpn : ¬ p ∣ n / d := by
          intro hpdn
          exact Nat.not_coprime_of_dvd_of_dvd hpP.one_lt hpd hpdn hcopd
        have hmul := Nat.factorization_mul hd0 hnd0
        rw [Nat.mul_div_cancel' hdvd] at hmul
        have happ := congrArg (fun e : ℕ →₀ ℕ => e p) hmul
        simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpn, add_zero] at happ
        exact happ.symm
      have hd_eq : d = g t := by
        rw [Nat.prod_primeFactors_pow_factorization hd0]
        unfold g f t
        refine prod_congr rfl ?_
        intro p hp
        exact congrArg (fun k => p ^ k) (hexp p hp)
      exact mem_image.mpr ⟨t, mem_powerset.mpr htS, hd_eq.symm⟩
  have hformula : ∏ p ∈ S, (f p + 1) = 2 * n := by
    rw [prod_add_one, ← hunit, ← himage, sum_image hinj]
  have hge2 : ∀ p ∈ S.erase 2, 1 ≤ (f p + 1).factorization 2 := by
    intro p hp
    have hpS : p ∈ S := mem_of_mem_erase hp
    have hp2 : p ≠ 2 := ne_of_mem_erase hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hodd : Odd (f p) := (hpP.odd_of_ne_two hp2).pow
    have hdvd2 : 2 ∣ f p + 1 := hodd.add_one.two_dvd
    exact (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero (f p))).mp hdvd2
  have hcard : (S.erase 2).card ≤ (∏ p ∈ S, (f p + 1)).factorization 2 := by
    rw [Nat.factorization_prod_apply (fun p hp => Nat.succ_ne_zero (f p))]
    calc
      (S.erase 2).card = ∑ p ∈ S.erase 2, (1 : ℕ) := by
        simp [sum_const, mul_one]
      _ ≤ ∑ p ∈ S.erase 2, (f p + 1).factorization 2 := sum_le_sum hge2
      _ ≤ ∑ p ∈ S, (f p + 1).factorization 2 :=
        sum_le_sum_of_subset_of_nonneg (erase_subset 2 S) (fun _ _ _ => Nat.zero_le _)
  have hdyadic : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn), ← hformula]
    exact hcard
  refine ⟨?_, hdyadic⟩
  rw [even_iff_two_dvd]
  by_contra hodd
  have hfac0 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hodd
  have h2n : (2 * n).factorization 2 = 1 := by
    have hmul := Nat.factorization_mul (by decide : 2 ≠ 0) hn
    have happ := congrArg (fun e : ℕ →₀ ℕ => e 2) hmul
    simp only [Finsupp.add_apply, Nat.prime_two.factorization_self, hfac0] at happ
    exact happ.trans (by omega)
  have hk : S.card ≤ 1 := by
    have h2not : 2 ∉ S := by
      intro h2
      exact hodd (Nat.dvd_of_mem_primeFactors h2)
    have herase : S.erase 2 = S := erase_eq_of_notMem h2not
    have hle := hcard
    rw [hformula, h2n, herase] at hle
    exact hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h0 | h1
  · have hS : S = ∅ := card_eq_zero.mp h0
    have hn1 : n = 1 := by
      rw [Nat.prod_primeFactors_pow_factorization hn]
      simp [show n.primeFactors = S from rfl, hS]
    have hone : ∏ p ∈ S, (f p + 1) = 1 := by simp [hS]
    rw [hformula, hn1] at hone
    omega
  · obtain ⟨p, hpS⟩ := card_eq_one.mp h1
    have hpmem : p ∈ S := by simp [hpS]
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hv : 0 < n.factorization p :=
      hpP.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpmem)
    have hn_pow : n = f p := by
      rw [Nat.prod_primeFactors_pow_factorization hn]
      simp [show n.primeFactors = S from rfl, hpS, f]
    have htwo : 2 ≤ f p := by
      calc
        2 ≤ p := hpP.two_le
        _ ≤ p ^ n.factorization p := le_self_pow (le_of_lt hpP.one_lt) hv.ne'
    have heqp : f p + 1 = 2 * n := by
      rw [← hformula]
      simp [hpS]
    rw [hn_pow] at heqp
    omega
