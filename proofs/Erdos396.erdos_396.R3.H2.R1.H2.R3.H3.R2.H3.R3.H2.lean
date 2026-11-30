import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3

open Finset

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3.H2 := by
  intro k n p hp hkn hpk hdiv
  have hkp : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
  have hn0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hvk : k + 1 ≤ padicValNat p (n + 1) :=
    (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hn0).mp hdiv
  have hsumeq :
      ∑ i ∈ range (k + 1), padicValNat p (n - i) =
        ∑ i ∈ range (k + 1), (i + 1).factorization p := by
    refine sum_congr rfl fun i hi => ?_
    have hi : i < k + 1 := mem_range.mp hi
    have hj_le : i + 1 ≤ k + 1 := Nat.succ_le_of_lt hi
    have hj_le_n : i + 1 ≤ n := hj_le.trans (Nat.succ_le_of_lt hkn)
    have hj0 : i + 1 ≠ 0 := Nat.succ_ne_zero i
    have hdiff0 : n + 1 - (i + 1) ≠ 0 := by
      have : i + 1 ≤ n := hj_le_n
      omega
    have hsub : n - i = n + 1 - (i + 1) := by omega
    have hvj : padicValNat p (i + 1) < k + 1 := by
      by_contra hge
      have hle : k + 1 ≤ padicValNat p (i + 1) := Nat.not_lt.mp hge
      have hdvdj : p ^ (k + 1) ∣ i + 1 :=
        (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hj0).mpr hle
      have hle_j : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hdvdj
      have hlt_j : i + 1 ≤ k + 1 := hj_le
      omega
    have hle_val : padicValNat p (i + 1) ≤ padicValNat p (n + 1 - (i + 1)) := by
      refine (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hdiff0).mp ?_
      refine Nat.dvd_sub ?_ ?_
      · exact (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hn0).mpr
          (le_trans (Nat.le_of_lt hvj) hvk)
      · exact (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hj0).mpr (Nat.le_refl _)
    have hlt_val : padicValNat p (n + 1 - (i + 1)) < padicValNat p (i + 1) + 1 := by
      by_contra hge
      have hge' : padicValNat p (i + 1) + 1 ≤ padicValNat p (n + 1 - (i + 1)) :=
        Nat.not_lt.mp hge
      have hd_diff : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 - (i + 1) :=
        (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hdiff0).mpr hge'
      have hd_n : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 :=
        (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hn0).mpr
          (le_trans (Nat.succ_le_of_lt hvj) hvk)
      have hcancel : n + 1 - (i + 1) + (i + 1) = n + 1 :=
        Nat.sub_add_cancel (hj_le_n.trans (Nat.le_succ n))
      have hdj : p ^ (padicValNat p (i + 1) + 1) ∣ i + 1 :=
        (Nat.dvd_add_iff_right hd_diff).mpr (hcancel.symm ▸ hd_n)
      have : padicValNat p (i + 1) + 1 ≤ padicValNat p (i + 1) :=
        (padicValNat_dvd_iff_le_of_ne_one hp.ne_one hj0).mp hdj
      omega
    rw [hsub, Nat.factorization_def (i + 1) hp]
    omega
  have hprod :
      (∏ i ∈ range (k + 1), (i + 1)).factorization p =
        ∑ i ∈ range (k + 1), (i + 1).factorization p :=
    Nat.factorization_prod_apply fun i _ => Nat.succ_ne_zero i
  rw [hsumeq, ← hprod, Finset.prod_range_add_one_eq_factorial]
  exact (Nat.factorization_factorial_le_div_pred hp (k + 1)).trans (Nat.div_le_self _ _)
