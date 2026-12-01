import OMAReductions.R_mse_997604_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Real Set

theorem OMA.solution : OMA.R_mse_997604_R1_H1_R1.H1 := by
  intro a b ha hab
  let f : ℝ → ℝ := fun x => x / 4 - x / (160 * log x)
  have hmono : MonotoneOn f (Ici 2) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => 1 / 4 - ((log x - 1) / (log x) ^ 2) / 160)
      (convex_Ici (2 : ℝ)) ?_ ?_ ?_
    · have hlog : ContinuousOn log (Ici (2 : ℝ)) :=
        continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx)
      have hden : ContinuousOn (fun x => 160 * log x) (Ici (2 : ℝ)) :=
        hlog.const_mul 160
      have hne : ∀ x ∈ Ici (2 : ℝ), 160 * log x ≠ 0 := by
        intro x hx
        have hx2 : (2 : ℝ) ≤ x := hx
        have hpos : 0 < log x := log_pos (by linarith)
        positivity
      exact (continuousOn_id.div_const (4 : ℝ)).sub (continuousOn_id.div hden hne)
    · intro x hx
      rw [interior_Ici] at hx
      have hx2 : (2 : ℝ) < x := hx
      have hx0 : x ≠ 0 := by linarith
      have hlogpos : 0 < log x := log_pos (by linarith)
      have hlogne : log x ≠ 0 := ne_of_gt hlogpos
      have hlogd : HasDerivAt log x⁻¹ x := hasDerivAt_log hx0
      have hquot : HasDerivAt (fun t => t / log t) ((log x - 1) / (log x) ^ 2) x := by
        have h := (hasDerivAt_id x).div hlogd hlogne
        simp only [id_eq, mul_inv_cancel₀ hx0] at h
        have hfun : (id / log) = fun t => t / log t := by
          ext t
          rfl
        have hder : (1 * log x - 1) / log x ^ 2 = (log x - 1) / (log x) ^ 2 := by
          ring
        rw [hfun, hder] at h
        exact h
      have h1 : HasDerivAt (fun t => t / 4) ((1 : ℝ) / 4) x :=
        (hasDerivAt_id x).div_const 4
      have h2 : HasDerivAt (fun t => (t / log t) / 160)
          (((log x - 1) / (log x) ^ 2) / 160) x :=
        hquot.div_const 160
      have hf : HasDerivAt (fun t => t / 4 - (t / log t) / 160)
          (1 / 4 - ((log x - 1) / (log x) ^ 2) / 160) x :=
        h1.sub h2
      have heq : (fun t => t / 4 - (t / log t) / 160) = f := by
        ext t
        simp only [f, div_div, mul_comm]
      rw [heq] at hf
      exact hf.hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx2 : (2 : ℝ) < x := hx
      have hlogpos : 0 < log x := log_pos (by linarith)
      have hden : 0 < 160 * (log x) ^ 2 := by positivity
      have hrewrite : ((log x - 1) / (log x) ^ 2) / 160 =
          (log x - 1) / (160 * (log x) ^ 2) := by
        rw [div_div, mul_comm]
      rw [hrewrite, sub_nonneg, div_le_iff₀ hden]
      nlinarith [sq_nonneg (80 * log x - 1)]
  have ha' : a ∈ Ici (2 : ℝ) := ha
  have hb' : b ∈ Ici (2 : ℝ) := ha.trans hab
  simpa [f] using hmono ha' hb' hab
