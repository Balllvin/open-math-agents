import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R1

/-!
# Proof of `ElliottHalberstamConjecture.elliott_halberstam.R1.H1`

Reduces arbitrary real parameters `θ < 1`, `A > 0`, and `C > 0` for all `x > 2`
to discrete exponents `1 - 1 / (k + 2)`, natural log powers `m`, and unit constant for `x ≥ X₀`.
-/

-- Step ElliottHalberstamConjecture.elliott_halberstam.R1.H1: hypothesis H1 of reduction ElliottHalberstamConjecture.elliott_halberstam.R1
-- Credit: @Balllvin

open ElliottHalberstamConjecture

namespace OMA.Proof_ElliottHalberstamConjecture_elliott_halberstam_R1_H1

private lemma E_nonneg (x q : ℕ) (hq : 1 ≤ q) : 0 ≤ E x q := by
  have : NeZero q := ⟨by omega⟩
  unfold E
  let f : (ZMod q)ˣ → ℝ :=
    fun a => |(x.primeCountingMod q a : ℝ) - (x.primeCounting : ℝ) / (q.totient : ℝ)|
  exact le_trans (abs_nonneg _) (le_ciSup (f := f) (Set.finite_range f).bddAbove 1)

private lemma one_lt_log_of_two_lt {x : ℕ} (hx : 2 < x) : 1 < Real.log (x : ℝ) := by
  have hx3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 3 ≤ x by omega)
  have hexp : Real.exp 1 < (x : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hx3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (x : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp

end OMA.Proof_ElliottHalberstamConjecture_elliott_halberstam_R1_H1

theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1.H1 := by
  intro h θ hθ A hA
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - θ))
  have hk2pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hθk : θ ≤ 1 - 1 / ((k : ℝ) + 2) := by
    have hlt : 1 / (1 - θ) < (k : ℝ) + 2 := by linarith
    have hinv : 1 / ((k : ℝ) + 2) < 1 - θ := by
      rw [div_lt_iff₀ hk2pos]
      have := (div_lt_iff₀ h1θ).mp hlt
      linarith
    linarith
  obtain ⟨m, hm⟩ := exists_nat_ge A
  obtain ⟨X₀, hX₀⟩ := h k m
  let S (x : ℕ) : ℝ := ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q
  have hS_nonneg : ∀ x : ℕ, 0 ≤ S x := fun x =>
    Finset.sum_nonneg fun q hq =>
      OMA.Proof_ElliottHalberstamConjecture_elliott_halberstam_R1_H1.E_nonneg x q
        (Finset.mem_Icc.mp hq).1
  let term (x : ℕ) : ℝ := S x * Real.log (x : ℝ) ^ A / (x : ℝ)
  have hterm_nonneg : ∀ x ∈ Finset.Ico 3 X₀, 0 ≤ term x := by
    intro x hx
    have hx2 : 2 < x := by have := (Finset.mem_Ico.mp hx).1; omega
    have hlog : 0 < Real.log (x : ℝ) := lt_trans zero_lt_one
      (OMA.Proof_ElliottHalberstamConjecture_elliott_halberstam_R1_H1.one_lt_log_of_two_lt hx2)
    have hpow : 0 < Real.log (x : ℝ) ^ A := Real.rpow_pos_of_pos hlog A
    have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
    exact div_nonneg (mul_nonneg (hS_nonneg x) hpow.le) hxpos.le
  let C : ℝ := 1 + ∑ x ∈ Finset.Ico 3 X₀, term x
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    linarith [Finset.sum_nonneg hterm_nonneg]
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, ?_⟩
  intro x hx2
  have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hlog1 : 1 < Real.log (x : ℝ) :=
    OMA.Proof_ElliottHalberstamConjecture_elliott_halberstam_R1_H1.one_lt_log_of_two_lt hx2
  have hlogpos : 0 < Real.log (x : ℝ) := lt_trans zero_lt_one hlog1
  have hpowA : 0 < Real.log (x : ℝ) ^ A := Real.rpow_pos_of_pos hlogpos A
  by_cases hxX : X₀ ≤ x
  · have hpow_le : (x : ℝ) ^ θ ≤ (x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hθk
    have hfl : ⌊(x : ℝ) ^ θ⌋₊ ≤ ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊ :=
      Nat.floor_mono hpow_le
    have hsum_le : S x ≤ ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊, E x q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl)
        (fun q hq _ => OMA.Proof_ElliottHalberstamConjecture_elliott_halberstam_R1_H1.E_nonneg x q
          (Finset.mem_Icc.mp hq).1)
    have hlog_pow : Real.log (x : ℝ) ^ A ≤ Real.log (x : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog1.le hm
    have hdiv_le : (x : ℝ) / Real.log (x : ℝ) ^ m ≤ (x : ℝ) / Real.log (x : ℝ) ^ A :=
      div_le_div_of_nonneg_left hxpos.le hpowA hlog_pow
    have hmul_le : (x : ℝ) / Real.log (x : ℝ) ^ A ≤ C * (x : ℝ) / Real.log (x : ℝ) ^ A := by
      have : (x : ℝ) ≤ C * (x : ℝ) := by nlinarith
      exact div_le_div_of_nonneg_right this hpowA.le
    exact (hsum_le.trans (hX₀ x hxX)).trans (hdiv_le.trans hmul_le)
  · have hxmem : x ∈ Finset.Ico 3 X₀ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsingle : term x ≤ C := by
      have h1 : term x ≤ ∑ y ∈ Finset.Ico 3 X₀, term y :=
        Finset.single_le_sum hterm_nonneg hxmem
      dsimp only [C]
      linarith
    have hmul : term x * (x : ℝ) / Real.log (x : ℝ) ^ A ≤ C * (x : ℝ) / Real.log (x : ℝ) ^ A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsingle hxpos.le) hpowA.le
    have hsimp : term x * (x : ℝ) / Real.log (x : ℝ) ^ A = S x := by
      dsimp only [term]
      field_simp [hxpos.ne', hpowA.ne']
    rw [hsimp] at hmul
    exact hmul
