import OMAReductions.R_Schanuel_schanuel_conjecture_R1

/-!
# Proof of `Schanuel.schanuel_conjecture.R1.H1`

Reduces Schanuel's conjecture for an arbitrary `ℚ`-linearly independent tuple `z : Fin n → ℂ`
to a positive-integer rescaling `w = m • z` satisfying `1 ≤ ‖w i‖` and `1 ≤ ‖w i - w j‖` (`i ≠ j`),
using `adjoin ℚ (w, exp w) ≤ adjoin ℚ (z, exp z)` via `exp (m * z_i) = (exp z_i) ^ m` and
`AlgebraicIndependent.cardinalMk_le_trdeg`.
-/

-- Step Schanuel.schanuel_conjecture.R1.H1: hypothesis H1 of reduction Schanuel.schanuel_conjecture.R1
-- Credit: @Balllvin

open IntermediateField
open scoped Real Complex

theorem OMA.solution : OMA.R_Schanuel_schanuel_conjecture_R1.H1 := by
  intro h n z hz
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hz_ne : ∀ i : Fin n, z i ≠ 0 := hz.ne_zero
  have hz_sub_ne : ∀ i j : Fin n, i ≠ j → z i - z j ≠ 0 :=
    fun i j hij => sub_ne_zero.mpr (hz.injective.ne hij)
  let m : ℕ :=
    1 + ∑ i : Fin n, ⌈(1 : ℝ) / ‖z i‖⌉₊ +
      ∑ i : Fin n, ∑ j : Fin n, ⌈(1 : ℝ) / ‖z i - z j‖⌉₊
  have hm_ge_norm : ∀ i : Fin n, (1 : ℝ) / ‖z i‖ ≤ (m : ℝ) := by
    intro i
    have h1 : ⌈(1 : ℝ) / ‖z i‖⌉₊ ≤ ∑ k : Fin n, ⌈(1 : ℝ) / ‖z k‖⌉₊ :=
      Finset.single_le_sum (f := fun k : Fin n => ⌈(1 : ℝ) / ‖z k‖⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ⌈(1 : ℝ) / ‖z i‖⌉₊ ≤ m := by dsimp only [m]; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
  have hm_ge_diff : ∀ i j : Fin n, (1 : ℝ) / ‖z i - z j‖ ≤ (m : ℝ) := by
    intro i j
    have h1 : ⌈(1 : ℝ) / ‖z i - z j‖⌉₊ ≤ ∑ k : Fin n, ⌈(1 : ℝ) / ‖z i - z k‖⌉₊ :=
      Finset.single_le_sum (f := fun k : Fin n => ⌈(1 : ℝ) / ‖z i - z k‖⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ k : Fin n, ⌈(1 : ℝ) / ‖z i - z k‖⌉₊ ≤
        ∑ a : Fin n, ∑ b : Fin n, ⌈(1 : ℝ) / ‖z a - z b‖⌉₊ :=
      Finset.single_le_sum (f := fun a : Fin n => ∑ b : Fin n, ⌈(1 : ℝ) / ‖z a - z b‖⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h3 : ⌈(1 : ℝ) / ‖z i - z j‖⌉₊ ≤ m := by dsimp only [m]; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h3)
  let w : Fin n → ℂ := fun i => (m : ℂ) * z i
  have hw_lin : LinearIndependent ℚ w := by
    have hm_q : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by dsimp only [m]; omega)
    have hfun : w = (m : ℚ) • z := by
      ext i
      simp [w, Algebra.smul_def]
    rw [hfun]
    exact hz.units_smul (fun _ => Units.mk0 (m : ℚ) hm_q)
  have hw_norm : ∀ i : Fin n, 1 ≤ ‖w i‖ := by
    intro i
    have hpos : 0 < ‖z i‖ := norm_pos_iff.mpr (hz_ne i)
    have hle := hm_ge_norm i
    calc (1 : ℝ) = ((1 : ℝ) / ‖z i‖) * ‖z i‖ := (div_mul_cancel₀ 1 hpos.ne').symm
      _ ≤ (m : ℝ) * ‖z i‖ := mul_le_mul_of_nonneg_right hle hpos.le
      _ = ‖w i‖ := by simp [w]
  have hw_sep : ∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖ := by
    intro i j hij
    have hpos : 0 < ‖z i - z j‖ := norm_pos_iff.mpr (hz_sub_ne i j hij)
    have hle := hm_ge_diff i j
    calc (1 : ℝ) = ((1 : ℝ) / ‖z i - z j‖) * ‖z i - z j‖ := (div_mul_cancel₀ 1 hpos.ne').symm
      _ ≤ (m : ℝ) * ‖z i - z j‖ := mul_le_mul_of_nonneg_right hle hpos.le
      _ = ‖w i - w j‖ := by
        have hsub : w i - w j = (m : ℂ) * (z i - z j) := by dsimp only [w]; ring
        rw [hsub, norm_mul]
        simp
  obtain ⟨t, ht_mem, ht_ind⟩ := h n w hn1 hw_lin hw_norm hw_sep
  let Kz := adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))
  have hsub : adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w)) ≤ Kz := by
    rw [adjoin_le_iff]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have hm_mem : (m : ℂ) ∈ Kz := Kz.natCast_mem m
      have hz_mem : z i ∈ Kz := subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)
      exact Kz.mul_mem hm_mem hz_mem
    · have hexp_mem : Complex.exp (z i) ∈ Kz := subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩)
      have heq : (Complex.exp ∘ w) i = (Complex.exp (z i)) ^ m := by
        simp [w, Complex.exp_nat_mul]
      rw [heq]
      exact Kz.pow_mem hexp_mem m
  let t' : Fin n → Kz := fun i => ⟨t i, hsub (ht_mem i)⟩
  have ht'_ind : AlgebraicIndependent ℚ t' := by
    rw [algebraicIndependent_iff_injective_aeval] at ht_ind ⊢
    have hcomp : (MvPolynomial.aeval t : MvPolynomial (Fin n) ℚ →ₐ[ℚ] ℂ) =
        Kz.val.comp (MvPolynomial.aeval t') := by
      ext i
      simp [t']
    intro p q hpq
    exact ht_ind (by rw [hcomp]; exact congrArg Kz.val hpq)
  simpa using ht'_ind.cardinalMk_le_trdeg
