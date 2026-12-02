import OMAReductions.R_oeis_a016742_R2

/-!
# Proof of `oeis-a016742.R2.H2`

Proves multiplicativity of regular Hadamard matrices via the Kronecker product indexed
through `finProdFinEquiv`.
-/

-- Step oeis-a016742.R2.H2: hypothesis H2 of reduction oeis-a016742.R2
-- Credit: @Balllvin

open Matrix OMA.S_oeis_a016742

theorem OMA.solution : OMA.R_oeis_a016742_R2.H2 := by
  rintro a b _ _ ⟨A, hApm, hAA, sA, hArow, hAcol⟩ ⟨B, hBpm, hBB, sB, hBrow, hBcol⟩
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  let C : Matrix (Fin (a * b)) (Fin (a * b)) ℤ :=
    fun i j => A (e.symm i).1 (e.symm j).1 * B (e.symm i).2 (e.symm j).2
  have hAentry : ∀ i k : Fin a, ∑ j : Fin a, A i j * A k j = if i = k then (a : ℤ) else 0 := by
    intro i k
    have h := congrFun (congrFun hAA i) k
    simpa [mul_apply, transpose_apply, Matrix.smul_apply, one_apply, smul_eq_mul] using h
  have hBentry : ∀ i k : Fin b, ∑ j : Fin b, B i j * B k j = if i = k then (b : ℤ) else 0 := by
    intro i k
    have h := congrFun (congrFun hBB i) k
    simpa [mul_apply, transpose_apply, Matrix.smul_apply, one_apply, smul_eq_mul] using h
  refine ⟨C, ?_, ?_, sA * sB, ?_, ?_⟩
  · intro i j
    rcases hApm (e.symm i).1 (e.symm j).1 with h1 | h1 <;>
      rcases hBpm (e.symm i).2 (e.symm j).2 with h2 | h2 <;>
      simp [C, h1, h2]
  · ext i k
    simp only [mul_apply, transpose_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    calc ∑ j : Fin (a * b), C i j * C k j
        = ∑ p : Fin a × Fin b, C i (e p) * C k (e p) :=
            (Equiv.sum_comp e (fun j => C i j * C k j)).symm
      _ = ∑ p : Fin a × Fin b,
            (A (e.symm i).1 p.1 * A (e.symm k).1 p.1) *
            (B (e.symm i).2 p.2 * B (e.symm k).2 p.2) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [C, Equiv.symm_apply_apply]
            ring
      _ = (∑ j₁ : Fin a, A (e.symm i).1 j₁ * A (e.symm k).1 j₁) *
          (∑ j₂ : Fin b, B (e.symm i).2 j₂ * B (e.symm k).2 j₂) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = (if (e.symm i).1 = (e.symm k).1 then (a : ℤ) else 0) *
          (if (e.symm i).2 = (e.symm k).2 then (b : ℤ) else 0) := by
            rw [hAentry, hBentry]
      _ = ((a * b : ℕ) : ℤ) * if i = k then 1 else 0 := by
            by_cases hik : i = k
            · subst hik; simp [Nat.cast_mul]
            · have hne : e.symm i ≠ e.symm k := fun h => hik (e.symm.injective h)
              have hne' : (e.symm i).1 ≠ (e.symm k).1 ∨ (e.symm i).2 ≠ (e.symm k).2 := by
                by_contra h
                push Not at h
                exact hne (Prod.ext h.1 h.2)
              rcases hne' with h1 | h2
              · simp [hik, h1]
              · simp [hik, h2]
  · intro i
    calc ∑ j : Fin (a * b), C i j
        = ∑ p : Fin a × Fin b, C i (e p) := (Equiv.sum_comp e (fun j => C i j)).symm
      _ = ∑ p : Fin a × Fin b, A (e.symm i).1 p.1 * B (e.symm i).2 p.2 := by
            refine Finset.sum_congr rfl fun p _ => by simp only [C, Equiv.symm_apply_apply]
      _ = (∑ j₁ : Fin a, A (e.symm i).1 j₁) * (∑ j₂ : Fin b, B (e.symm i).2 j₂) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = sA * sB := by rw [hArow, hBrow]
  · intro j
    calc ∑ i : Fin (a * b), C i j
        = ∑ p : Fin a × Fin b, C (e p) j := (Equiv.sum_comp e (fun i => C i j)).symm
      _ = ∑ p : Fin a × Fin b, A p.1 (e.symm j).1 * B p.2 (e.symm j).2 := by
            refine Finset.sum_congr rfl fun p _ => by simp only [C, Equiv.symm_apply_apply]
      _ = (∑ i₁ : Fin a, A i₁ (e.symm j).1) * (∑ i₂ : Fin b, B i₂ (e.symm j).2) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = sA * sB := by rw [hAcol, hBcol]
