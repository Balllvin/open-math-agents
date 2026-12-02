import OMAReductions.R_mo_315828_R1

-- Step mo-315828.R1.H1: hypothesis H1 of reduction mo-315828.R1
-- Credit: @Balllvin
-- H1 := ∀ n b e : ℕ, n ≤ 30 → 2 ≤ b → 2 ≤ e → Fintype.card (Nat.Partition n) ≠ b ^ e

namespace OMA.Proof_mo_315828_R1_H1

private def nextRowAux (step : ℕ) (prev : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | m + 1, acc =>
    let n := acc.length
    let val := prev.getD n 0 + if step ≤ n then acc.getD (n - step) 0 else 0
    nextRowAux step prev m (acc ++ [val])

private def dpRows : ℕ → List (List ℕ)
  | 0 => [1 :: List.replicate 30 0]
  | k + 1 =>
    let rows := dpRows k
    let prev := rows.getD k []
    rows ++ [nextRowAux (k + 1) prev 31 []]

private def partTab : List (List ℕ) := dpRows 30

private def partVal (n k : ℕ) : ℕ := (partTab.getD k []).getD n 0

private lemma partVal_zero : ∀ n : Fin 31, partVal n.val 0 = if n.val = 0 then 1 else 0 := by
  decide

private lemma partVal_step :
    ∀ k : Fin 30, ∀ n : Fin 31,
      partVal n.val (k.val + 1) =
        partVal n.val k.val +
          if k.val + 1 ≤ n.val then partVal (n.val - (k.val + 1)) (k.val + 1) else 0 := by
  decide

private def diagVal : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490,
   627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604]

private lemma partVal_diag : ∀ n : Fin 31, partVal n.val n.val = diagVal.getD n.val 0 := by
  decide

private lemma diagVal_no_pow :
    ∀ n : Fin 31, diagVal.getD n.val 0 ≤ 5604 ∧
      ∀ b : Fin 75, ∀ e : Fin 13, 2 ≤ b.val → 2 ≤ e.val →
        diagVal.getD n.val 0 ≠ b.val ^ e.val := by
  decide

private lemma card_partLe_zero (n : ℕ) :
    Fintype.card {p : Nat.Partition n // ∀ x ∈ p.parts, x ≤ 0} = if n = 0 then 1 else 0 := by
  classical
  split_ifs with hn
  · subst hn
    have huniq : Unique {p : Nat.Partition 0 // ∀ x ∈ p.parts, x ≤ 0} :=
      { default := ⟨⟨0, by simp, rfl⟩, by simp⟩
        uniq := by
          rintro ⟨p, _⟩
          apply Subtype.ext
          apply Nat.Partition.ext
          by_contra hne
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
          have hpos := p.parts_pos hx
          have hle := Multiset.le_sum_of_mem hx
          rw [p.parts_sum] at hle
          omega }
    exact Fintype.card_unique
  · apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun ⟨p, hp⟩ => ?_⟩
    have hne : p.parts ≠ 0 := by
      intro h0
      have hsum := p.parts_sum
      rw [h0] at hsum
      simp at hsum
      exact hn hsum.symm
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := p.parts_pos hx
    have hle := hp x hx
    omega

private lemma card_partLe_succ (n k : ℕ) :
    Fintype.card {p : Nat.Partition n // ∀ x ∈ p.parts, x ≤ k + 1} =
      Fintype.card {p : Nat.Partition n // ∀ x ∈ p.parts, x ≤ k} +
      if k + 1 ≤ n then
        Fintype.card {p : Nat.Partition (n - (k + 1)) // ∀ x ∈ p.parts, x ≤ k + 1}
      else 0 := by
  classical
  let A := {p : Nat.Partition n // ∀ x ∈ p.parts, x ≤ k + 1}
  let P (x : A) : Prop := k + 1 ∈ x.val.parts
  have hsplit : Fintype.card A = Fintype.card {x : A // ¬ P x} + Fintype.card {x : A // P x} :=
    calc Fintype.card A
        = Fintype.card ({x : A // P x} ⊕ {x : A // ¬ P x}) :=
            Fintype.card_congr (Equiv.sumCompl P).symm
      _ = Fintype.card {x : A // P x} + Fintype.card {x : A // ¬ P x} := Fintype.card_sum
      _ = Fintype.card {x : A // ¬ P x} + Fintype.card {x : A // P x} := Nat.add_comm _ _
  rw [hsplit]
  congr 1
  · apply Fintype.card_congr
    refine
      { toFun := fun ⟨⟨p, hp⟩, hnot⟩ => ⟨p, fun x hx => ?_⟩
        invFun := fun ⟨p, hp⟩ => ⟨⟨p, fun x hx => (hp x hx).trans (Nat.le_succ k)⟩, ?_⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    · have hle := hp x hx
      have hne : x ≠ k + 1 := fun h => hnot (show k + 1 ∈ p.parts from h ▸ hx)
      omega
    · intro hmem
      have hle := hp (k + 1) hmem
      omega
  · split_ifs with hkn
    · apply Fintype.card_congr
      refine
        { toFun := fun ⟨⟨p, hp⟩, hmem⟩ =>
            ⟨⟨p.parts.erase (k + 1),
              fun {x} hx => p.parts_pos (Multiset.mem_of_mem_erase hx),
              by
                have h1 := congrArg Multiset.sum
                  (Multiset.cons_erase (show k + 1 ∈ p.parts from hmem))
                rw [Multiset.sum_cons, p.parts_sum] at h1
                omega⟩,
             fun x hx => hp x (Multiset.mem_of_mem_erase hx)⟩
          invFun := fun ⟨q, hq⟩ =>
            ⟨⟨⟨(k + 1) ::ₘ q.parts,
               fun {x} hx => by
                 rcases Multiset.mem_cons.mp hx with rfl | hx'
                 · omega
                 · exact q.parts_pos hx',
               by
                 rw [Multiset.sum_cons, q.parts_sum]
                 omega⟩,
              fun x hx => by
                rcases Multiset.mem_cons.mp hx with rfl | hx'
                · exact le_rfl
                · exact hq x hx'⟩,
             Multiset.mem_cons_self (k + 1) q.parts⟩
          left_inv := by
            rintro ⟨⟨p, hp⟩, hmem⟩
            apply Subtype.ext
            apply Subtype.ext
            apply Nat.Partition.ext
            exact Multiset.cons_erase hmem
          right_inv := by
            rintro ⟨q, hq⟩
            apply Subtype.ext
            apply Nat.Partition.ext
            exact Multiset.erase_cons_head (k + 1) q.parts }
    · apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun ⟨⟨p, _⟩, hmem⟩ => ?_⟩
      have hle := Multiset.le_sum_of_mem hmem
      rw [p.parts_sum] at hle
      exact hkn hle

private lemma card_partLe_eq_partVal :
    ∀ k ≤ 30, ∀ n ≤ 30,
      Fintype.card {p : Nat.Partition n // ∀ x ∈ p.parts, x ≤ k} = partVal n k := by
  intro k
  induction k with
  | zero =>
    intro _ n hn
    rw [card_partLe_zero, partVal_zero ⟨n, by omega⟩]
  | succ k ihk =>
    intro hk n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro hn
      rw [card_partLe_succ, ihk (by omega) n hn]
      rw [partVal_step ⟨k, by omega⟩ ⟨n, by omega⟩]
      congr 1
      split_ifs with hkn
      · exact ihn (n - (k + 1)) (by omega) (by omega)
      · rfl

private lemma card_partition_eq_partVal {n : ℕ} (hn : n ≤ 30) :
    Fintype.card (Nat.Partition n) = partVal n n := by
  rw [← card_partLe_eq_partVal n hn n hn]
  apply Fintype.card_congr
  exact
    { toFun := fun p => ⟨p, fun x hx => p.parts_sum ▸ Multiset.le_sum_of_mem hx⟩
      invFun := fun x => x.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

end OMA.Proof_mo_315828_R1_H1

theorem OMA.solution : OMA.R_mo_315828_R1.H1 := by
  intro n b e hn hb he
  rw [OMA.Proof_mo_315828_R1_H1.card_partition_eq_partVal hn,
      OMA.Proof_mo_315828_R1_H1.partVal_diag ⟨n, by omega⟩]
  obtain ⟨hle, hno⟩ := OMA.Proof_mo_315828_R1_H1.diagVal_no_pow ⟨n, by omega⟩
  by_cases hb75 : 75 ≤ b
  · have hbe : 5625 ≤ b ^ e :=
      calc 5625 = 75 ^ 2 := rfl
        _ ≤ b ^ 2 := Nat.pow_le_pow_left hb75 2
        _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
    omega
  · by_cases he13 : 13 ≤ e
    · have hbe : 8192 ≤ b ^ e :=
        calc 8192 = 2 ^ 13 := rfl
          _ ≤ b ^ 13 := Nat.pow_le_pow_left hb 13
          _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he13
      omega
    · exact hno ⟨b, by omega⟩ ⟨e, by omega⟩ hb he
