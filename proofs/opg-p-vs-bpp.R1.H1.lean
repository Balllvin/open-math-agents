import OMAReductions.R_opg_p_vs_bpp_R1

-- Step opg-p-vs-bpp.R1.H1: hypothesis H1 of reduction opg-p-vs-bpp.R1
-- Credit: @Balllvin

open Computability

private lemma card_true_add_card_false (N : ℕ) (f : ℕ → Bool) :
    ((Finset.range N).filter fun r => f r = true).card +
      ((Finset.range N).filter fun r => f r = false).card = N := by
  have hdisj : Disjoint ((Finset.range N).filter fun r => f r = true)
      ((Finset.range N).filter fun r => f r = false) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter] at hr1 hr2
    simp_all
  have hunion : ((Finset.range N).filter fun r => f r = true) ∪
      ((Finset.range N).filter fun r => f r = false) = Finset.range N := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    · intro hr
      cases hfr : f r
      · exact Or.inr ⟨hr, rfl⟩
      · exact Or.inl ⟨hr, rfl⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]

theorem OMA.solution : OMA.R_opg_p_vs_bpp_R1.H1 := by
  intro hderand L ⟨p, V, hV, hacc⟩
  have hgap : ∀ x : ℕ,
      let m := p.eval (encodeNat x).length
      let c := ((Finset.range (2 ^ m)).filter fun r => V (Nat.pair x r) = true).card
      3 * c ≤ 2 ^ m ∨ 2 * 2 ^ m ≤ 3 * c := by
    intro x
    dsimp only
    have hx := hacc x
    cases hLx : L x with
    | true =>
      rw [hLx] at hx
      exact Or.inr hx
    | false =>
      rw [hLx] at hx
      have hsum := card_true_add_card_false (2 ^ p.eval (encodeNat x).length) (fun r => V (Nat.pair x r))
      exact Or.inl (by omega)
  have hEq :
      (fun x : ℕ =>
        decide (2 ^ p.eval (encodeNat x).length <
          2 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x r) = true).card)) = L := by
    funext x
    have hx := hacc x
    have hpos : 0 < 2 ^ p.eval (encodeNat x).length := Nat.two_pow_pos _
    cases hLx : L x with
    | true =>
      rw [hLx] at hx
      exact decide_eq_true (by omega)
    | false =>
      rw [hLx] at hx
      have hsum := card_true_add_card_false (2 ^ p.eval (encodeNat x).length) (fun r => V (Nat.pair x r))
      exact decide_eq_false (by omega)
  simpa [hEq] using hderand p V hV hgap
