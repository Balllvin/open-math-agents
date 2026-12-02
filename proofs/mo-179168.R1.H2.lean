import OMAReductions.R_mo_179168_R1

-- Step mo-179168.R1.H2: hypothesis H2 of reduction mo-179168.R1
-- Credit: @Balllvin
-- H2 := ∀ (K V ι : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]     (v : ι → V), (∀ s : Finset ι, ∃ f : V →ₗ[K] K, ∀ i ∈ s, f (v i) ≠ 0) →     ∃ f : V →ₗ[K] K, ∀ i, f (v i) ≠ 0

theorem OMA.solution : OMA.R_mo_179168_R1.H2 := by
  intro K V ι _ _ _ _ v hfin
  letI : TopologicalSpace K := ⊥
  haveI : DiscreteTopology K := ⟨rfl⟩
  let L : Set (V → K) :=
    (⋂ x : V, ⋂ y : V, {f : V → K | f (x + y) = f x + f y}) ∩
    (⋂ c : K, ⋂ x : V, {f : V → K | f (c • x) = c * f x})
  have hL_closed : IsClosed L := by
    refine IsClosed.inter ?_ ?_
    · refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
      change IsClosed ((fun f : V → K => (f (x + y), f x, f y)) ⁻¹'
        {p : K × K × K | p.1 = p.2.1 + p.2.2})
      exact (isClosed_discrete _).preimage
        ((continuous_apply (x + y)).prodMk
          ((continuous_apply x).prodMk (continuous_apply y)))
    · refine isClosed_iInter fun c => isClosed_iInter fun x => ?_
      change IsClosed ((fun f : V → K => (f (c • x), f x)) ⁻¹'
        {p : K × K | p.1 = c * p.2})
      exact (isClosed_discrete _).preimage
        ((continuous_apply (c • x)).prodMk (continuous_apply x))
  have hL_compact : IsCompact L := hL_closed.isCompact
  let C : ι → Set (V → K) := fun i => {f : V → K | f (v i) ≠ 0}
  have hC_closed : ∀ i, IsClosed (C i) := fun i => by
    change IsClosed ((fun f : V → K => f (v i)) ⁻¹' {a : K | a ≠ 0})
    exact (isClosed_discrete _).preimage (continuous_apply (v i))
  have hne : (L ∩ ⋂ i, C i).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨s, hs⟩ := hL_compact.elim_finite_subfamily_closed C hC_closed hemp
    obtain ⟨f, hf⟩ := hfin s
    have hmem : (f : V → K) ∈ L ∩ ⋂ i ∈ s, C i := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [Set.mem_iInter, Set.mem_setOf_eq]
        exact fun x y => f.map_add x y
      · simp only [Set.mem_iInter, Set.mem_setOf_eq]
        exact fun c x => f.map_smul c x
      · simp only [Set.mem_iInter, Set.mem_setOf_eq, C]
        exact hf
    rw [hs] at hmem
    exact hmem
  obtain ⟨f, ⟨hadd, hsmul⟩, hne0⟩ := hne
  simp only [Set.mem_iInter, Set.mem_setOf_eq, C] at hadd hsmul hne0
  exact ⟨⟨⟨f, hadd⟩, hsmul⟩, hne0⟩
