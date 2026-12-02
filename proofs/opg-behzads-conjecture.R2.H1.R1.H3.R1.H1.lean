import OMAReductions.R_opg_behzads_conjecture_R2_H1_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte

-- Step opg-behzads-conjecture.R2.H1.R1.H3.R1.H1:
-- Every connected 5-regular simple graph on Fin n admits two edge-disjoint matchings
-- covering every vertex whose unmatched sets are independent.
-- Credit: @Balllvin

/-!
# Good Edge-Disjoint Matchings in `5`-Regular Graphs

We prove `OMA.R_opg_behzads_conjecture_R2_H1_R1_H3_R1.H1`: every (connected) `5`-regular
simple graph `G` on `Fin n` admits edge-disjoint matchings `M₅, M₆` covering all vertices
such that both unmatched sets `I₅, I₆` are independent.

## Proof Outline
1. Take any maximal matching `M₅` of `G`. Maximality ensures that `I₅ = V \ V(M₅)` is an
   independent set. By handshaking, `5 * n = 2 * |E(G)|`, so `n` is even.
2. Let `G' = G \ M₅`, and form an auxiliary simple graph `H` on `Fin n ⊕ D`, where `D`
   consists of one dummy vertex `d_e` for each `e ∈ M₅` plus one extra vertex if `|M₅|` is
   odd (making `|V(H)|` even):
   - on `Fin n`, `H` has the edges of `G'`;
   - each `d_e` is adjacent to the two endpoints of `e`;
   - `D` induces a clique.
3. We verify Tutte's condition `o(H - S) ≤ |S|` for every `S ⊆ V(H)` via a `10×` integer
   credit count:
   - Because `D` is a clique, at most one odd component of `H - S` meets `D \ S_D`.
   - Every odd component `K` disjoint from `D \ S_D` satisfies
     `10 ≤ 5 * |K ∩ V(M₅)| + 2 * e_{G'}(K, S_V)`.
   - Summing over all such components yields
     `10 * |goodComps| ≤ 5 * (2 * |S_D|) + 2 * (5 * |S_V|) = 10 * |S|`,
     so `o(H - S) ≤ |S| + 1`.
   - Since `|V(H)|` is even, `o(H - S) ≡ |S| (mod 2)`, forcing `o(H - S) ≤ |S|`.
4. By Tutte's theorem (`SimpleGraph.tutte`), `H` has a perfect matching `M*`. Restricting
   `M*` to `Fin n` gives a matching `M₆₀` in `G'` that covers every vertex of `I₅` and hits
   at least one endpoint of every edge `e ∈ M₅`. Extending `M₆₀` to a maximal matching `M₆`
   of `G'` yields the desired pair `(M₅, M₆)`.
-/

namespace OMA.BehzadH1

open SimpleGraph

private def IsEdgeMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  (∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f)

private def Covered {n : ℕ} (M : Finset (Sym2 (Fin n))) (v : Fin n) : Prop :=
  ∃ e ∈ M, v ∈ e

private lemma exists_maximal_matching {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M₀ : Finset (Sym2 (Fin n))) (hM₀ : IsEdgeMatching G M₀) :
    ∃ M : Finset (Sym2 (Fin n)),
      M₀ ⊆ M ∧ IsEdgeMatching G M ∧
      (∀ u v, G.Adj u v → Covered M u ∨ Covered M v) := by
  classical
  let valid : Finset (Finset (Sym2 (Fin n))) :=
    G.edgeFinset.powerset.filter (fun M => M₀ ⊆ M ∧ IsEdgeMatching G M)
  have hM₀_mem : M₀ ∈ valid := by
    simp only [valid, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, Finset.Subset.rfl, hM₀⟩
    intro e he
    exact G.mem_edgeFinset.mpr (hM₀.1 e he)
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image valid Finset.card ⟨M₀, hM₀_mem⟩
  simp only [valid, Finset.mem_filter, Finset.mem_powerset] at hM_mem
  refine ⟨M, hM_mem.2.1, hM_mem.2.2, ?_⟩
  intro u v huv
  by_contra h
  push Not at h
  obtain ⟨hu, hv⟩ := h
  have hnot : s(u, v) ∉ M := fun hmem => hu ⟨s(u, v), hmem, Sym2.mem_mk_left u v⟩
  let M' := insert s(u, v) M
  have hM'_match : IsEdgeMatching G M' := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | heM
      · exact G.mem_edgeSet.mpr huv
      · exact hM_mem.2.2.1 e heM
    · intro e he f hf x hxe hxf
      rcases Finset.mem_insert.mp he with rfl | heM <;>
      rcases Finset.mem_insert.mp hf with rfl | hfM
      · rfl
      · exfalso
        rcases Sym2.mem_iff.mp hxe with rfl | rfl
        · exact hu ⟨f, hfM, hxf⟩
        · exact hv ⟨f, hfM, hxf⟩
      · exfalso
        rcases Sym2.mem_iff.mp hxf with rfl | rfl
        · exact hu ⟨e, heM, hxe⟩
        · exact hv ⟨e, heM, hxe⟩
      · exact hM_mem.2.2.2 e heM f hfM x hxe hxf
  have hM'_mem : M' ∈ valid := by
    simp only [valid, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, hM_mem.2.1.trans (Finset.subset_insert _ _), hM'_match⟩
    intro e he
    exact G.mem_edgeFinset.mpr (hM'_match.1 e he)
  have hle := hM_max M' hM'_mem
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

private lemma even_of_reg5 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 5) : Even n := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hlhs : ∑ v : Fin n, G.degree v = 5 * n := by
    simp [hreg.degree_eq, mul_comm]
  rw [hlhs] at hsum
  refine ⟨G.edgeFinset.card - 2 * n, ?_⟩
  omega

private def deleteMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ s(u, v) ∉ M
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

private lemma deleteMatching_le {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) :
    deleteMatching G M ≤ G :=
  fun _ _ h => h.1

private lemma deleteMatching_degree_uncov {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Finset (Sym2 (Fin n))) [DecidableRel (deleteMatching G M).Adj]
    {v : Fin n} (hv : ¬ Covered M v) :
    (deleteMatching G M).degree v = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [mem_neighborFinset, mem_neighborFinset]
  change (G.Adj v w ∧ s(v, w) ∉ M) ↔ G.Adj v w
  exact and_iff_left_iff_imp.mpr (fun _ hmem => hv ⟨s(v, w), hmem, Sym2.mem_mk_left v w⟩)

private lemma deleteMatching_degree_cov {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Finset (Sym2 (Fin n))) [DecidableRel (deleteMatching G M).Adj]
    (hM : IsEdgeMatching G M) {v : Fin n} (hv : Covered M v) :
    (deleteMatching G M).degree v + 1 = G.degree v := by
  obtain ⟨e, heM, hve⟩ := hv
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  have hvw : G.Adj v w := G.mem_edgeSet.mp (hM.1 _ heM)
  have hnb : (deleteMatching G M).neighborFinset v = (G.neighborFinset v).erase w := by
    ext z
    rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
    change (G.Adj v z ∧ s(v, z) ∉ M) ↔ z ≠ w ∧ G.Adj v z
    constructor
    · rintro ⟨hvz, hnot⟩
      exact ⟨fun hzw => hnot (hzw ▸ heM), hvz⟩
    · rintro ⟨hzw, hvz⟩
      refine ⟨hvz, fun hmem => hzw ?_⟩
      have heq := hM.2 s(v, z) hmem s(v, w) heM v (Sym2.mem_mk_left v z) (Sym2.mem_mk_left v w)
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exfalso; exact G.ne_of_adj hvw h1
  have hwmem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem hwmem]
  have hpos : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨w, hwmem⟩
  omega

private lemma deleteMatching_degree_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (M : Finset (Sym2 (Fin n))) [DecidableRel (deleteMatching G M).Adj] (v : Fin n) :
    (deleteMatching G M).degree v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card (fun w hw =>
    (G.mem_neighborFinset v w).mpr (((deleteMatching G M).mem_neighborFinset v w).mp hw).1)

private def auxGraph {n : ℕ} (G : SimpleGraph (Fin n)) (M₅ : Finset (Sym2 (Fin n))) :
    SimpleGraph (Fin n ⊕ ({ e : Sym2 (Fin n) // e ∈ M₅ } ⊕ Fin (M₅.card % 2))) where
  Adj
  | Sum.inl u, Sum.inl v => (deleteMatching G M₅).Adj u v
  | Sum.inl u, Sum.inr d => match d with | Sum.inl e => u ∈ e.1 | Sum.inr _ => False
  | Sum.inr d, Sum.inl u => match d with | Sum.inl e => u ∈ e.1 | Sum.inr _ => False
  | Sum.inr d₁, Sum.inr d₂ => d₁ ≠ d₂
  symm := ⟨by
    rintro (u | d₁) (v | d₂) h
    · exact (deleteMatching G M₅).symm.symm _ _ h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | d) h
    · exact (deleteMatching G M₅).loopless.irrefl u h
    · exact h rfl⟩

private lemma aux_even_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 5) (M₅ : Finset (Sym2 (Fin n))) :
    Even (Fintype.card (Fin n ⊕ ({ e : Sym2 (Fin n) // e ∈ M₅ } ⊕ Fin (M₅.card % 2)))) := by
  obtain ⟨k, hk⟩ := even_of_reg5 G hreg
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_fin]
  refine ⟨k + (M₅.card + M₅.card % 2) / 2, ?_⟩
  omega

private lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; by_cases hp : p x <;> simp [hp]
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private lemma aux_not_tutte_violator {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 5) (M₅ : Finset (Sym2 (Fin n)))
    (hM₅ : IsEdgeMatching G M₅)
    (hmax : ∀ u v, G.Adj u v → Covered M₅ u ∨ Covered M₅ v) :
    ∀ S : Set (Fin n ⊕ ({ e : Sym2 (Fin n) // e ∈ M₅ } ⊕ Fin (M₅.card % 2))),
      ¬ (auxGraph G M₅).IsTutteViolator S := by
  classical
  intro S
  let D := { e : Sym2 (Fin n) // e ∈ M₅ } ⊕ Fin (M₅.card % 2)
  let V := Fin n ⊕ D
  let H : SimpleGraph V := auxGraph G M₅
  let G' : SimpleGraph (Fin n) := deleteMatching G M₅
  let HS_sub := (⊤ : H.Subgraph).deleteVerts S
  let HS : SimpleGraph HS_sub.verts := HS_sub.coe
  change ¬ (S.ncard < HS.oddComponents.ncard)
  rw [not_lt]

  have hmem_HS_verts : ∀ x : V, x ∈ HS_sub.verts ↔ x ∉ S := by
    intro x; simp [HS_sub]

  have hHS_adj : ∀ x y : HS_sub.verts, HS.Adj x y ↔ H.Adj x.1 y.1 := by
    intro x y
    change HS_sub.Adj x.1 y.1 ↔ H.Adj x.1 y.1
    simp [HS_sub, (hmem_HS_verts x.1).mp x.2, (hmem_HS_verts y.1).mp y.2]

  let SV : Finset (Fin n) := Finset.univ.filter (fun v => Sum.inl v ∈ S)
  let SD : Finset D := Finset.univ.filter (fun d => Sum.inr d ∈ S)

  have hScard : S.ncard = SV.card + SD.card := by
    rw [Set.ncard_eq_toFinset_card']
    have hbij : S.toFinset =
        SV.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ SD.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      cases x with
      | inl v => simp [SV]
      | inr d => simp [SD]
    rw [hbij, Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      cases h

  let oddComps : Finset HS.ConnectedComponent := HS.oddComponents.toFinset
  have hodd_card : HS.oddComponents.ncard = oddComps.card := Set.ncard_eq_toFinset_card' _

  let hasD (c : HS.ConnectedComponent) : Prop :=
    ∃ x : HS_sub.verts, HS.connectedComponentMk x = c ∧ ∃ d : D, x.1 = Sum.inr d
  let badComps := oddComps.filter hasD
  let goodComps := oddComps.filter (fun c => ¬ hasD c)

  have hsplit : oddComps.card = goodComps.card + badComps.card := by
    rw [add_comm]
    exact (card_filter_split oddComps hasD).symm

  have hbad_le : badComps.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro c₁ hc₁ c₂ hc₂
    obtain ⟨x₁, hx₁, d₁, hd₁⟩ := (Finset.mem_filter.mp hc₁).2
    obtain ⟨x₂, hx₂, d₂, hd₂⟩ := (Finset.mem_filter.mp hc₂).2
    rw [← hx₁, ← hx₂]
    by_cases hdeq : d₁ = d₂
    · have hxeq : x₁ = x₂ := Subtype.ext (by rw [hd₁, hd₂, hdeq])
      rw [hxeq]
    · apply ConnectedComponent.sound
      apply Adj.reachable
      rw [hHS_adj, hd₁, hd₂]
      exact hdeq

  let verts (c : HS.ConnectedComponent) : Finset (Fin n) :=
    Finset.univ.filter (fun v =>
      ∃ hv : Sum.inl v ∈ HS_sub.verts, HS.connectedComponentMk ⟨Sum.inl v, hv⟩ = c)
  let cov (c : HS.ConnectedComponent) : Finset (Fin n) := (verts c).filter (Covered M₅)
  let uncov (c : HS.ConnectedComponent) : Finset (Fin n) :=
    (verts c).filter (fun v => ¬ Covered M₅ v)
  let edgesToS (c : HS.ConnectedComponent) : Finset (Fin n × Fin n) :=
    ((verts c).product SV).filter (fun p => G'.Adj p.1 p.2)

  have hverts_adj : ∀ c u w, u ∈ verts c → G'.Adj u w → w ∈ SV ∨ w ∈ verts c := by
    intro c u w hu huw
    by_cases hwS : Sum.inl w ∈ S
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩)
    · right
      obtain ⟨hu_mem, hu_mk⟩ := (Finset.mem_filter.mp hu).2
      have hw_mem : Sum.inl w ∈ HS_sub.verts := (hmem_HS_verts _).mpr hwS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_mem, ?_⟩
      rw [← hu_mk]
      apply ConnectedComponent.sound
      apply Adj.reachable
      rw [hHS_adj]
      exact huw.symm

  have hverts_card_odd : ∀ c ∈ goodComps, Odd (verts c).card := by
    intro c hc
    have hcodd : Odd c.supp.ncard := by
      have hm : c ∈ oddComps := (Finset.mem_filter.mp hc).1
      exact (Set.mem_toFinset (s := HS.oddComponents)).mp hm
    have hnoD : ¬ hasD c := (Finset.mem_filter.mp hc).2
    have hcard_eq : (verts c).card = c.supp.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      refine Finset.card_bij
        (fun v hv => ⟨Sum.inl v, (Finset.mem_filter.mp hv).2.choose⟩) ?_ ?_ ?_
      · intro v hv
        simp only [Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
        exact (Finset.mem_filter.mp hv).2.choose_spec
      · intro v₁ _ v₂ _ h
        exact Sum.inl.inj (congrArg Subtype.val h)
      · intro x hx
        simp only [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hx
        cases hx1 : x.1 with
        | inl v =>
          have hv : Sum.inl v ∈ HS_sub.verts := hx1 ▸ x.2
          have hmk : HS.connectedComponentMk ⟨Sum.inl v, hv⟩ = c := by
            have : (⟨Sum.inl v, hv⟩ : HS_sub.verts) = x := Subtype.ext hx1.symm
            rw [this, hx]
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hmk⟩, ?_⟩
          exact Subtype.ext hx1.symm
        | inr d =>
          exact absurd ⟨x, hx, d, hx1⟩ hnoD
    rwa [hcard_eq]

  have hcomp_lb : ∀ c ∈ goodComps, 10 ≤ 5 * (cov c).card + 2 * (edgesToS c).card := by
    intro c hc
    have hvc_split : (cov c).card + (uncov c).card = (verts c).card :=
      card_filter_split (verts c) (Covered M₅)
    have hodd := hverts_card_odd c hc
    by_cases hcov2 : 2 ≤ (cov c).card
    · omega
    · have hedges_from : ∀ x ∈ verts c, ((G'.neighborFinset x) ∩ SV).card ≤ (edgesToS c).card := by
        intro x hx
        have hsub : ((G'.neighborFinset x) ∩ SV).image (fun w => (x, w)) ⊆ edgesToS c := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
          rw [Finset.mem_inter, mem_neighborFinset] at hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hw.2⟩, hw.1⟩
        calc ((G'.neighborFinset x) ∩ SV).card
            = (((G'.neighborFinset x) ∩ SV).image (fun w => (x, w))).card :=
              (Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)).symm
          _ ≤ (edgesToS c).card := Finset.card_le_card hsub
      by_cases hcov1 : (cov c).card = 1
      · by_cases huncov : (uncov c).Nonempty
        · obtain ⟨x, hx⟩ := huncov
          have hx_v : x ∈ verts c := (Finset.mem_filter.mp hx).1
          have hx_u : ¬ Covered M₅ x := (Finset.mem_filter.mp hx).2
          have hdeg5 : (G'.neighborFinset x).card = 5 := by
            rw [card_neighborFinset_eq_degree]
            change (deleteMatching G M₅).degree x = 5
            rw [deleteMatching_degree_uncov G M₅ hx_u, hreg x]
          have hsub : G'.neighborFinset x ⊆ (G'.neighborFinset x ∩ SV) ∪ cov c := by
            intro w hw
            have hxw : G'.Adj x w := (mem_neighborFinset G' x w).mp hw
            rcases hverts_adj c x w hx_v hxw with hwS | hwv
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwS⟩)
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwv, ?_⟩)
              rcases hmax x w hxw.1 with hx_cov | hw_cov
              · exact absurd hx_cov hx_u
              · exact hw_cov
          have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have he := hedges_from x hx_v
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at huncov
          have hvc1 : (verts c).card = 1 := by rw [← hvc_split, hcov1, huncov, Finset.card_empty]
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hvc1
          have hy_v : y ∈ verts c := by rw [hy]; simp
          have hy_c : Covered M₅ y := by
            by_contra hnu
            have : y ∈ uncov c := Finset.mem_filter.mpr ⟨hy_v, hnu⟩
            rw [huncov] at this; exact Finset.notMem_empty y this
          have hdeg4 : (G'.neighborFinset y).card = 4 := by
            have h1 := deleteMatching_degree_cov G M₅ hM₅ hy_c
            have h2 : G'.degree y = (G'.neighborFinset y).card :=
              (card_neighborFinset_eq_degree G' y).symm
            change G'.degree y + 1 = G.degree y at h1
            rw [hreg y, h2] at h1
            omega
          have hsub : G'.neighborFinset y ⊆ G'.neighborFinset y ∩ SV := by
            intro w hw
            have hyw : G'.Adj y w := (mem_neighborFinset G' y w).mp hw
            rcases hverts_adj c y w hy_v hyw with hwS | hwv
            · exact Finset.mem_inter.mpr ⟨hw, hwS⟩
            · rw [hy, Finset.mem_singleton] at hwv
              exact absurd hwv (G'.ne_of_adj hyw).symm
          have hcard := Finset.card_le_card hsub
          have he := hedges_from y hy_v
          omega
      · have hcov0 : (cov c).card = 0 := by omega
        have hpos : 0 < (verts c).card := hodd.pos
        have huncov_pos : 0 < (uncov c).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp huncov_pos
        have hx_v : x ∈ verts c := (Finset.mem_filter.mp hx).1
        have hx_u : ¬ Covered M₅ x := (Finset.mem_filter.mp hx).2
        have hdeg5 : (G'.neighborFinset x).card = 5 := by
          rw [card_neighborFinset_eq_degree]
          change (deleteMatching G M₅).degree x = 5
          rw [deleteMatching_degree_uncov G M₅ hx_u, hreg x]
        have hsub : G'.neighborFinset x ⊆ G'.neighborFinset x ∩ SV := by
          intro w hw
          have hxw : G'.Adj x w := (mem_neighborFinset G' x w).mp hw
          rcases hverts_adj c x w hx_v hxw with hwS | hwv
          · exact Finset.mem_inter.mpr ⟨hw, hwS⟩
          · exfalso
            have hw_cov : Covered M₅ w := by
              rcases hmax x w hxw.1 with hx_cov | hw_cov
              · exact absurd hx_cov hx_u
              · exact hw_cov
            have : w ∈ cov c := Finset.mem_filter.mpr ⟨hwv, hw_cov⟩
            have h0 := Finset.card_pos.mpr ⟨w, this⟩
            omega
        have hcard := Finset.card_le_card hsub
        have he := hedges_from x hx_v
        omega

  have hverts_disj : Set.PairwiseDisjoint (goodComps : Set HS.ConnectedComponent) verts := by
    intro c₁ _ c₂ _ hne
    show Disjoint (verts c₁) (verts c₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨h1, hm1⟩ := (Finset.mem_filter.mp hv₁).2
    obtain ⟨h2, hm2⟩ := (Finset.mem_filter.mp hv₂).2
    exact hne (hm1.symm.trans hm2)

  have hcov_sum : ∑ c ∈ goodComps, (cov c).card ≤ 2 * SD.card := by
    have hcov_disj : Set.PairwiseDisjoint (goodComps : Set HS.ConnectedComponent) cov := by
      intro c₁ hc₁ c₂ hc₂ hne
      exact (hverts_disj hc₁ hc₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_biUnion hcov_disj]
    let U := goodComps.biUnion cov
    have hU_match : ∀ y ∈ U, ∃ d ∈ SD, ∃ e : { e // e ∈ M₅ }, d = Sum.inl e ∧ y ∈ e.1 := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨c, hc, hyc⟩
      have hy_v : y ∈ verts c := (Finset.mem_filter.mp hyc).1
      obtain ⟨e, heM, hye⟩ := (Finset.mem_filter.mp hyc).2
      refine ⟨Sum.inl ⟨e, heM⟩, ?_, ⟨e, heM⟩, rfl, hye⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hnotS
      have hnoD : ¬ hasD c := (Finset.mem_filter.mp hc).2
      obtain ⟨hy_mem, hy_mk⟩ := (Finset.mem_filter.mp hy_v).2
      have hd_mem : Sum.inr (Sum.inl ⟨e, heM⟩ : D) ∈ HS_sub.verts := (hmem_HS_verts _).mpr hnotS
      apply hnoD
      refine ⟨⟨Sum.inr (Sum.inl ⟨e, heM⟩), hd_mem⟩, ?_, Sum.inl ⟨e, heM⟩, rfl⟩
      rw [← hy_mk]
      apply ConnectedComponent.sound
      apply Adj.reachable
      rw [hHS_adj]
      exact hye
    let R : Finset (Fin n × D) :=
      (U.product SD).filter (fun p => ∃ e : { e // e ∈ M₅ }, p.2 = Sum.inl e ∧ p.1 ∈ e.1)
    have hU_le_R : U.card ≤ R.card := by
      have hsub : U ⊆ R.image Prod.fst := by
        intro y hy
        obtain ⟨d, hd, e, hde, hye⟩ := hU_match y hy
        exact Finset.mem_image.mpr ⟨(y, d),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hd⟩, e, hde, hye⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hR_le : R.card ≤ 2 * SD.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := R) (t := SD)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
      rw [hfib]
      calc ∑ d ∈ SD, (R.filter (fun p => p.2 = d)).card
          ≤ ∑ _d ∈ SD, 2 := by
            apply Finset.sum_le_sum
            intro d _
            cases d with
            | inr k =>
              have hemp : R.filter (fun p => p.2 = Sum.inr k) = ∅ := by
                ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro hp hp2
                obtain ⟨e, he, _⟩ := (Finset.mem_filter.mp hp).2
                rw [hp2] at he; cases he
              rw [hemp]; simp
            | inl e =>
              rcases e with ⟨e_val, he_mem⟩
              induction e_val using Sym2.ind with
              | _ a b =>
                have hsub : (R.filter (fun p => p.2 = Sum.inl ⟨s(a, b), he_mem⟩)).image Prod.fst ⊆
                    ({a, b} : Finset (Fin n)) := by
                  intro y hy
                  rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
                  obtain ⟨hpR, hp2⟩ := Finset.mem_filter.mp hp
                  obtain ⟨e', he', hye'⟩ := (Finset.mem_filter.mp hpR).2
                  have hee' : (⟨s(a, b), he_mem⟩ : { e // e ∈ M₅ }) = e' :=
                    Sum.inl.inj (hp2.symm.trans he')
                  rw [← hee'] at hye'
                  rcases Sym2.mem_iff.mp hye' with rfl | rfl <;> simp
                have hinj : Set.InjOn Prod.fst
                    (R.filter (fun p => p.2 = Sum.inl ⟨s(a, b), he_mem⟩) : Set (Fin n × D)) := by
                  intro p₁ hp₁ p₂ hp₂ hfst
                  exact Prod.ext hfst
                    ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
                rw [← Finset.card_image_of_injOn hinj]
                exact (Finset.card_le_card hsub).trans Finset.card_le_two
        _ = 2 * SD.card := by simp [mul_comm]
    exact hU_le_R.trans hR_le

  have hedges_sum : ∑ c ∈ goodComps, (edgesToS c).card ≤ 5 * SV.card := by
    have he_disj : Set.PairwiseDisjoint (goodComps : Set HS.ConnectedComponent) edgesToS := by
      intro c₁ hc₁ c₂ hc₂ hne
      show Disjoint (edgesToS c₁) (edgesToS c₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have hv₁ : p.1 ∈ verts c₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
      have hv₂ : p.1 ∈ verts c₂ := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
      exact Finset.disjoint_left.mp (hverts_disj hc₁ hc₂ hne) hv₁ hv₂
    rw [← Finset.card_biUnion he_disj]
    let Eall := goodComps.biUnion edgesToS
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Eall) (t := SV) (by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨c, _, hpc⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hpc).1).2)
    rw [hfib]
    calc ∑ s ∈ SV, (Eall.filter (fun p => p.2 = s)).card
        ≤ ∑ _s ∈ SV, 5 := by
          apply Finset.sum_le_sum
          intro s _
          have hsub : (Eall.filter (fun p => p.2 = s)).image Prod.fst ⊆ G'.neighborFinset s := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
            obtain ⟨hpE, hps⟩ := Finset.mem_filter.mp hp
            rcases Finset.mem_biUnion.mp hpE with ⟨c, _, hpc⟩
            have hadj : G'.Adj p.1 p.2 := (Finset.mem_filter.mp hpc).2
            rw [hps] at hadj
            exact (mem_neighborFinset G' s p.1).mpr hadj.symm
          have hinj : Set.InjOn Prod.fst (Eall.filter (fun p => p.2 = s) : Set (Fin n × Fin n)) := by
            intro p₁ hp₁ p₂ hp₂ hfst
            exact Prod.ext hfst
              ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
          rw [← Finset.card_image_of_injOn hinj]
          calc ((Eall.filter (fun p => p.2 = s)).image Prod.fst).card
              ≤ (G'.neighborFinset s).card := Finset.card_le_card hsub
            _ = G'.degree s := card_neighborFinset_eq_degree G' s
            _ ≤ G.degree s := deleteMatching_degree_le G M₅ s
            _ = 5 := hreg s
      _ = 5 * SV.card := by simp [mul_comm]

  have hgood_le : goodComps.card ≤ SV.card + SD.card := by
    have h10 : 10 * goodComps.card ≤ 10 * (SV.card + SD.card) := by
      calc 10 * goodComps.card
          = ∑ _c ∈ goodComps, 10 := by simp [mul_comm]
        _ ≤ ∑ c ∈ goodComps, (5 * (cov c).card + 2 * (edgesToS c).card) :=
            Finset.sum_le_sum hcomp_lb
        _ = 5 * (∑ c ∈ goodComps, (cov c).card) + 2 * (∑ c ∈ goodComps, (edgesToS c).card) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 5 * (2 * SD.card) + 2 * (5 * SV.card) := by omega
        _ = 10 * (SV.card + SD.card) := by ring
    omega

  have hodd_le_succ : HS.oddComponents.ncard ≤ S.ncard + 1 := by
    rw [hodd_card, hsplit, hScard]; omega
  have hparity : Odd HS.oddComponents.ncard ↔ Odd S.ncard := by
    rw [odd_ncard_oddComponents HS]
    have hsum_V : Nat.card HS_sub.verts + S.ncard = Fintype.card V := by
      rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card']
      have hverts : HS_sub.verts = Sᶜ := by
        ext x; simp [HS_sub]
      have hcard_c : Fintype.card HS_sub.verts = Sᶜ.toFinset.card := by
        rw [← Set.toFinset_card]
        congr 1
        ext x; simp [hverts]
      rw [hcard_c, Set.toFinset_compl, Finset.card_compl]
      have hle : S.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
      change (Fintype.card V - S.toFinset.card) + S.toFinset.card = Fintype.card V
      omega
    obtain ⟨m, hm⟩ := aux_even_card G hreg M₅
    have hV : Fintype.card V = m + m := hm
    constructor
    · rintro ⟨a, ha⟩; exact ⟨m - a - 1, by omega⟩
    · rintro ⟨a, ha⟩; exact ⟨m - a - 1, by omega⟩
  by_cases hpar : Odd S.ncard
  · have hodd_oc := hparity.mpr hpar
    rcases hpar with ⟨a, ha⟩
    rcases hodd_oc with ⟨b, hb⟩
    omega
  · have heven_oc : ¬ Odd HS.oddComponents.ncard := mt hparity.mp hpar
    rw [Nat.not_odd_iff_even] at hpar heven_oc
    rcases hpar with ⟨a, ha⟩
    rcases heven_oc with ⟨b, hb⟩
    omega

theorem main : OMA.R_opg_behzads_conjecture_R2_H1_R1_H3_R1.H1 := by
  classical
  intro n G _ _ hreg
  obtain ⟨M₅, _, hM₅, hM₅_max⟩ := exists_maximal_matching G ∅ ⟨by simp, by simp⟩
  obtain ⟨Mstar, hMstar⟩ := SimpleGraph.tutte.mpr (aux_not_tutte_violator G hreg M₅ hM₅ hM₅_max)
  let G' := deleteMatching G M₅
  let M₆₀ : Finset (Sym2 (Fin n)) :=
    Finset.univ.filter (fun e => ∃ u v, e = s(u, v) ∧ Mstar.Adj (Sum.inl u) (Sum.inl v))
  have hM₆₀ : IsEdgeMatching G' M₆₀ := by
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨u, v, rfl, huv⟩ := (Finset.mem_filter.mp he).2
      exact G'.mem_edgeSet.mpr (Mstar.adj_sub huv)
    · intro e he f hf x hxe hxf
      obtain ⟨u₁, v₁, rfl, h1⟩ := (Finset.mem_filter.mp he).2
      obtain ⟨u₂, v₂, rfl, h2⟩ := (Finset.mem_filter.mp hf).2
      rcases Sym2.mem_iff.mp hxe with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hxf with rfl | rfl
      · have := Sum.inl.inj (hMstar.1.eq_of_adj_left h1 h2); rw [this]
      · have := Sum.inl.inj (hMstar.1.eq_of_adj_left h1 h2.symm); rw [this, Sym2.eq_swap]
      · have := Sum.inl.inj (hMstar.1.eq_of_adj_left h1.symm h2); rw [this, Sym2.eq_swap]
      · have := Sum.inl.inj (hMstar.1.eq_of_adj_left h1.symm h2.symm); rw [this]
  have hM₆₀_uncov : ∀ x, ¬ Covered M₅ x → Covered M₆₀ x := by
    intro x hx
    obtain ⟨w, hw, _⟩ := (Subgraph.isPerfectMatching_iff.mp hMstar) (Sum.inl x)
    have hadj : (auxGraph G M₅).Adj (Sum.inl x) w := Mstar.adj_sub hw
    cases w with
    | inl y =>
      refine ⟨s(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, rfl, hw⟩,
        Sym2.mem_mk_left x y⟩
    | inr d =>
      cases d with
      | inl e => exact absurd ⟨e.1, e.2, hadj⟩ hx
      | inr _ => exact False.elim hadj
  have hM₆₀_hit : ∀ u v, s(u, v) ∈ M₅ → Covered M₆₀ u ∨ Covered M₆₀ v := by
    intro u v huv
    have huv_ne : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp (hM₅.1 _ huv))
    obtain ⟨wu, hwu, _⟩ := (Subgraph.isPerfectMatching_iff.mp hMstar) (Sum.inl u)
    obtain ⟨wv, hwv, _⟩ := (Subgraph.isPerfectMatching_iff.mp hMstar) (Sum.inl v)
    cases wu with
    | inl y =>
      exact Or.inl ⟨s(u, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, y, rfl, hwu⟩,
        Sym2.mem_mk_left u y⟩
    | inr du =>
      cases wv with
      | inl y =>
        exact Or.inr ⟨s(v, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, y, rfl, hwv⟩,
          Sym2.mem_mk_left v y⟩
      | inr dv =>
        exfalso
        have hau : (auxGraph G M₅).Adj (Sum.inl u) (Sum.inr du) := Mstar.adj_sub hwu
        have hav : (auxGraph G M₅).Adj (Sum.inl v) (Sum.inr dv) := Mstar.adj_sub hwv
        cases du with
        | inr _ => exact False.elim hau
        | inl eu =>
          cases dv with
          | inr _ => exact False.elim hav
          | inl ev =>
            have heu : eu.1 = s(u, v) :=
              hM₅.2 eu.1 eu.2 s(u, v) huv u hau (Sym2.mem_mk_left u v)
            have hev : ev.1 = s(u, v) :=
              hM₅.2 ev.1 ev.2 s(u, v) huv v hav (Sym2.mem_mk_right u v)
            have hdeq : (Sum.inl eu : { e // e ∈ M₅ } ⊕ Fin (M₅.card % 2)) = Sum.inl ev := by
              congr 1; exact Subtype.ext (heu.trans hev.symm)
            rw [hdeq] at hwu
            exact huv_ne (Sum.inl.inj (hMstar.1.eq_of_adj_right hwu hwv))
  obtain ⟨M₆, hsub, hM₆, hM₆_max⟩ := exists_maximal_matching G' M₆₀ hM₆₀
  have hcov_mono : ∀ x, Covered M₆₀ x → Covered M₆ x := fun x ⟨e, he, hxe⟩ => ⟨e, hsub he, hxe⟩
  refine ⟨M₅, M₆, hM₅.1, hM₅.2, ?_, hM₆.2, ?_, ?_, hM₅_max, ?_⟩
  · intro e he
    exact edgeSet_mono (deleteMatching_le G M₅) (hM₆.1 e he)
  · rw [Finset.disjoint_left]
    intro e he₅ he₆
    have heG' := hM₆.1 e he₆
    induction e using Sym2.ind with
    | _ u v =>
      exact (G'.mem_edgeSet.mp heG').2 he₅
  · intro v
    by_cases hv : Covered M₅ v
    · exact Or.inl hv
    · exact Or.inr (hcov_mono v (hM₆₀_uncov v hv))
  · intro u v huv
    by_cases he : s(u, v) ∈ M₅
    · rcases hM₆₀_hit u v he with hu | hv
      · exact Or.inl (hcov_mono u hu)
      · exact Or.inr (hcov_mono v hv)
    · exact hM₆_max u v ⟨huv, he⟩

end OMA.BehzadH1

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H1_R1_H3_R1.H1 := OMA.BehzadH1.main
