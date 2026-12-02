import OMAReductions.R_oeis_a152139_R1

-- Step oeis-a152139.R1.H1: hypothesis H1 of reduction oeis-a152139.R1
-- Credit: @Balllvin
-- Guibas-Odlyzko (1981) Binary Autocorrelation Realization Theorem:
-- Every q-ary word of length m > 0 has the same autocorrelation (period set) as some binary word.

namespace OMA.Solution_oeis_a152139_R1_H1

private def IsPeriod {m : ℕ} {α : Type*} (w : Fin m → α) (p : ℕ) : Prop :=
  ∀ j k : Fin m, k.val = p + j.val → w k = w j

private lemma isPeriod_zero {m : ℕ} {α : Type*} (w : Fin m → α) : IsPeriod w 0 := by
  intro j k hjk
  have : k = j := Fin.ext (by omega)
  rw [this]

private lemma isPeriod_add_mul {m : ℕ} {α : Type*} {w : Fin m → α} {p : ℕ}
    (hp : IsPeriod w p) :
    ∀ (t : ℕ) (j k : Fin m), k.val = j.val + t * p → w k = w j
  | 0, j, k, h => by
    have : k = j := Fin.ext (by omega)
    rw [this]
  | t + 1, j, k, h => by
    have hlt : j.val + t * p < m := by
      have hk := k.isLt
      have : j.val + t * p ≤ k.val := by
        rw [h, Nat.add_mul, Nat.one_mul]
        omega
      omega
    let mid : Fin m := ⟨j.val + t * p, hlt⟩
    have hstep : w k = w mid := hp mid k (by
      show k.val = p + (j.val + t * p)
      rw [h, Nat.add_mul, Nat.one_mul]
      omega)
    rw [hstep]
    exact isPeriod_add_mul hp t j mid rfl

private lemma isPeriod_of_dvd {m : ℕ} {α : Type*} {w : Fin m → α} {d p : ℕ}
    (hd : IsPeriod w d) (hdvd : d ∣ p) : IsPeriod w p := by
  rcases hdvd with ⟨t, rfl⟩
  intro j k hjk
  exact isPeriod_add_mul hd t j k (by rw [hjk, Nat.mul_comm, Nat.add_comm])

private lemma isPeriod_mod {m : ℕ} {α : Type*} {w : Fin m → α} {p : ℕ}
    (hp : IsPeriod w p) (i : Fin m) :
    w i = w ⟨i.val % p, lt_of_le_of_lt (Nat.mod_le i.val p) i.isLt⟩ := by
  have hdiv : i.val = i.val % p + (i.val / p) * p := by
    have h := Nat.div_add_mod i.val p
    rw [Nat.mul_comm] at h
    omega
  exact isPeriod_add_mul hp (i.val / p)
    ⟨i.val % p, lt_of_le_of_lt (Nat.mod_le i.val p) i.isLt⟩ i hdiv

private lemma isPeriod_of_mod_eq {m : ℕ} {α : Type*} {w : Fin m → α} {d : ℕ}
    (hd : IsPeriod w d) (i j : Fin m) (hmod : i.val % d = j.val % d) :
    w i = w j := by
  rw [isPeriod_mod hd i, isPeriod_mod hd j]
  congr 1
  exact Fin.ext hmod

private lemma fine_wilf_step {m : ℕ} {α : Type*} {w : Fin m → α} {a b : ℕ}
    (ha : IsPeriod w a) (ha0 : 0 < a) (hlt : a < b)
    (hlen : a + b - Nat.gcd a b ≤ m)
    (hrec : IsPeriod (fun i : Fin (m - a) => w ⟨i.val + a, by omega⟩) (Nat.gcd a (b - a))) :
    IsPeriod w (Nat.gcd a b) := by
  set d := Nat.gcd a b
  have hd_a : d ∣ a := Nat.gcd_dvd_left a b
  have hd_b : d ∣ b := Nat.gcd_dvd_right a b
  have hd_le_a : d ≤ a := Nat.le_of_dvd ha0 hd_a
  have hba_pos : 0 < b - a := by omega
  have hd_ba : d ∣ (b - a) := Nat.dvd_sub hd_b hd_a
  have hd_le_ba : d ≤ b - a := Nat.le_of_dvd hba_pos hd_ba
  have hgcd_eq : Nat.gcd a (b - a) = d := by
    have h1 : b = (b - a) + a := by omega
    conv_rhs => rw [show d = Nat.gcd a b from rfl, h1]
    rw [Nat.gcd_add_self_right]
  let w' : Fin (m - a) → α := fun i => w ⟨i.val + a, by omega⟩
  have hd' : IsPeriod w' d := hgcd_eq ▸ hrec
  intro j k hjk
  by_cases hja : a ≤ j.val
  · have h := hd' ⟨j.val - a, by omega⟩ ⟨k.val - a, by omega⟩ (by dsimp; omega)
    dsimp [w'] at h
    have hk_eq : (⟨k.val - a + a, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
    have hj_eq : (⟨j.val - a + a, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    rw [hk_eq, hj_eq] at h
    exact h
  · have hj_plus_a : j.val + a < m := by omega
    have hwj : w j = w' ⟨j.val, by omega⟩ := by
      dsimp [w']
      exact (ha j ⟨j.val + a, hj_plus_a⟩ (by dsimp; omega)).symm
    by_cases hka : k.val < a
    · have hk_plus_a : k.val + a < m := by omega
      have hwk : w k = w' ⟨k.val, by omega⟩ := by
        dsimp [w']
        exact (ha k ⟨k.val + a, hk_plus_a⟩ (by dsimp; omega)).symm
      rw [hwk, hwj]
      exact hd' ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ (by dsimp; omega)
    · have hwk : w k = w' ⟨k.val - a, by omega⟩ := by
        dsimp [w']
        congr 1
        exact Fin.ext (by dsimp; omega)
      rw [hwk, hwj]
      have hmod : (k.val - a) % d = j.val % d := by
        have hsub : j.val = (k.val - a) + (a - d) := by omega
        rw [hsub]
        have hd_ad : d ∣ (a - d) := Nat.dvd_sub hd_a (dvd_refl d)
        rcases hd_ad with ⟨t, ht⟩
        rw [ht, Nat.add_mul_mod_self_left]
      exact isPeriod_of_mod_eq hd' ⟨k.val - a, by omega⟩ ⟨j.val, by omega⟩ hmod

private lemma fine_wilf_aux : ∀ (s : ℕ) {m : ℕ} {α : Type*} (w : Fin m → α) (a b : ℕ),
    a + b = s → IsPeriod w a → IsPeriod w b → 0 < a → 0 < b →
    a + b - Nat.gcd a b ≤ m → IsPeriod w (Nat.gcd a b) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m α w a b hs ha hb ha0 hb0 hlen
    by_cases hab : a = b
    · subst hab
      simpa using ha
    · have hreduce : ∀ (x y : ℕ), x + y = s → IsPeriod w x → IsPeriod w y →
          0 < x → x < y → x + y - Nat.gcd x y ≤ m → IsPeriod w (Nat.gcd x y) := by
        intro x y hxy hx hy hx0 hlt hlen'
        have hgcd_eq : Nat.gcd x (y - x) = Nat.gcd x y := by
          have h1 : y = (y - x) + x := by omega
          conv_rhs => rw [h1]
          rw [Nat.gcd_add_self_right]
        let w' : Fin (m - x) → α := fun i => w ⟨i.val + x, by omega⟩
        have hx' : IsPeriod w' x := by
          intro j k hjk
          exact hx ⟨j.val + x, by omega⟩ ⟨k.val + x, by omega⟩ (by dsimp; omega)
        have hyx' : IsPeriod w' (y - x) := by
          intro j k hjk
          have h1 : w ⟨k.val + x, by omega⟩ = w ⟨j.val, by omega⟩ :=
            hy ⟨j.val, by omega⟩ ⟨k.val + x, by omega⟩ (by dsimp; omega)
          have h2 : w ⟨j.val + x, by omega⟩ = w ⟨j.val, by omega⟩ :=
            hx ⟨j.val, by omega⟩ ⟨j.val + x, by omega⟩ (by dsimp; omega)
          exact h1.trans h2.symm
        have hrec := ih (x + (y - x)) (by omega) w' x (y - x) rfl hx' hyx' hx0 (by omega)
          (by rw [hgcd_eq]; omega)
        exact fine_wilf_step hx hx0 hlt hlen' hrec
      rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
      · exact hreduce a b hs ha hb ha0 hlt hlen
      · rw [Nat.gcd_comm]
        exact hreduce b a (by omega) hb ha hb0 hgt (by rw [Nat.gcd_comm, Nat.add_comm]; exact hlen)

private lemma fine_wilf {m : ℕ} {α : Type*} {w : Fin m → α} {a b : ℕ}
    (ha : IsPeriod w a) (hb : IsPeriod w b) (ha0 : 0 < a) (hb0 : 0 < b)
    (hlen : a + b - Nat.gcd a b ≤ m) : IsPeriod w (Nat.gcd a b) :=
  fine_wilf_aux (a + b) w a b rfl ha hb ha0 hb0 hlen

private lemma isPeriod_prefix_iff {m p : ℕ} {α : Type*} {w : Fin m → α}
    (hp : IsPeriod w p) (hpm : p < m)
    {s : ℕ} (hps : p ≤ s) :
    IsPeriod w s ↔ IsPeriod (fun i : Fin (m - p) => w ⟨i.val, by omega⟩) (s - p) := by
  constructor
  · intro hs j k hjk
    have h1 : w ⟨k.val + p, by omega⟩ = w ⟨k.val, by omega⟩ :=
      hp ⟨k.val, by omega⟩ ⟨k.val + p, by omega⟩ (by dsimp; omega)
    have h2 : w ⟨k.val + p, by omega⟩ = w ⟨j.val, by omega⟩ :=
      hs ⟨j.val, by omega⟩ ⟨k.val + p, by omega⟩ (by dsimp; omega)
    exact h1.symm.trans h2
  · intro hs j k hjk
    have hj_lt : j.val + (s - p) < m - p := by omega
    have h1 : w k = w ⟨j.val + (s - p), by omega⟩ :=
      hp ⟨j.val + (s - p), by omega⟩ k (by dsimp; omega)
    have h2 : w ⟨j.val + (s - p), by omega⟩ = w ⟨j.val, by omega⟩ :=
      hs ⟨j.val, by omega⟩ ⟨j.val + (s - p), hj_lt⟩ (by dsimp; omega)
    have hj_eq : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
    rw [h1, h2, hj_eq]

private lemma exists_binary_no_period {m : ℕ} (hm : 0 < m) :
    ∃ y : Fin m → Fin 2, ∀ p, 0 < p → p < m → ¬ IsPeriod y p := by
  refine ⟨fun i => if i.val = 0 then 0 else 1, ?_⟩
  intro p hp0 hpm hp
  have h := hp ⟨0, hm⟩ ⟨p, hpm⟩ rfl
  simp [Nat.ne_of_gt hp0] at h

private def fill {m' : ℕ} (y' : Fin m' → Fin 2) (L : ℕ) (c : Fin 2) : Fin (m' + L + m') → Fin 2 :=
  fun i =>
    if h1 : i.val < m' then y' ⟨i.val, h1⟩
    else if h2 : i.val < m' + L then c
    else y' ⟨i.val - (m' + L), by omega⟩

private lemma fill_prefix {m' : ℕ} (y' : Fin m' → Fin 2) (L : ℕ) (c : Fin 2) (i : Fin m') :
    fill y' L c ⟨i.val, by omega⟩ = y' i := by
  simp [fill, i.isLt]

private lemma fill_mid {m' : ℕ} (y' : Fin m' → Fin 2) (L : ℕ) (c : Fin 2) (i : Fin (m' + L + m'))
    (h1 : m' ≤ i.val) (h2 : i.val < m' + L) :
    fill y' L c i = c := by
  have hn : ¬ (i.val < m') := by omega
  simp [fill, hn, h2]

private lemma fill_isPeriod_p {m' : ℕ} (y' : Fin m' → Fin 2) (L : ℕ) (c : Fin 2) :
    IsPeriod (fill y' L c) (m' + L) := by
  intro j k hjk
  have hj : j.val < m' := by omega
  have hk1 : ¬ (k.val < m') := by omega
  have hk2 : ¬ (k.val < m' + L) := by omega
  simp only [fill, hj, hk1, hk2, ↓reduceDIte]
  congr 1
  exact Fin.ext (show k.val - (m' + L) = j.val by omega)

private lemma fill_no_period_of_const {m' L : ℕ} {y' : Fin m' → Fin 2} {c0 c1 : Fin 2}
    (hm' : 0 < m') (hL : 0 < L) (hne : c0 ≠ c1)
    (hconst : ∀ i : Fin m', y' i = c0) :
    ∀ b, 0 < b → b < m' + L → ¬ IsPeriod (fill y' L c1) b := by
  intro b hb0 hbp hb
  by_cases hbm : b ≤ m'
  · have h := hb ⟨m' - b, by omega⟩ ⟨m', by omega⟩ (by dsimp; omega)
    rw [fill_mid y' L c1 ⟨m', by omega⟩ (le_refl m') (by dsimp; omega)] at h
    have hpre : fill y' L c1 ⟨m' - b, by omega⟩ = y' ⟨m' - b, by omega⟩ :=
      fill_prefix y' L c1 ⟨m' - b, by omega⟩
    rw [hpre, hconst] at h
    exact hne h.symm
  · have h := hb ⟨0, by omega⟩ ⟨b, by omega⟩ rfl
    rw [fill_mid y' L c1 ⟨b, by omega⟩ (by dsimp; omega) (by dsimp; omega)] at h
    have hpre : fill y' L c1 ⟨0, by omega⟩ = y' ⟨0, hm'⟩ :=
      fill_prefix y' L c1 ⟨0, hm'⟩
    rw [hpre, hconst] at h
    exact hne h.symm

private lemma fill_const_of_le_L {m' L : ℕ} {y' : Fin m' → Fin 2} {c : Fin 2} {a : ℕ}
    (ha0 : 0 < a) (haL : a ≤ L) (ha : IsPeriod (fill y' L c) a) :
    ∀ i : Fin m', y' i = c := by
  intro i
  set q := (m' - i.val + a - 1) / a with hq_def
  have h1 : q * a + (m' - i.val + a - 1) % a = m' - i.val + a - 1 := by
    rw [hq_def, Nat.mul_comm]
    exact Nat.div_add_mod (m' - i.val + a - 1) a
  have h2 : (m' - i.val + a - 1) % a < a := Nat.mod_lt _ ha0
  have hqa_ge : m' - i.val ≤ q * a := by omega
  have hqa_lt : q * a < m' - i.val + a := by omega
  have hk_lt : i.val + q * a < m' + L + m' := by omega
  have h := isPeriod_add_mul ha q ⟨i.val, by omega⟩ ⟨i.val + q * a, hk_lt⟩ rfl
  rw [fill_prefix y' L c i] at h
  rw [fill_mid y' L c ⟨i.val + q * a, hk_lt⟩ (by dsimp; omega) (by dsimp; omega)] at h
  exact h.symm

private lemma fill_const_of_ge_mp {m' L : ℕ} {y' : Fin m' → Fin 2} {c : Fin 2} {a : ℕ}
    (ha_ge : m' ≤ a) (ha_lt : a < m' + L) (ha : IsPeriod (fill y' L c) a) :
    ∀ i : Fin m', y' i = c := by
  set d := m' + L - a
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ L := by omega
  have hp : IsPeriod (fill y' L c) (m' + L) := fill_isPeriod_p y' L c
  have hstep : ∀ (i : Fin m'), fill y' L c ⟨i.val, by omega⟩ = fill y' L c ⟨i.val + d, by omega⟩ := by
    intro i
    have h1 : fill y' L c ⟨i.val + (m' + L), by omega⟩ = fill y' L c ⟨i.val, by omega⟩ :=
      hp ⟨i.val, by omega⟩ ⟨i.val + (m' + L), by omega⟩ (by dsimp; omega)
    have h2 : fill y' L c ⟨i.val + (m' + L), by omega⟩ = fill y' L c ⟨i.val + d, by omega⟩ :=
      ha ⟨i.val + d, by omega⟩ ⟨i.val + (m' + L), by omega⟩ (by dsimp; omega)
    exact h1.symm.trans h2
  have haux : ∀ (r : ℕ) (i : Fin m'), m' - i.val = r → y' i = c := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hr
      have h1 := hstep i
      rw [fill_prefix y' L c i] at h1
      by_cases hid : i.val + d < m'
      · rw [fill_prefix y' L c ⟨i.val + d, hid⟩] at h1
        rw [h1]
        exact ih (m' - (i.val + d)) (by omega) ⟨i.val + d, hid⟩ rfl
      · rw [fill_mid y' L c ⟨i.val + d, by omega⟩ (by dsimp; omega) (by dsimp; omega)] at h1
        exact h1
  intro i
  exact haux (m' - i.val) i rfl

private lemma two_constant_fill {m' L : ℕ} (hm' : 0 < m') (hL : 0 < L) (y' : Fin m' → Fin 2) :
    (∀ a, 0 < a → a < m' + L → ¬ IsPeriod (fill y' L 0) a) ∨
    (∀ b, 0 < b → b < m' + L → ¬ IsPeriod (fill y' L 1) b) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨a, ha0, hap, ha⟩, ⟨b, hb0, hbp, hb⟩⟩
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  have ha_gt_L : L < a := by
    by_contra hle
    push Not at hle
    have hconst := fill_const_of_le_L ha0 hle ha
    exact fill_no_period_of_const hm' hL hne01 hconst b hb0 hbp hb
  have ha_lt_mp : a < m' := by
    by_contra hge
    push Not at hge
    have hconst := fill_const_of_ge_mp hge hap ha
    exact fill_no_period_of_const hm' hL hne01 hconst b hb0 hbp hb
  have hb_gt_L : L < b := by
    by_contra hle
    push Not at hle
    have hconst := fill_const_of_le_L hb0 hle hb
    exact fill_no_period_of_const hm' hL hne10 hconst a ha0 hap ha
  have hb_lt_mp : b < m' := by
    by_contra hge
    push Not at hge
    have hconst := fill_const_of_ge_mp hge hbp hb
    exact fill_no_period_of_const hm' hL hne10 hconst a ha0 hap ha
  set p := m' + L
  have hp0 : 0 < p := by omega
  set ga := Nat.gcd a p
  set gb := Nat.gcd b p
  have hga0 : 0 < ga := Nat.gcd_pos_of_pos_left p ha0
  have hgb0 : 0 < gb := Nat.gcd_pos_of_pos_left p hb0
  have hga_le : ga ≤ a := Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a p)
  have hgb_le : gb ≤ b := Nat.le_of_dvd hb0 (Nat.gcd_dvd_left b p)
  have hga_p : ga ∣ p := Nat.gcd_dvd_right a p
  have hgb_p : gb ∣ p := Nat.gcd_dvd_right b p
  have hga_per : IsPeriod (fill y' L 0) ga :=
    fine_wilf ha (fill_isPeriod_p y' L 0) ha0 hp0 (by omega)
  have hgb_per : IsPeriod (fill y' L 1) gb :=
    fine_wilf hb (fill_isPeriod_p y' L 1) hb0 hp0 (by omega)
  have hga_gt_L : L < ga := by
    by_contra hle
    push Not at hle
    have hconst := fill_const_of_le_L hga0 hle hga_per
    exact fill_no_period_of_const hm' hL hne01 hconst b hb0 hbp hb
  have hgb_gt_L : L < gb := by
    by_contra hle
    push Not at hle
    have hconst := fill_const_of_le_L hgb0 hle hgb_per
    exact fill_no_period_of_const hm' hL hne10 hconst a ha0 hap ha
  have hval0 : ∀ r (hr0 : 0 < r) (hrm : r ≤ m'),
      IsPeriod (fill y' L 0) r → y' ⟨m' - r, by omega⟩ = 0 := by
    intro r hr0 hrm hr
    have h := hr ⟨m' - r, by omega⟩ ⟨m', by omega⟩ (by dsimp; omega)
    rw [fill_mid y' L 0 ⟨m', by omega⟩ (le_refl m') (by dsimp; omega)] at h
    rw [fill_prefix y' L 0 ⟨m' - r, by omega⟩] at h
    exact h.symm
  have hval1 : ∀ r (hr0 : 0 < r) (hrm : r ≤ m'),
      IsPeriod (fill y' L 1) r → y' ⟨m' - r, by omega⟩ = 1 := by
    intro r hr0 hrm hr
    have h := hr ⟨m' - r, by omega⟩ ⟨m', by omega⟩ (by dsimp; omega)
    rw [fill_mid y' L 1 ⟨m', by omega⟩ (le_refl m') (by dsimp; omega)] at h
    rw [fill_prefix y' L 1 ⟨m' - r, by omega⟩] at h
    exact h.symm
  have hndvd_ab : ¬ (ga ∣ gb) := by
    intro hdvd
    have h0 := hval0 gb hgb0 (by omega) (isPeriod_of_dvd hga_per hdvd)
    have h1 := hval1 gb hgb0 (by omega) hgb_per
    exact hne01 (h0.symm.trans h1)
  have hndvd_ba : ¬ (gb ∣ ga) := by
    intro hdvd
    have h0 := hval0 ga hga0 (by omega) hga_per
    have h1 := hval1 ga hga0 (by omega) (isPeriod_of_dvd hgb_per hdvd)
    exact hne01 (h0.symm.trans h1)
  set d := Nat.gcd ga gb
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left gb hga0
  have hd_ga : d ∣ ga := Nat.gcd_dvd_left ga gb
  have hd_gb : d ∣ gb := Nat.gcd_dvd_right ga gb
  set u := ga / d
  set v := gb / d
  have hga_eq : ga = d * u := (Nat.mul_div_cancel' hd_ga).symm
  have hgb_eq : gb = d * v := (Nat.mul_div_cancel' hd_gb).symm
  have hu2 : 2 ≤ u := by
    by_contra hlt
    have hu1 : u = 1 := by
      have : 0 < u := by
        rcases Nat.eq_zero_or_pos u with hu0 | hu0
        · rw [hu0, Nat.mul_zero] at hga_eq; omega
        · exact hu0
      omega
    rw [hu1, Nat.mul_one] at hga_eq
    rw [hga_eq] at hndvd_ab
    exact hndvd_ab hd_gb
  have hv2 : 2 ≤ v := by
    by_contra hlt
    have hv1 : v = 1 := by
      have : 0 < v := by
        rcases Nat.eq_zero_or_pos v with hv0 | hv0
        · rw [hv0, Nat.mul_zero] at hgb_eq; omega
        · exact hv0
      omega
    rw [hv1, Nat.mul_one] at hgb_eq
    rw [hgb_eq] at hndvd_ba
    exact hndvd_ba hd_ga
  have huv_ne : u ≠ v := by
    intro heq
    have : ga = gb := by rw [hga_eq, hgb_eq, heq]
    rw [this] at hndvd_ab
    exact hndvd_ab (dvd_refl gb)
  have hlcm_dvd : Nat.lcm ga gb ∣ p := Nat.lcm_dvd hga_p hgb_p
  have hlcm_le : Nat.lcm ga gb ≤ p := Nat.le_of_dvd hp0 hlcm_dvd
  have hlcm_eq : Nat.lcm ga gb = d * u * v := by
    have h1 := Nat.gcd_mul_lcm ga gb
    have h2 : d * Nat.lcm ga gb = d * (d * u * v) := by
      calc d * Nat.lcm ga gb = ga * gb := h1
        _ = (d * u) * (d * v) := by rw [← hga_eq, ← hgb_eq]
        _ = d * (d * u * v) := by ring
    exact Nat.eq_of_mul_eq_mul_left hd0 h2
  have hduv_le : d * u * v ≤ p := hlcm_eq ▸ hlcm_le
  have hfw_len : ga + gb - d ≤ m' := by
    rcases Nat.lt_or_gt_of_ne huv_ne with hlt | hgt
    · have hineq : 2 * u + v ≤ u * v + 1 := by
        have h1 : 1 ≤ (u - 1) * (v - 2) := Nat.mul_pos (by omega) (by omega)
        zify [show 1 ≤ u by omega, show 2 ≤ v by omega] at h1
        nlinarith only [h1]
      have hmul : d * (2 * u + v) ≤ d * (u * v + 1) := Nat.mul_le_mul_left d hineq
      have h1 : d * (2 * u + v) = ga + gb + ga := by rw [hga_eq, hgb_eq]; ring
      have h2 : d * (u * v + 1) = d * u * v + d := by ring
      rw [h1, h2] at hmul
      omega
    · have hineq : u + 2 * v ≤ u * v + 1 := by
        have h1 : 1 ≤ (v - 1) * (u - 2) := Nat.mul_pos (by omega) (by omega)
        zify [show 1 ≤ v by omega, show 2 ≤ u by omega] at h1
        nlinarith only [h1]
      have hmul : d * (u + 2 * v) ≤ d * (u * v + 1) := Nat.mul_le_mul_left d hineq
      have h1 : d * (u + 2 * v) = ga + gb + gb := by rw [hga_eq, hgb_eq]; ring
      have h2 : d * (u * v + 1) = d * u * v + d := by ring
      rw [h1, h2] at hmul
      omega
  have hga_y' : IsPeriod y' ga := by
    intro j k hjk
    have h := hga_per ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hjk
    rw [fill_prefix y' L 0 j, fill_prefix y' L 0 k] at h
    exact h
  have hgb_y' : IsPeriod y' gb := by
    intro j k hjk
    have h := hgb_per ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hjk
    rw [fill_prefix y' L 1 j, fill_prefix y' L 1 k] at h
    exact h
  have hd_y' : IsPeriod y' d := fine_wilf hga_y' hgb_y' hga0 hgb0 hfw_len
  have h0 := hval0 ga hga0 (by omega) hga_per
  have h1 := hval1 gb hgb0 (by omega) hgb_per
  have hmod_eq : (m' - ga) % d = (m' - gb) % d := by
    rcases Nat.lt_or_gt_of_ne (show ga ≠ gb from by
      intro heq; rw [heq] at hndvd_ab; exact hndvd_ab (dvd_refl gb)) with hlt | hgt
    · have hsub : m' - ga = (m' - gb) + (gb - ga) := by omega
      rw [hsub]
      rcases Nat.dvd_sub hd_gb hd_ga with ⟨t, ht⟩
      rw [ht, Nat.add_mul_mod_self_left]
    · have hsub : m' - gb = (m' - ga) + (ga - gb) := by omega
      rw [hsub]
      rcases Nat.dvd_sub hd_ga hd_gb with ⟨t, ht⟩
      rw [ht, Nat.add_mul_mod_self_left]
  have heq : y' ⟨m' - ga, by omega⟩ = y' ⟨m' - gb, by omega⟩ :=
    isPeriod_of_mod_eq hd_y' ⟨m' - ga, by omega⟩ ⟨m' - gb, by omega⟩ hmod_eq
  rw [h0, h1] at heq
  exact hne01 heq

private lemma guibas_odlyzko_aux : ∀ (m : ℕ), 0 < m → ∀ {α : Type} (x : Fin m → α),
    ∃ y : Fin m → Fin 2, ∀ p, p < m → (IsPeriod y p ↔ IsPeriod x p) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm α x
    classical
    by_cases hex : ∃ p, 0 < p ∧ p < m ∧ IsPeriod x p
    · let p := Nat.find hex
      have hp_spec : 0 < p ∧ p < m ∧ IsPeriod x p := Nat.find_spec hex
      rcases hp_spec with ⟨hp0, hpm, hxp⟩
      have hp_min : ∀ q, 0 < q → q < p → ¬ IsPeriod x q := by
        intro q hq0 hqp hxq
        exact Nat.find_min hex hqp ⟨hq0, lt_trans hqp hpm, hxq⟩
      let m' := m - p
      have hm'0 : 0 < m' := by omega
      have hm'lt : m' < m := by omega
      let x' : Fin m' → α := fun i => x ⟨i.val, by omega⟩
      obtain ⟨y', hy'⟩ := ih m' hm'lt hm'0 x'
      by_cases h2p : 2 * p ≤ m
      · let y : Fin m → Fin 2 := fun i => y' ⟨i.val % p, lt_of_lt_of_le (Nat.mod_lt i.val hp0) (by omega)⟩
        have hyp : IsPeriod y p := by
          intro j k hjk
          dsimp [y]
          congr 1
          exact Fin.ext (by dsimp; rw [hjk, Nat.add_mod_left])
        have hy_pre : ∀ i : Fin m', y ⟨i.val, by omega⟩ = y' i := by
          intro i
          dsimp [y]
          by_cases hpm' : p < m'
          · have hx2p : IsPeriod x (2 * p) := isPeriod_of_dvd hxp ⟨2, by ring⟩
            have hx'p : IsPeriod x' p := by
              have h := (isPeriod_prefix_iff hxp hpm (s := 2 * p) (by omega)).mp hx2p
              simpa [x', m', show 2 * p - p = p by omega] using h
            have hy'p : IsPeriod y' p := (hy' p hpm').mpr hx'p
            exact (isPeriod_mod hy'p i).symm
          · congr 1
            exact Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
        refine ⟨y, ?_⟩
        intro s hsm
        by_cases hs0 : s = 0
        · subst hs0; exact ⟨fun _ => isPeriod_zero x, fun _ => isPeriod_zero y⟩
        · by_cases hsp : p ≤ s
          · rw [isPeriod_prefix_iff hyp hpm hsp, isPeriod_prefix_iff hxp hpm hsp]
            have hfun : (fun i : Fin (m - p) => y ⟨i.val, by omega⟩) = y' := funext hy_pre
            rw [hfun]
            exact hy' (s - p) (by omega)
          · have hxs : ¬ IsPeriod x s := hp_min s (by omega) (by omega)
            have hys : ¬ IsPeriod y s := by
              intro hys
              have hs0' : 0 < s := by omega
              set d := Nat.gcd p s
              have hd0 : 0 < d := Nat.gcd_pos_of_pos_left s hp0
              have hd_p : d ∣ p := Nat.gcd_dvd_left p s
              have hd_s : d ∣ s := Nat.gcd_dvd_right p s
              have hd_lt_p : d < p := lt_of_le_of_lt (Nat.le_of_dvd hs0' hd_s) (by omega)
              have hyd : IsPeriod y d := fine_wilf hyp hys hp0 hs0' (by omega)
              have hy'd : IsPeriod y' d := by
                intro j k hjk
                rw [← hy_pre j, ← hy_pre k]
                exact hyd ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hjk
              have hx'd : IsPeriod x' d := (hy' d (by omega)).mp hy'd
              have hxd : IsPeriod x d := by
                intro j k hjk
                have hx_mod : ∀ i : Fin m, x i = x ⟨i.val % d, lt_of_le_of_lt (Nat.mod_le _ _) i.isLt⟩ := by
                  intro i
                  have h1 := isPeriod_mod hxp i
                  have h2 := isPeriod_mod hx'd ⟨i.val % p, lt_of_lt_of_le (Nat.mod_lt _ hp0) (by omega)⟩
                  dsimp [x'] at h2
                  rw [h1, h2]
                  congr 1
                  exact Fin.ext (by dsimp; exact Nat.mod_mod_of_dvd i.val hd_p)
                rw [hx_mod k, hx_mod j]
                congr 1
                exact Fin.ext (by dsimp; rw [hjk, Nat.add_mod_left])
              exact hp_min d hd0 hd_lt_p hxd
            exact ⟨fun h => absurd h hys, fun h => absurd h hxs⟩
      · let L := p - m'
        have hL0 : 0 < L := by omega
        have hm_eq : m' + L + m' = m := by omega
        have hfill_choice := two_constant_fill hm'0 hL0 y'
        have hbuild : ∀ c : Fin 2,
            (∀ q, 0 < q → q < m' + L → ¬ IsPeriod (fill y' L c) q) →
            ∃ y : Fin m → Fin 2, ∀ s, s < m → (IsPeriod y s ↔ IsPeriod x s) := by
          intro c hc
          let y : Fin m → Fin 2 := fun i => fill y' L c ⟨i.val, by omega⟩
          have hy_per_iff : ∀ r, IsPeriod y r ↔ IsPeriod (fill y' L c) r := by
            intro r
            constructor
            · intro hr j k hjk
              exact hr ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hjk
            · intro hr j k hjk
              exact hr ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hjk
          have hyp : IsPeriod y p := by
            rw [hy_per_iff, show p = m' + L by omega]
            exact fill_isPeriod_p y' L c
          have hy_pre : ∀ i : Fin m', y ⟨i.val, by omega⟩ = y' i := by
            intro i
            exact fill_prefix y' L c i
          refine ⟨y, ?_⟩
          intro s hsm
          by_cases hs0 : s = 0
          · subst hs0; exact ⟨fun _ => isPeriod_zero x, fun _ => isPeriod_zero y⟩
          · by_cases hsp : p ≤ s
            · rw [isPeriod_prefix_iff hyp hpm hsp, isPeriod_prefix_iff hxp hpm hsp]
              have hfun : (fun i : Fin (m - p) => y ⟨i.val, by omega⟩) = y' := funext hy_pre
              rw [hfun]
              exact hy' (s - p) (by omega)
            · have hxs : ¬ IsPeriod x s := hp_min s (by omega) (by omega)
              have hys : ¬ IsPeriod y s := by
                rw [hy_per_iff]
                exact hc s (by omega) (by omega)
              exact ⟨fun h => absurd h hys, fun h => absurd h hxs⟩
        rcases hfill_choice with h0 | h1
        · exact hbuild 0 h0
        · exact hbuild 1 h1
    · obtain ⟨y, hy⟩ := exists_binary_no_period hm
      refine ⟨y, ?_⟩
      intro p hpm
      by_cases hp0 : p = 0
      · subst hp0; exact ⟨fun _ => isPeriod_zero x, fun _ => isPeriod_zero y⟩
      · have hxp : ¬ IsPeriod x p := fun h => hex ⟨p, by omega, hpm, h⟩
        have hyp : ¬ IsPeriod y p := hy p (by omega) hpm
        exact ⟨fun h => absurd h hyp, fun h => absurd h hxp⟩

end OMA.Solution_oeis_a152139_R1_H1

theorem OMA.solution : OMA.R_oeis_a152139_R1.H1 := by
  intro m q hm x
  obtain ⟨y, hy⟩ := OMA.Solution_oeis_a152139_R1_H1.guibas_odlyzko_aux m hm x
  refine ⟨y, ?_⟩
  funext i
  simp only [OMA.S_oeis_a152139.cor, decide_eq_decide]
  exact hy i.val i.isLt
