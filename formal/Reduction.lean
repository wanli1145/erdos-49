import Lean
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.PrimeCounting

set_option autoImplicit false

/-- The strict global upper bound is equivalent to a local inequality for chains of composites. -/
theorem erdos49_reduction :
    (∀ (N : ℕ), 2 ≤ N → ∀ (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → A.card ≤ Nat.primeCounting N) ↔
    (∀ (N a : ℕ), 2 ≤ a → a ≤ N → ∀ (B : Finset ℕ), (∀ (x : ℕ), x ∈ B → a < x ∧ x ≤ N ∧ ¬ Nat.Prime x ∧ a ≤ Nat.totient x) → (∀ (x y : ℕ), x ∈ B → y ∈ B → x < y → Nat.totient x < Nat.totient y) → Nat.primeCounting a + B.card ≤ Nat.primeCounting N) := by
  constructor
  · intro globalBound N a ha haN B hB hinc
    have hd : Disjoint (Nat.primesLE a) B := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (hB x hy).2.2.1 (Nat.mem_primesLE.mp hx).2
    have H := globalBound N (le_trans ha haN) (Nat.primesLE a ∪ B)
    rw [Finset.card_union_of_disjoint hd, Nat.primesLE_card_eq_primeCounting] at H
    apply H
    · intro x hx
      rcases Finset.mem_union.mp hx with hp | hb
      · have h := Nat.mem_primesLE.mp hp
        have hx2 := h.2.two_le
        exact ⟨by omega, le_trans h.1 haN⟩
      · have h := hB x hb
        exact ⟨by omega, h.2.1⟩
    · intro x y hx hy hxy
      rcases Finset.mem_union.mp hx with hxp | hxb
      · have hp := Nat.mem_primesLE.mp hxp
        have h2 := hp.2.two_le
        rw [Nat.totient_prime hp.2]
        rcases Finset.mem_union.mp hy with hyp | hyb
        · rw [Nat.totient_prime (Nat.mem_primesLE.mp hyp).2]
          omega
        · have h := (hB y hyb).2.2.2
          have hh := hp.1
          omega
      · rcases Finset.mem_union.mp hy with hyp | hyb
        · have h := (hB x hxb).1
          have hh := (Nat.mem_primesLE.mp hyp).1
          omega
        · exact hinc x y hxb hyb hxy
  · intro block N
    refine Nat.strongRecOn N ?_
    intro n ih hn A hA hinc
    by_cases hsmall : n = 2
    · subst n
      have hpi : Nat.primeCounting 2 = 1 := by decide
      rw [hpi]
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have h1 := hA x hx
      have h2 := hA y hy
      have h3 : Nat.totient x = 1 := Nat.totient_eq_one_iff.mpr (by omega)
      have h4 : Nat.totient y = 1 := Nat.totient_eq_one_iff.mpr (by omega)
      have h5 := hinc x y hx hy
      have h6 := hinc y x hy hx
      omega
    by_cases hp : Nat.Prime n
    · have hprev := ih (n-1) (by omega) (by omega) (A.erase n)
      have hprevCard : (A.erase n).card ≤ Nat.primeCounting (n-1) := by
        apply hprev
        · intro x hx
          have h := Finset.mem_erase.mp hx
          have hxA := hA x h.2
          omega
        · intro x y hx hy
          exact hinc x y (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
      have hpi : Nat.primeCounting n = Nat.primeCounting (n-1) + 1 := by
        have hn' : n-1+1 = n := by omega
        have hp' : Nat.Prime (n-1+1) := by simpa [hn'] using hp
        have h := Nat.primesLE_succ (n-1)
        rw [ite_eq_left hp'] at h
        have he := congrArg Finset.card h
        rw [Finset.card_insert_of_notMem (Nat.notMem_primesLE (n-1)), hn', Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at he
        exact he
      by_cases he : n ∈ A
      · rw [Finset.card_erase_of_mem he] at hprevCard
        omega
      · rw [Finset.erase_eq_of_notMem he] at hprevCard
        omega
    let S := insert 2 (A.filter Nat.Prime)
    have h2 : 2 ∈ S := Finset.mem_insert_self 2 (A.filter Nat.Prime)
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S (fun i => i) ⟨2,h2⟩
    have hal : 2 ≤ a := hmax 2 h2
    have ha' : a = 2 ∨ a ∈ A ∧ Nat.Prime a := by simpa [S] using ha
    have hau : a < n := by
      rcases ha' with hh | hh
      · omega
      · have ht := (hA a hh.1).2
        have hne : a ≠ n := by
          intro he
          apply hp
          rw [← he]
          exact hh.2
        omega
    have hleft : (A.filter (fun x => x ≤ a)).card ≤ Nat.primeCounting a := by
      apply ih a hau hal
      · intro x hx
        have h := Finset.mem_filter.mp hx
        exact ⟨(hA x h.1).1, h.2⟩
      · intro x y hx hy
        exact hinc x y (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
    have hright : Nat.primeCounting a + (A.filter (fun x => ¬ x ≤ a)).card ≤ Nat.primeCounting n := by
      apply block n a hal (le_of_lt hau)
      · intro x hx
        have h := Finset.mem_filter.mp hx
        have hxa : a < x := lt_of_not_ge h.2
        refine ⟨hxa, (hA x h.1).2, ?_, ?_⟩
        · intro hxprime
          have hxS : x ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h.1, hxprime⟩)
          exact (not_le_of_gt hxa) (hmax x hxS)
        · rcases ha' with hh | hh
          · have hpos := Nat.totient_pos.mpr (show 0 < x from by omega)
            have hne : Nat.totient x ≠ 1 := by
              intro he
              have he' := Nat.totient_eq_one_iff.mp he
              omega
            omega
          · have hi := hinc a x hh.1 h.1 hxa
            rw [Nat.totient_prime hh.2] at hi
            omega
      · intro x y hx hy
        exact hinc x y (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
    have he := Finset.card_filter_add_card_filter_not (s := A) (fun x => x ≤ a)
    omega

#print axioms erdos49_reduction

/-- For each prime square the global inequality requires a prime in its forbidden interval. -/
theorem erdos49_square_obstruction :
    (∀ (N : ℕ), 2 ≤ N → ∀ (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → A.card ≤ Nat.primeCounting N) → ∀ (p : ℕ), Nat.Prime p → ∃ q, Nat.Prime q ∧ p^2 - p < q ∧ q < p^2 := by
  intro h p hp
  have h2 := hp.two_le
  have hf : Nat.totient (p^2) = p * (p - 1) := by
    simpa using Nat.totient_prime_pow_succ hp 1
  have hn : ¬ Nat.Prime (p^2) := Nat.Prime.not_prime_pow (by decide)
  have ha : 2 ≤ Nat.totient (p^2) := by
    rw [hf]
    have h1 : 1 ≤ p-1 := by omega
    exact Nat.mul_le_mul h2 h1
  have hp2 : 1 < p^2 := lt_of_lt_of_le ha (Nat.totient_le (p^2))
  have hlt := Nat.totient_lt (p^2) hp2
  have hb : Nat.primeCounting (Nat.totient (p^2)) + 1 ≤ Nat.primeCounting (p^2) := by
    have hh := erdos49_reduction.mp h (p^2) (Nat.totient (p^2)) ha (le_of_lt hlt) ({p^2} : Finset ℕ)
    rw [Finset.card_singleton] at hh
    apply hh
    · intro x hx
      have he := Finset.mem_singleton.mp hx
      subst x
      exact ⟨hlt, le_rfl, hn, le_rfl⟩
    · intro x y hx hy hxy
      have he := Finset.mem_singleton.mp hx
      have he' := Finset.mem_singleton.mp hy
      omega
  have hphi : Nat.totient (p^2) = p^2 - p := by
    rw [hf, Nat.mul_sub_left_distrib, Nat.mul_one, pow_two]
  apply Classical.byContradiction
  intro hno
  have hs : Nat.primesLE (p^2) ⊆ Nat.primesLE (Nat.totient (p^2)) := by
    intro q hq
    have hq' := Nat.mem_primesLE.mp hq
    refine Nat.mem_primesLE.mpr ⟨?_, hq'.2⟩
    have hne : q ≠ p^2 := by
      intro he
      apply hn
      rw [← he]
      exact hq'.2
    have hle := hq'.1
    apply le_of_not_gt
    intro hgt
    apply hno
    exact ⟨q,hq'.2,by omega,by omega⟩
  have hc := Finset.card_le_card hs
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc
  omega

#print axioms erdos49_square_obstruction

/-- On the primes and their squares the prime-window condition is also sufficient. -/
theorem erdos49_restricted_squares :
    (∀ (N : ℕ), 2 ≤ N → ∀ (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N ∧ (a = 1 ∨ Nat.Prime a ∨ ∃ p, Nat.Prime p ∧ a = p^2)) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → A.card ≤ Nat.primeCounting N) ↔ (∀ (p : ℕ), Nat.Prime p → ∃ q, Nat.Prime q ∧ p^2 - p < q ∧ q < p^2) := by
  constructor
  · intro h p hp
    have h2 := hp.two_le
    have hf : Nat.totient (p^2) = p * (p - 1) := by
      simpa using Nat.totient_prime_pow_succ hp 1
    have hn : ¬ Nat.Prime (p^2) := Nat.Prime.not_prime_pow (by decide)
    have ha : 2 ≤ Nat.totient (p^2) := by
      rw [hf]
      have h1 : 1 ≤ p-1 := by omega
      exact Nat.mul_le_mul h2 h1
    have hp2 : 2 ≤ p^2 := le_trans ha (Nat.totient_le (p^2))
    apply Classical.byContradiction
    intro hno
    have hs : ∀ q : ℕ, q ∈ Nat.primesLE (p^2) → q ≤ Nat.totient (p^2) := by
      intro q hq
      have hq' := Nat.mem_primesLE.mp hq
      have hne : q ≠ p^2 := by
        intro he
        apply hn
        rw [← he]
        exact hq'.2
      have hle := hq'.1
      have hphi : Nat.totient (p^2) = p^2 - p := by
        rw [hf, Nat.mul_sub_left_distrib, Nat.mul_one, pow_two]
      apply le_of_not_gt
      intro hgt
      apply hno
      exact ⟨q,hq'.2,by omega,by omega⟩
    have hx : p^2 ∉ Nat.primesLE (p^2) := by
      intro he
      exact hn (Nat.mem_primesLE.mp he).2
    have H := h (p^2) hp2 (insert (p^2) (Nat.primesLE (p^2)))
    rw [Finset.card_insert_of_notMem hx, Nat.primesLE_card_eq_primeCounting] at H
    have hc : Nat.primeCounting (p^2) + 1 ≤ Nat.primeCounting (p^2) := by
      apply H
      · intro x hxm
        rcases Finset.mem_insert.mp hxm with he | hh
        · subst x
          exact ⟨by omega, le_rfl, Or.inr (Or.inr ⟨p,hp,rfl⟩)⟩
        · have he := Nat.mem_primesLE.mp hh
          exact ⟨he.2.pos, he.1, Or.inr (Or.inl he.2)⟩
      · intro x y hxm hym hxy
        rcases Finset.mem_insert.mp hxm with he | hh
        · subst x
          rcases Finset.mem_insert.mp hym with hy | hy
          · omega
          · have hu := (Nat.mem_primesLE.mp hy).1
            omega
        · have hpx := (Nat.mem_primesLE.mp hh).2
          have h2x := hpx.two_le
          rw [Nat.totient_prime hpx]
          rcases Finset.mem_insert.mp hym with hy | hy
          · subst y
            have hle := hs x hh
            omega
          · rw [Nat.totient_prime (Nat.mem_primesLE.mp hy).2]
            omega
    omega
  · intro windows N hN A hA hinc
    have hchoice : ∀ x : ℕ, ∃ r, x ∈ A → Nat.Prime r ∧ Nat.totient x < r ∧ r ≤ max x 2 := by
      intro x
      by_cases hx : x ∈ A
      · rcases (hA x hx).2.2 with he | hp | hs
        · subst x
          exact ⟨2,fun _ => ⟨Nat.prime_two,by decide,by decide⟩⟩
        · exact ⟨x,fun _ => ⟨hp,Nat.totient_lt x hp.one_lt,le_max_left x 2⟩⟩
        · obtain ⟨p,hp,he⟩ := hs
          subst x
          obtain ⟨q,hq,hl,hu⟩ := windows p hp
          have hf : Nat.totient (p^2) = p * (p - 1) := by
            simpa using Nat.totient_prime_pow_succ hp 1
          rw [hf, Nat.mul_sub_left_distrib, Nat.mul_one, ← pow_two]
          exact ⟨q,fun _ => ⟨hq,hl,by omega⟩⟩
      · exact ⟨2,fun hh => False.elim (hx hh)⟩
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice hchoice
    have hstep : ∀ x y : ℕ, x ∈ A → y ∈ A → x < y → g x < g y := by
      intro x y hx hy hxy
      have hx1 := (hA x hx).1
      have hxg := (hg x hx).2.2
      have hyg := (hg y hy).2.1
      have hxy' := hinc x y hx hy hxy
      have hpos := Nat.totient_pos.mpr hx1
      have hmin : 2 ≤ Nat.totient y := by omega
      have hgmin : 2 < g y := by omega
      rcases (hA x hx).2.2 with h1 | hpx | hsx
      · omega
      · rw [Nat.totient_prime hpx] at hxy'
        omega
      · rcases (hA y hy).2.2 with h1 | hpy | hsy
        · omega
        · rw [Nat.totient_prime hpy] at hyg
          omega
        · obtain ⟨p,hp,ep⟩ := hsx
          obtain ⟨q,hq,eq⟩ := hsy
          subst x
          subst y
          have hpq : p < q := by
            apply lt_of_not_ge
            intro he
            apply (not_le_of_gt hxy)
            rw [pow_two,pow_two]
            exact Nat.mul_le_mul he he
          have hmul : p^2 ≤ Nat.totient (q^2) := by
            have hf : Nat.totient (q^2) = q * (q - 1) := by
              simpa using Nat.totient_prime_pow_succ hq 1
            rw [hf,pow_two]
            exact Nat.mul_le_mul (by omega) (by omega)
          omega
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      have h1 := (hA x hx).2.1
      have h2 := (hg x hx).2.2
      exact Nat.mem_primesLE.mpr ⟨by omega, (hg x hx).1⟩
    · intro x hx y hy he
      have h1 := hstep x y hx hy
      have h2 := hstep y x hy hx
      omega

#print axioms erdos49_restricted_squares

/-- Equivalence with the maximum in Formal Conjectures, with the definition expanded. -/
theorem erdos49_maximum_form :
    (∀ (N : ℕ), 2 ≤ N → ∀ (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → A.card ≤ Nat.primeCounting N) ↔ (∀ (N : ℕ), 2 ≤ N → sSup (Set.ofPred (fun k : ℕ => ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ StrictMonoOn Nat.totient (A : Set ℕ) ∧ A.card = k)) = Nat.primeCounting N) := by
  have hb : ∀ N : ℕ, BddAbove (Set.ofPred (fun k : ℕ => ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ StrictMonoOn Nat.totient (A : Set ℕ) ∧ A.card = k)) := by
    intro N
    refine ⟨(Finset.Icc 1 N).card, ?_⟩
    intro k hk
    obtain ⟨A,hA,hinc,he⟩ := hk
    rw [← he]
    exact Finset.card_le_card hA
  constructor
  · intro h N hN
    have hp : Nat.primeCounting N ∈ Set.ofPred (fun k : ℕ => ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ StrictMonoOn Nat.totient (A : Set ℕ) ∧ A.card = k) := by
      refine ⟨Nat.primesLE N, ?_, ?_, Nat.primesLE_card_eq_primeCounting N⟩
      · intro p hp
        have hpp := Nat.mem_primesLE.mp hp
        exact Finset.mem_Icc.mpr ⟨hpp.2.pos,hpp.1⟩
      · intro p hp q hq hpq
        have hpp := (Nat.mem_primesLE.mp hp).2
        have hqq := (Nat.mem_primesLE.mp hq).2
        have h2 := hpp.two_le
        rw [Nat.totient_prime hpp,Nat.totient_prime hqq]
        omega
    apply le_antisymm
    · apply csSup_le ⟨Nat.primeCounting N,hp⟩
      intro k hk
      obtain ⟨A,hA,hinc,he⟩ := hk
      rw [← he]
      apply h N hN A
      · intro a ha
        exact Finset.mem_Icc.mp (hA ha)
      · intro a b ha hb hab
        exact hinc ha hb hab
    · exact le_csSup (hb N) hp
  · intro h N hN A hA hinc
    rw [← h N hN]
    apply le_csSup (hb N)
    refine ⟨A,?_,?_,rfl⟩
    · intro a ha
      exact Finset.mem_Icc.mpr (hA a ha)
    · intro a ha b hb hab
      exact hinc a b ha hb hab

#print axioms erdos49_maximum_form

/-- The local condition on sequences suffices for the global bound. -/
theorem erdos49_block_sequence :
    (∀ (k : ℕ) (c : Fin (k + 1) → ℕ), StrictMono c → (∀ i, 2 ≤ c i ∧ ¬ Nat.Prime (c i)) → (∀ i j, i < j → Nat.totient (c i) < Nat.totient (c j)) → k + 1 + Nat.primeCounting (Nat.totient (c 0)) ≤ Nat.primeCounting (c (Fin.last k))) → (∀ (N : ℕ), 2 ≤ N → ∀ (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → A.card ≤ Nat.primeCounting N) := by
  intro hchain
  apply erdos49_reduction.mpr
  intro N a ha haN B hB hinc
  by_cases hzero : B.card = 0
  · rw [hzero, Nat.add_zero]
    exact Nat.monotone_primeCounting haN
  let k := B.card - 1
  have hcard : B.card = k + 1 := by
    dsimp [k]
    omega
  let c : Fin (k + 1) → ℕ := B.orderEmbOfFin hcard
  have hmem : ∀ i, c i ∈ B := B.orderEmbOfFin_mem hcard
  have hmono : StrictMono c := (B.orderEmbOfFin hcard).strictMono
  have hcomp : ∀ i, 2 ≤ c i ∧ ¬ Nat.Prime (c i) := by
    intro i
    have hi := hB (c i) (hmem i)
    exact ⟨le_trans ha (le_of_lt hi.1), hi.2.2.1⟩
  have hphi : ∀ i j, i < j → Nat.totient (c i) < Nat.totient (c j) := by
    intro i j hij
    exact hinc (c i) (c j) (hmem i) (hmem j) (hmono hij)
  have hfirst := Nat.monotone_primeCounting (hB (c 0) (hmem 0)).2.2.2
  have hlast := Nat.monotone_primeCounting (hB (c (Fin.last k)) (hmem (Fin.last k))).2.1
  have hbound := hchain k c hmono hcomp hphi
  omega

#print axioms erdos49_block_sequence

/-- Injective prime representatives imply the global bound. -/
theorem erdos49_matching_suffices :
    (∀ (N : ℕ) (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → ∃ f : ℕ → ℕ, Set.InjOn f (A : Set ℕ) ∧ ∀ a : ℕ, a ∈ A → Nat.Prime (f a) ∧ Nat.totient a < f a ∧ f a ≤ max a 2) → (∀ (N : ℕ), 2 ≤ N → ∀ (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → A.card ≤ Nat.primeCounting N) := by
  intro assignment N hn A hA hi
  obtain ⟨g, hg, hspec⟩ := assignment N A hA hi
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn g
  · intro x hx
    have hxA := (hA x hx).2
    have hxg := (hspec x hx).2.2
    exact Nat.mem_primesLE.mpr ⟨by omega, (hspec x hx).1⟩
  · exact hg

#print axioms erdos49_matching_suffices

/-- Each selected prime before a nonprime lies below or at its totient. -/
theorem erdos49_prefix_primes :
    ∀ (A : Finset ℕ) (c : ℕ), c ∈ A → ¬ Nat.Prime c → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → ((A.filter Nat.Prime).filter (fun p => p ≤ c)).card ≤ ((Finset.range (Nat.totient c + 1)).filter Nat.Prime).card := by
  intro A c hc hnc hi
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hmem,hpc⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpA,hpP⟩ := Finset.mem_filter.mp hmem
  have hne : p ≠ c := by
    intro he
    subst p
    exact hnc hpP
  have h := hi p c hpA hc (by omega)
  rw [Nat.totient_prime hpP] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hpP⟩

#print axioms erdos49_prefix_primes

/-- The global bound forces a prime inside every composite window. -/
theorem erdos49_singleton :
    (∀ (N : ℕ), 2 ≤ N → ∀ (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → A.card ≤ Nat.primeCounting N) → (∀ (c : ℕ), 2 ≤ c → ¬ Nat.Prime c → ∃ q : ℕ, Nat.Prime q ∧ Nat.totient c < q ∧ q < c) := by
  intro h c hc hn
  have hlt := Nat.totient_lt c (by omega)
  have ha : 2 ≤ Nat.totient c := by
    have hpos := Nat.totient_pos.mpr (show 0 < c from by omega)
    have hne : Nat.totient c ≠ 1 := by
      intro he
      have ht := Nat.totient_eq_one_iff.mp he
      have hc2 : c ≠ 2 := by
        intro h2
        apply hn
        rw [h2]
        exact Nat.prime_two
      omega
    omega
  have hb : Nat.primeCounting (Nat.totient c) + 1 ≤ Nat.primeCounting c := by
    have hh := erdos49_reduction.mp h c (Nat.totient c) ha (le_of_lt hlt) ({c} : Finset ℕ)
    rw [Finset.card_singleton] at hh
    apply hh
    · intro x hx
      have he := Finset.mem_singleton.mp hx
      subst x
      exact ⟨hlt, le_rfl, hn, le_rfl⟩
    · intro x y hx hy hxy
      have he := Finset.mem_singleton.mp hx
      have he' := Finset.mem_singleton.mp hy
      omega
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting] at hb
  obtain ⟨q,hq,hnq⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hq
  have hne : q ≠ c := by
    intro he
    subst q
    exact hn hp
  have hu : ¬ q ≤ Nat.totient c := fun hle' => hnq (Nat.mem_primesLE.mpr ⟨hle',hp⟩)
  exact ⟨q,hp,by omega,by omega⟩

#print axioms erdos49_singleton

/-- Conversely, the global bound gives prime representatives via increasing ranks. -/
theorem erdos49_matching_necessary :
    (∀ (N : ℕ), 2 ≤ N → ∀ (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → A.card ≤ Nat.primeCounting N) → (∀ (N : ℕ) (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → ∃ f : ℕ → ℕ, Set.InjOn f (A : Set ℕ) ∧ ∀ a : ℕ, a ∈ A → Nat.Prime (f a) ∧ Nat.totient a < f a ∧ f a ≤ max a 2) := by
  intro globalBound N A hA hinc
  let seg (z x : ℕ) := A.filter (fun t => z ≤ t ∧ t ≤ x)
  let starts (x : ℕ) := A.filter (fun t => t ≤ x)
  let score (z x : ℕ) := Nat.primeCounting (Nat.totient z) + (seg z x).card
  let rank (x : ℕ) := (starts x).sup (fun z => score z x)
  have hlo : ∀ x : ℕ, x ∈ A → Nat.primeCounting (Nat.totient x) < rank x := by
    intro x hx
    have h1 : x ∈ seg x x := Finset.mem_filter.mpr ⟨hx,le_rfl,le_rfl⟩
    have h2 : x ∈ starts x := Finset.mem_filter.mpr ⟨hx,le_rfl⟩
    have h3 := Finset.card_pos.mpr (show (seg x x).Nonempty from ⟨x,h1⟩)
    have h4 : score x x ≤ rank x := Finset.le_sup (f := fun z => score z x) h2
    unfold score at h4
    omega
  have hhi : ∀ x : ℕ, x ∈ A → rank x ≤ Nat.primeCounting (max x 2) := by
    intro x _hx
    apply Finset.sup_le
    intro z hz
    obtain ⟨hzA,hzx⟩ := Finset.mem_filter.mp hz
    have hsep : ∀ p : ℕ, p ∈ Nat.primesLE (Nat.totient z) → p < z := by
      intro p hp
      obtain ⟨hpz,hpr⟩ := Nat.mem_primesLE.mp hp
      have h2 := hpr.two_le
      have h3 := Nat.totient_le z
      exact lt_of_le_of_lt hpz (Nat.totient_lt z (by omega))
    have hd : Disjoint (Nat.primesLE (Nat.totient z)) (seg z x) := by
      apply Finset.disjoint_left.mpr
      intro p hp ht
      exact (not_lt_of_ge (Finset.mem_filter.mp ht).2.1) (hsep p hp)
    have h := globalBound (max x 2) (le_max_right x 2)
      (Nat.primesLE (Nat.totient z) ∪ seg z x)
    rw [Finset.card_union_of_disjoint hd, Nat.primesLE_card_eq_primeCounting] at h
    apply h
    · intro t ht
      rcases Finset.mem_union.mp ht with hp | hs
      · have hl := hsep t hp
        exact ⟨(Nat.mem_primesLE.mp hp).2.pos,by omega⟩
      · have hs' := Finset.mem_filter.mp hs
        exact ⟨(hA t hs'.1).1,le_trans hs'.2.2 (le_max_left x 2)⟩
    · intro p t hp ht hpt
      rcases Finset.mem_union.mp hp with hpp | hps
      · have hpr := Nat.mem_primesLE.mp hpp
        have h2 := hpr.2.two_le
        rw [Nat.totient_prime hpr.2]
        rcases Finset.mem_union.mp ht with htp | hts
        · rw [Nat.totient_prime (Nat.mem_primesLE.mp htp).2]
          omega
        · obtain ⟨htA,hzt,_htx⟩ := Finset.mem_filter.mp hts
          have htz : Nat.totient z ≤ Nat.totient t := by
            rcases eq_or_lt_of_le hzt with he | hl
            · rw [he]
            · exact le_of_lt (hinc z t hzA htA hl)
          have hle := hpr.1
          omega
      · obtain ⟨hpA,hzp,_hpx⟩ := Finset.mem_filter.mp hps
        rcases Finset.mem_union.mp ht with htp | hts
        · have hlt := hsep t htp
          omega
        · exact hinc p t hpA (Finset.mem_filter.mp hts).1 hpt
  have step : ∀ x y : ℕ, x ∈ A → y ∈ A → x < y → rank x < rank y := by
    intro x y hx hy hxy
    have hpos := hlo y hy
    suffices h : rank x ≤ rank y - 1 by omega
    apply Finset.sup_le
    intro z hz
    obtain ⟨hzA,hzx⟩ := Finset.mem_filter.mp hz
    have hzy : z ∈ starts y := Finset.mem_filter.mpr ⟨hzA,by omega⟩
    have hcard : (seg z x).card < (seg z y).card := by
      apply Finset.card_lt_card
      constructor
      · intro t ht
        obtain ⟨htA,hzt,htx⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨htA,hzt,by omega⟩
      · intro hsub
        have hm : y ∈ seg z y := Finset.mem_filter.mpr ⟨hy,by omega,le_rfl⟩
        exact (not_le_of_gt hxy) (Finset.mem_filter.mp (hsub hm)).2.2
    have hle : score z y ≤ rank y := Finset.le_sup (f := fun u => score u y) hzy
    unfold score at hle ⊢
    omega
  let g (x : ℕ) := Nat.nth Nat.Prime (rank x - 1)
  have hgr : ∀ x : ℕ, x ∈ A → Nat.primeCounting (g x) = rank x := by
    intro x hx
    have hp := Nat.prime_nth_prime (rank x - 1)
    have he := Nat.primeCounting'_nth_eq (rank x - 1)
    have hpos := hlo x hx
    unfold g Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ, ite_eq_left hp]
    unfold Nat.primeCounting' at he
    omega
  refine ⟨g,?_,?_⟩
  · intro x hx y hy he
    have h1 := hgr x hx
    have h2 := hgr y hy
    rw [he] at h1
    have h3 := step x y hx hy
    have h4 := step y x hy hx
    omega
  · intro x hx
    refine ⟨Nat.prime_nth_prime _,?_,?_⟩
    · apply lt_of_not_ge
      intro h
      have hle := Nat.monotone_primeCounting h
      rw [hgr x hx] at hle
      exact (not_le_of_gt (hlo x hx)) hle
    · apply le_of_not_gt
      intro h
      have hle := Nat.monotone_primeCounting' (show max x 2 + 1 ≤ g x from h)
      change Nat.primeCounting (max x 2) ≤ Nat.primeCounting' (Nat.nth Nat.Prime (rank x - 1)) at hle
      rw [Nat.primeCounting'_nth_eq] at hle
      have hl := hlo x hx
      have hu := hhi x hx
      omega

#print axioms erdos49_matching_necessary

/-- The exact bound excludes, and follows from excluding, linked blocks with unit excess. -/
theorem erdos49_linked_blocks :
    (∀ (N : ℕ), 2 ≤ N → ∀ (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → A.card ≤ Nat.primeCounting N) ↔ (∀ (N a : ℕ), 2 ≤ a → a ≤ N → ∀ (B : Finset ℕ), (∀ (x : ℕ), x ∈ B → a < x ∧ x ≤ N ∧ ¬ Nat.Prime x ∧ a ≤ Nat.totient x) → (∀ (x y : ℕ), x ∈ B → y ∈ B → x < y → Nat.totient x < Nat.totient y) → N ∈ B → (∃ z : ℕ, z ∈ B ∧ Nat.totient z = a) → Nat.primeCounting a + B.card = Nat.primeCounting N + 1 → (∀ (x y : ℕ), x ∈ B → y ∈ B → x < y → (∀ z : ℕ, z ∈ B → z ≤ x ∨ y ≤ z) → ∃ r : ℕ, Nat.Prime r ∧ Nat.totient y < r ∧ r < x ∧ Nat.primeCounting r = Nat.primeCounting a + (B.filter (fun z => z ≤ x)).card) → False) := by
  constructor
  · intro h N a ha haN B hB hi _hN _hl he _hw
    have hh := erdos49_reduction.mp h N a ha haN B hB hi
    omega
  · intro forbid
    apply erdos49_reduction.mpr
    have byLength : ∀ h N a : ℕ, N - a = h → 2 ≤ a → a ≤ N →
        ∀ B : Finset ℕ, (∀ x : ℕ, x ∈ B → a < x ∧ x ≤ N ∧ ¬ Nat.Prime x ∧ a ≤ Nat.totient x) →
        (∀ x y : ℕ, x ∈ B → y ∈ B → x < y → Nat.totient x < Nat.totient y) →
        Nat.primeCounting a + B.card ≤ Nat.primeCounting N := by
      intro h
      refine Nat.strongRecOn h ?_
      intro len ih N a hlen ha haN B hB hi
      apply le_of_not_gt
      intro bad
      have hmono := Nat.monotone_primeCounting haN
      have hp : B.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨t,ht⟩ := hp
      have htB := hB t ht
      have haN' : a < N := by omega
      have hprev : Nat.primeCounting a + (B.erase N).card ≤ Nat.primeCounting (N-1) := by
        apply ih (N-1-a) (by omega) (N-1) a rfl ha (by omega)
        · intro x hx
          obtain ⟨hne,hxB⟩ := Finset.mem_erase.mp hx
          have hb := hB x hxB
          exact ⟨hb.1, by omega, hb.2.2⟩
        · intro x y hx hy
          exact hi x y (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
      have hpi := Nat.monotone_primeCounting (show N-1 ≤ N from by omega)
      have hN : N ∈ B := by
        apply Classical.byContradiction
        intro hn
        rw [Finset.erase_eq_of_notMem hn] at hprev
        omega
      rw [Finset.card_erase_of_mem hN] at hprev
      have he : Nat.primeCounting a + B.card = Nat.primeCounting N + 1 := by omega
      have hl : ∃ z : ℕ, z ∈ B ∧ Nat.totient z = a := by
        apply Classical.byContradiction
        intro hn
        have hh : Nat.primeCounting (a+1) + B.card ≤ Nat.primeCounting N := by
          apply ih (N-(a+1)) (by omega) N (a+1) rfl (by omega) (by omega) B
          · intro x hx
            have hb := hB x hx
            have hne : Nat.totient x ≠ a := fun heq => hn ⟨x,hx,heq⟩
            have hlt := Nat.totient_lt x (by omega)
            exact ⟨by omega,hb.2.1,hb.2.2.1,by omega⟩
          · exact hi
        have hm := Nat.monotone_primeCounting (show a ≤ a+1 from by omega)
        omega
      apply forbid N a ha haN B hB hi hN hl he
      intro x y hx hy hxy adj
      have hxB := hB x hx
      have hyB := hB y hy
      have hlt := Nat.totient_lt y (by omega)
      have hinc := hi x y hx hy hxy
      have hleft : Nat.primeCounting a + (B.filter (fun z => z ≤ x)).card ≤ Nat.primeCounting x := by
        apply ih (x-a) (by omega) x a rfl ha (by omega)
        · intro z hz
          obtain ⟨hzB,hzx⟩ := Finset.mem_filter.mp hz
          have hb := hB z hzB
          exact ⟨hb.1,hzx,hb.2.2⟩
        · intro p q hp hq
          exact hi p q (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
      have hright : Nat.primeCounting (Nat.totient y) + (B.filter (fun z => ¬ z ≤ x)).card ≤ Nat.primeCounting N := by
        apply ih (N-Nat.totient y) (by omega) N (Nat.totient y) rfl (by omega) (by omega)
        · intro z hz
          obtain ⟨hzB,hzx⟩ := Finset.mem_filter.mp hz
          have hb := hB z hzB
          have hyz := (adj z hzB).resolve_left hzx
          have hle : Nat.totient y ≤ Nat.totient z := by
            rcases eq_or_lt_of_le hyz with hsame | hless
            · rw [hsame]
            · exact le_of_lt (hi y z hy hzB hless)
          exact ⟨by omega, hb.2.1, hb.2.2.1, hle⟩
        · intro p q hp hq
          exact hi p q (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
      have hcard := Finset.card_filter_add_card_filter_not (s := B) (fun z => z ≤ x)
      let k := Nat.primeCounting a + (B.filter (fun z => z ≤ x)).card
      have hlo : Nat.primeCounting (Nat.totient y) < k := by
        unfold k
        omega
      have hhi : k ≤ Nat.primeCounting x := hleft
      let r := Nat.nth Nat.Prime (k-1)
      have hr : Nat.Prime r := Nat.prime_nth_prime _
      have hrank : Nat.primeCounting r = k := by
        have h0 : Nat.primeCounting' r = k-1 := Nat.primeCounting'_nth_eq _
        unfold Nat.primeCounting Nat.primeCounting'
        rw [Nat.count_succ, ite_eq_left hr]
        unfold Nat.primeCounting' at h0
        omega
      refine ⟨r, hr, ?_, ?_, hrank⟩
      · apply lt_of_not_ge
        intro hle
        have hh := Nat.monotone_primeCounting hle
        omega
      · have hne : x ≠ r := by
          intro heq
          apply hxB.2.2.1
          rw [heq]
          exact hr
        apply lt_of_not_ge
        intro hle
        have hh := Nat.monotone_primeCounting' (show x+1 ≤ r from by omega)
        change Nat.primeCounting x ≤ Nat.primeCounting' (Nat.nth Nat.Prime (k-1)) at hh
        rw [Nat.primeCounting'_nth_eq] at hh
        omega
    intro N a
    exact byLength (N-a) N a rfl

#print axioms erdos49_linked_blocks

/-- It suffices to find one interval meeting no more of the block windows than its prime count. -/
theorem erdos49_one_interval :
    (∀ (N : ℕ), 2 ≤ N → ∀ (A : Finset ℕ), (∀ (a : ℕ), a ∈ A → 1 ≤ a ∧ a ≤ N) → (∀ (a b : ℕ), a ∈ A → b ∈ A → a < b → Nat.totient a < Nat.totient b) → A.card ≤ Nat.primeCounting N) ↔ (∀ (N a : ℕ), 2 ≤ a → a < N → ∀ (B : Finset ℕ), (∀ (x : ℕ), x ∈ B → a < x ∧ x ≤ N ∧ ¬ Nat.Prime x ∧ a ≤ Nat.totient x) → (∀ (x y : ℕ), x ∈ B → y ∈ B → x < y → Nat.totient x < Nat.totient y) → ∃ u v : ℕ, a ≤ u ∧ u < v ∧ v ≤ N ∧ Nat.primeCounting u + (B.filter (fun z => u < z ∧ Nat.totient z < v)).card ≤ Nat.primeCounting v) := by
  constructor
  · intro h N a ha haN B hB hi
    refine ⟨a,N,le_rfl,haN,le_rfl,?_⟩
    have hh := erdos49_reduction.mp h N a ha (le_of_lt haN) B hB hi
    have hf := Finset.card_filter_le B (fun z => a < z ∧ Nat.totient z < N)
    omega
  · intro cut
    apply erdos49_reduction.mpr
    have byLength : ∀ h N a : ℕ, N - a = h → 2 ≤ a → a ≤ N →
        ∀ B : Finset ℕ, (∀ x : ℕ, x ∈ B → a < x ∧ x ≤ N ∧ ¬ Nat.Prime x ∧ a ≤ Nat.totient x) →
        (∀ x y : ℕ, x ∈ B → y ∈ B → x < y → Nat.totient x < Nat.totient y) →
        Nat.primeCounting a + B.card ≤ Nat.primeCounting N := by
      intro h
      refine Nat.strongRecOn h ?_
      intro len ih N a hlen ha haN B hB hi
      rcases eq_or_lt_of_le haN with he | hlt
      · have hb : B = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro z hz
          have h := hB z hz
          omega
        simp [hb,he]
      obtain ⟨u,v,hau,huv,hvN,hm⟩ := cut N a ha hlt B hB hi
      have hl : Nat.primeCounting a + (B.filter (fun z => ¬ u < z)).card ≤ Nat.primeCounting u := by
        apply ih (u-a) (by omega) u a rfl ha hau
        · intro z hz
          obtain ⟨hzB,hz'⟩ := Finset.mem_filter.mp hz
          have hb := hB z hzB
          exact ⟨hb.1,by omega,hb.2.2⟩
        · intro p q hp hq
          exact hi p q (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
      let C := B.filter (fun z => u < z)
      have hr : Nat.primeCounting v + (C.filter (fun z => ¬ Nat.totient z < v)).card ≤ Nat.primeCounting N := by
        apply ih (N-v) (by omega) N v rfl (by omega) hvN
        · intro z hz
          obtain ⟨hzC,hz'⟩ := Finset.mem_filter.mp hz
          have hb := hB z (Finset.mem_filter.mp hzC).1
          have hh := Nat.totient_lt z (by omega)
          exact ⟨by omega,hb.2.1,hb.2.2.1,by omega⟩
        · intro p q hp hq
          exact hi p q (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have eq1 := Finset.card_filter_add_card_filter_not (s := B) (fun z => u < z)
      have eq2 := Finset.card_filter_add_card_filter_not (s := C) (fun z => Nat.totient z < v)
      unfold C at hr eq2
      rw [Finset.filter_filter] at eq2
      omega
    intro N a ha haN B hB hi
    exact byLength (N-a) N a rfl ha haN B hB hi

#print axioms erdos49_one_interval
