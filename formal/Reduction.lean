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
