import Results.OEIS_A398429_MultinomialSidon_N17_N18
import Results.OEIS_A398429_MultinomialSidon_N19
import Results.OEIS_A400437_N39_LowerBound27
import Results.OEIS_A400437_TorusNoThreeInLine_N40
import Results.OEIS_A400437_TorusNoThreeInLine_N42

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

def IsMultinomialCoeff (n v : Nat) : Prop :=
  ∃ parts : List Nat,
    (∀ k ∈ parts, 1 ≤ k) ∧
    parts.foldr (· + ·) 0 = n ∧
    v * (parts.map fact).foldr (· * ·) 1 = fact n

def IsSidonSet (S : List Nat) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d

def OnTorusLine (n a b t1 t2 : Nat) (p : Nat × Nat) : Prop :=
  ∃ w : Nat, p.1 = (a + w * t1) % n ∧ p.2 = (b + w * t2) % n

def IsTorusNoThreeInLineSet (n : Nat) (P : List (Nat × Nat)) : Prop :=
  P.Nodup ∧
  (∀ p ∈ P, p.1 < n ∧ p.2 < n) ∧
  (∀ a b t1 t2 : Nat, Nat.gcd (Nat.gcd t1 t2) n = 1 →
    ∀ p1 ∈ P, ∀ p2 ∈ P, ∀ p3 ∈ P,
      p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      ¬ (OnTorusLine n a b t1 t2 p1 ∧ OnTorusLine n a b t1 t2 p2 ∧ OnTorusLine n a b t1 t2 p3))

namespace ResultsBridge

theorem mul_of_mod_zero_div_eq {fn denom v : Nat} (hmod : fn % denom = 0) (hdiv : fn / denom = v) :
    v * denom = fn := by
  have h := Nat.div_add_mod fn denom
  rw [hdiv, hmod, Nat.add_zero, Nat.mul_comm] at h
  exact h

theorem nodup_append_disjoint : ∀ {l1 l2 : List Nat}, (l1 ++ l2).Nodup → ∀ z, z ∈ l1 → z ∈ l2 → False
  | [], _, _, _, h1, _ => nomatch h1
  | u :: us, l2, h, z, h1, h2 => by
    simp only [List.cons_append, List.nodup_cons] at h
    rcases List.mem_cons.mp h1 with rfl | h1'
    · exact h.1 (List.mem_append_right _ h2)
    · exact nodup_append_disjoint h.2 z h1' h2

theorem nodup_of_append_right : ∀ {l1 l2 : List Nat}, (l1 ++ l2).Nodup → l2.Nodup
  | [], _, h => h
  | _ :: _, _, h => nodup_of_append_right (List.nodup_cons.mp h).2

-- Bridge for N17
theorem n17_fact_eq : ∀ k, ZimnyCreative.Combinatorics.OEISA398429.N17.fact k = fact k
  | 0 => rfl
  | k + 1 => congrArg ((k + 1) * ·) (n17_fact_eq k)

theorem n17_sum_eq : ∀ l, ZimnyCreative.Combinatorics.OEISA398429.N17.listSum l = l.foldr (· + ·) 0
  | [] => rfl
  | x :: xs => congrArg (x + ·) (n17_sum_eq xs)

theorem n17_prod_eq : ∀ l, ZimnyCreative.Combinatorics.OEISA398429.N17.listProd l = l.foldr (· * ·) 1
  | [] => rfl
  | x :: xs => congrArg (x * ·) (n17_prod_eq xs)

theorem n17_map_fact_eq : ∀ l : List Nat,
    l.map ZimnyCreative.Combinatorics.OEISA398429.N17.fact = l.map fact
  | [] => rfl
  | x :: xs => by rw [List.map_cons, List.map_cons, n17_fact_eq x, n17_map_fact_eq xs]

theorem n17_mem_pairSumsFrom {x : Nat} :
    ∀ {l : List Nat} {y : Nat}, y ∈ l → x + y ∈ ZimnyCreative.Combinatorics.OEISA398429.N17.pairSumsFrom x l
  | [], _, hy => nomatch hy
  | _ :: ys, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact List.Mem.head _
    · exact List.Mem.tail _ (n17_mem_pairSumsFrom hy')

theorem n17_mem_allPairSums :
    ∀ {l : List Nat} {u v : Nat}, List.Pairwise (· < ·) l → u ∈ l → v ∈ l → u ≤ v →
      u + v ∈ ZimnyCreative.Combinatorics.OEISA398429.N17.allPairSums l
  | [], _, _, _, hu, _, _ => nomatch hu
  | w :: ws, u, v, hpw, hu, hv, huv => by
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact List.mem_append_left _ (n17_mem_pairSumsFrom hv)
    · rcases List.mem_cons.mp hv with rfl | hv'
      · have hwu : v < u := List.rel_of_pairwise_cons hpw hu'
        omega
      · exact List.mem_append_right _ (n17_mem_allPairSums (List.Pairwise.of_cons hpw) hu' hv' huv)

theorem n17_isSidon :
    ∀ {l : List Nat}, List.Pairwise (· < ·) l →
      (ZimnyCreative.Combinatorics.OEISA398429.N17.allPairSums l).Nodup → IsSidonSet l
  | [], _, _ => fun _ ha => nomatch ha
  | x :: xs, hpw, hnd => by
    intro a ha b hb c hc d hd hab hcd hsum
    have hpw_xs : List.Pairwise (· < ·) xs := List.Pairwise.of_cons hpw
    have hnd_xs : (ZimnyCreative.Combinatorics.OEISA398429.N17.allPairSums xs).Nodup :=
      nodup_of_append_right hnd
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨rfl, by omega⟩
      · rcases List.mem_cons.mp hd with rfl | hd'
        · have hxc : d < c := List.rel_of_pairwise_cons hpw hc'
          omega
        · have h1 := n17_mem_pairSumsFrom hb (x := a)
          have h2 := n17_mem_allPairSums hpw_xs hc' hd' hcd
          rw [← hsum] at h2
          exact False.elim (nodup_append_disjoint hnd (a + b) h1 h2)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have hxa : b < a := List.rel_of_pairwise_cons hpw ha'
        omega
      · rcases List.mem_cons.mp hc with rfl | hc'
        · have h1 := n17_mem_pairSumsFrom hd (x := c)
          have h2 := n17_mem_allPairSums hpw_xs ha' hb' hab
          rw [hsum] at h2
          exact False.elim (nodup_append_disjoint hnd (c + d) h1 h2)
        · rcases List.mem_cons.mp hd with rfl | hd'
          · have hxc : d < c := List.rel_of_pairwise_cons hpw hc'
            omega
          · exact n17_isSidon hpw_xs hnd_xs a ha' b hb' c hc' d hd' hab hcd hsum

-- Bridge for N18
theorem n18_fact_eq : ∀ k, ZimnyCreative.Combinatorics.OEISA398429.N18.fact k = fact k
  | 0 => rfl
  | k + 1 => congrArg ((k + 1) * ·) (n18_fact_eq k)

theorem n18_sum_eq : ∀ l, ZimnyCreative.Combinatorics.OEISA398429.N18.listSum l = l.foldr (· + ·) 0
  | [] => rfl
  | x :: xs => congrArg (x + ·) (n18_sum_eq xs)

theorem n18_prod_eq : ∀ l, ZimnyCreative.Combinatorics.OEISA398429.N18.listProd l = l.foldr (· * ·) 1
  | [] => rfl
  | x :: xs => congrArg (x * ·) (n18_prod_eq xs)

theorem n18_map_fact_eq : ∀ l : List Nat,
    l.map ZimnyCreative.Combinatorics.OEISA398429.N18.fact = l.map fact
  | [] => rfl
  | x :: xs => by rw [List.map_cons, List.map_cons, n18_fact_eq x, n18_map_fact_eq xs]

theorem n18_mem_pairSumsFrom {x : Nat} :
    ∀ {l : List Nat} {y : Nat}, y ∈ l → x + y ∈ ZimnyCreative.Combinatorics.OEISA398429.N18.pairSumsFrom x l
  | [], _, hy => nomatch hy
  | _ :: ys, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact List.Mem.head _
    · exact List.Mem.tail _ (n18_mem_pairSumsFrom hy')

theorem n18_mem_allPairSums :
    ∀ {l : List Nat} {u v : Nat}, List.Pairwise (· < ·) l → u ∈ l → v ∈ l → u ≤ v →
      u + v ∈ ZimnyCreative.Combinatorics.OEISA398429.N18.allPairSums l
  | [], _, _, _, hu, _, _ => nomatch hu
  | w :: ws, u, v, hpw, hu, hv, huv => by
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact List.mem_append_left _ (n18_mem_pairSumsFrom hv)
    · rcases List.mem_cons.mp hv with rfl | hv'
      · have hwu : v < u := List.rel_of_pairwise_cons hpw hu'
        omega
      · exact List.mem_append_right _ (n18_mem_allPairSums (List.Pairwise.of_cons hpw) hu' hv' huv)

theorem n18_isSidon :
    ∀ {l : List Nat}, List.Pairwise (· < ·) l →
      (ZimnyCreative.Combinatorics.OEISA398429.N18.allPairSums l).Nodup → IsSidonSet l
  | [], _, _ => fun _ ha => nomatch ha
  | x :: xs, hpw, hnd => by
    intro a ha b hb c hc d hd hab hcd hsum
    have hpw_xs : List.Pairwise (· < ·) xs := List.Pairwise.of_cons hpw
    have hnd_xs : (ZimnyCreative.Combinatorics.OEISA398429.N18.allPairSums xs).Nodup :=
      nodup_of_append_right hnd
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨rfl, by omega⟩
      · rcases List.mem_cons.mp hd with rfl | hd'
        · have hxc : d < c := List.rel_of_pairwise_cons hpw hc'
          omega
        · have h1 := n18_mem_pairSumsFrom hb (x := a)
          have h2 := n18_mem_allPairSums hpw_xs hc' hd' hcd
          rw [← hsum] at h2
          exact False.elim (nodup_append_disjoint hnd (a + b) h1 h2)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have hxa : b < a := List.rel_of_pairwise_cons hpw ha'
        omega
      · rcases List.mem_cons.mp hc with rfl | hc'
        · have h1 := n18_mem_pairSumsFrom hd (x := c)
          have h2 := n18_mem_allPairSums hpw_xs ha' hb' hab
          rw [hsum] at h2
          exact False.elim (nodup_append_disjoint hnd (c + d) h1 h2)
        · rcases List.mem_cons.mp hd with rfl | hd'
          · have hxc : d < c := List.rel_of_pairwise_cons hpw hc'
            omega
          · exact n18_isSidon hpw_xs hnd_xs a ha' b hb' c hc' d hd' hab hcd hsum

-- Bridge for N19
theorem n19_fact_eq : ∀ k, ZimnyCreative.Combinatorics.OEISA398429.N19.fact k = fact k
  | 0 => rfl
  | k + 1 => congrArg ((k + 1) * ·) (n19_fact_eq k)

theorem n19_sum_eq : ∀ l, ZimnyCreative.Combinatorics.OEISA398429.N19.listSum l = l.foldr (· + ·) 0
  | [] => rfl
  | x :: xs => congrArg (x + ·) (n19_sum_eq xs)

theorem n19_prod_eq : ∀ l, ZimnyCreative.Combinatorics.OEISA398429.N19.listProd l = l.foldr (· * ·) 1
  | [] => rfl
  | x :: xs => congrArg (x * ·) (n19_prod_eq xs)

theorem n19_map_fact_eq : ∀ l : List Nat,
    l.map ZimnyCreative.Combinatorics.OEISA398429.N19.fact = l.map fact
  | [] => rfl
  | x :: xs => by rw [List.map_cons, List.map_cons, n19_fact_eq x, n19_map_fact_eq xs]

end ResultsBridge

theorem oeis_a398429_n17_ge_96 :
    ∃ S : List Nat, S.Nodup ∧ (∀ v ∈ S, IsMultinomialCoeff 17 v) ∧ IsSidonSet S ∧ 96 ≤ S.length := by
  refine ⟨ZimnyCreative.Combinatorics.OEISA398429.N17.vals,
    ZimnyCreative.Combinatorics.OEISA398429.N17.vals_nodup, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.mp hv with ⟨⟨val, parts⟩, hmem, rfl⟩
    have hvld := List.all_eq_true.mp ZimnyCreative.Combinatorics.OEISA398429.N17.witness_all_in_Bn (val, parts) hmem
    simp only [ZimnyCreative.Combinatorics.OEISA398429.N17.validMultinomial,
      Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.all_eq_true, Nat.ble_eq] at hvld
    rcases hvld with ⟨⟨⟨⟨hsum, hpos⟩, _⟩, hmod⟩, hdiv⟩
    refine ⟨parts, hpos, ?_, ?_⟩
    · rw [← ResultsBridge.n17_sum_eq]
      exact hsum
    · have hmul := ResultsBridge.mul_of_mod_zero_div_eq hmod hdiv
      rw [ResultsBridge.n17_prod_eq, ResultsBridge.n17_map_fact_eq, ResultsBridge.n17_fact_eq] at hmul
      exact hmul
  · exact ResultsBridge.n17_isSidon
      (ZimnyCreative.Combinatorics.OEISA398429.N17.pairwise_lt_of_isStrictlyInc _
        ZimnyCreative.Combinatorics.OEISA398429.N17.vals_strictly_inc)
      ZimnyCreative.Combinatorics.OEISA398429.N17.vals_is_sidon
  · rw [ZimnyCreative.Combinatorics.OEISA398429.N17.witness_length]
    exact Nat.le_refl 96

theorem oeis_a398429_n18_ge_119 :
    ∃ S : List Nat, S.Nodup ∧ (∀ v ∈ S, IsMultinomialCoeff 18 v) ∧ IsSidonSet S ∧ 119 ≤ S.length := by
  refine ⟨ZimnyCreative.Combinatorics.OEISA398429.N18.vals,
    ZimnyCreative.Combinatorics.OEISA398429.N18.vals_nodup, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.mp hv with ⟨⟨val, parts⟩, hmem, rfl⟩
    have hvld := List.all_eq_true.mp ZimnyCreative.Combinatorics.OEISA398429.N18.witness_all_in_Bn (val, parts) hmem
    simp only [ZimnyCreative.Combinatorics.OEISA398429.N18.validMultinomial,
      Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.all_eq_true, Nat.ble_eq] at hvld
    rcases hvld with ⟨⟨⟨⟨hsum, hpos⟩, _⟩, hmod⟩, hdiv⟩
    refine ⟨parts, hpos, ?_, ?_⟩
    · rw [← ResultsBridge.n18_sum_eq]
      exact hsum
    · have hmul := ResultsBridge.mul_of_mod_zero_div_eq hmod hdiv
      rw [ResultsBridge.n18_prod_eq, ResultsBridge.n18_map_fact_eq, ResultsBridge.n18_fact_eq] at hmul
      exact hmul
  · exact ResultsBridge.n18_isSidon
      (ZimnyCreative.Combinatorics.OEISA398429.N18.pairwise_lt_of_isStrictlyInc _
        ZimnyCreative.Combinatorics.OEISA398429.N18.vals_strictly_inc)
      ZimnyCreative.Combinatorics.OEISA398429.N18.vals_is_sidon
  · rw [ZimnyCreative.Combinatorics.OEISA398429.N18.witness_length]
    exact Nat.le_refl 119

theorem oeis_a398429_n19_ge_133 :
    ∃ S : List Nat, S.Nodup ∧ (∀ v ∈ S, IsMultinomialCoeff 19 v) ∧ IsSidonSet S ∧ 133 ≤ S.length := by
  refine ⟨ZimnyCreative.Combinatorics.OEISA398429.N19.vals19,
    ZimnyCreative.Combinatorics.OEISA398429.N19.a398429_n19_nodup, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.mp hv with ⟨⟨val, parts⟩, hmem, rfl⟩
    have hvld := List.all_eq_true.mp ZimnyCreative.Combinatorics.OEISA398429.N19.a398429_n19_all_in_B19 (val, parts) hmem
    simp only [ZimnyCreative.Combinatorics.OEISA398429.N19.validMultinomial19,
      Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.all_eq_true, Nat.ble_eq] at hvld
    rcases hvld with ⟨⟨⟨⟨hsum, hpos⟩, _⟩, hmod⟩, hdiv⟩
    refine ⟨parts, hpos, ?_, ?_⟩
    · rw [← ResultsBridge.n19_sum_eq]
      exact hsum
    · have hmul := ResultsBridge.mul_of_mod_zero_div_eq hmod hdiv
      rw [ResultsBridge.n19_prod_eq, ResultsBridge.n19_map_fact_eq, ResultsBridge.n19_fact_eq] at hmul
      exact hmul
  · intro a ha b hb c hc d hd hab hcd hsum
    exact ZimnyCreative.Combinatorics.OEISA398429.N19.a398429_n19_is_sidon a b c d ha hb hc hd hab hcd hsum
  · rw [ZimnyCreative.Combinatorics.OEISA398429.N19.a398429_n19_length]
    exact Nat.le_refl 133

theorem oeis_a400437_n39_ge_27 :
    ∃ P : List (Nat × Nat), IsTorusNoThreeInLineSet 39 P ∧ 27 ≤ P.length := by
  rcases OEIS_A400437_N39.a400437_n39_27_main with ⟨hlen, hnd, hbnd, hno3⟩
  refine ⟨OEIS_A400437_N39.pts, ⟨hnd, ?_, hno3⟩, by rw [hlen]; exact Nat.le_refl 27⟩
  intro p hp
  have h := List.all_eq_true.mp hbnd p hp
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact h

theorem oeis_a400437_n40_ge_30 :
    ∃ P : List (Nat × Nat), IsTorusNoThreeInLineSet 40 P ∧ 30 ≤ P.length := by
  rcases OEIS_A400437_N40.a400437_n40_30_main with ⟨hlen, hnd, hbnd, hno3⟩
  refine ⟨OEIS_A400437_N40.pts, ⟨hnd, ?_, hno3⟩, by rw [hlen]; exact Nat.le_refl 30⟩
  intro p hp
  have h := List.all_eq_true.mp hbnd p hp
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact h

theorem oeis_a400437_n42_ge_27 :
    ∃ P : List (Nat × Nat), IsTorusNoThreeInLineSet 42 P ∧ 27 ≤ P.length := by
  rcases ZimnyCreative.Combinatorics.OEISA400437.N42.a400437_n42_27_main with ⟨hlen, hnd, hbnd, hno3⟩
  refine ⟨ZimnyCreative.Combinatorics.OEISA400437.N42.pts42, ⟨hnd, ?_, hno3⟩, by rw [hlen]; exact Nat.le_refl 27⟩
  intro p hp
  have h := List.all_eq_true.mp hbnd p hp
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact h
