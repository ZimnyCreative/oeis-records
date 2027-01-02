/-
  Challenge.lean — Target theorem statements for six constructive OEIS lower bounds.
  Targets for comparison against `Results.All` using the external comparator
  configuration. The target proofs are intentionally stubbed.
-/

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- `v` belongs to the set `B(n)` of distinct multinomial coefficients of `n`:
    `v = n! / (k_1! * ... * k_r!)` for some positive integer partition `k_1 + ... + k_r = n`. -/
def IsMultinomialCoeff (n v : Nat) : Prop :=
  ∃ parts : List Nat,
    (∀ k ∈ parts, 1 ≤ k) ∧
    parts.foldr (· + ·) 0 = n ∧
    v * (parts.map fact).foldr (· * ·) 1 = fact n

/-- `S` is a Sidon set of natural numbers: all unordered pairwise sums `a + b` (`a ≤ b`) are distinct. -/
def IsSidonSet (S : List Nat) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d

/-- Point `p` lies on the discrete torus line `{(a + w * t1 mod n, b + w * t2 mod n) : w ∈ Nat}` on `Z_n × Z_n`. -/
def OnTorusLine (n a b t1 t2 : Nat) (p : Nat × Nat) : Prop :=
  ∃ w : Nat, p.1 = (a + w * t1) % n ∧ p.2 = (b + w * t2) % n

/-- `P` is a subset of `Z_n × Z_n` containing no three distinct collinear points on any primitive torus line
    (every direction `(t1, t2)` with `gcd(gcd(t1, t2), n) = 1`). -/
def IsTorusNoThreeInLineSet (n : Nat) (P : List (Nat × Nat)) : Prop :=
  P.Nodup ∧
  (∀ p ∈ P, p.1 < n ∧ p.2 < n) ∧
  (∀ a b t1 t2 : Nat, Nat.gcd (Nat.gcd t1 t2) n = 1 →
    ∀ p1 ∈ P, ∀ p2 ∈ P, ∀ p3 ∈ P,
      p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      ¬ (OnTorusLine n a b t1 t2 p1 ∧ OnTorusLine n a b t1 t2 p2 ∧ OnTorusLine n a b t1 t2 p3))

theorem oeis_a398429_n17_ge_96 :
    ∃ S : List Nat, S.Nodup ∧ (∀ v ∈ S, IsMultinomialCoeff 17 v) ∧ IsSidonSet S ∧ 96 ≤ S.length := by
  sorry

theorem oeis_a398429_n18_ge_119 :
    ∃ S : List Nat, S.Nodup ∧ (∀ v ∈ S, IsMultinomialCoeff 18 v) ∧ IsSidonSet S ∧ 119 ≤ S.length := by
  sorry

theorem oeis_a398429_n19_ge_133 :
    ∃ S : List Nat, S.Nodup ∧ (∀ v ∈ S, IsMultinomialCoeff 19 v) ∧ IsSidonSet S ∧ 133 ≤ S.length := by
  sorry

theorem oeis_a400437_n39_ge_27 :
    ∃ P : List (Nat × Nat), IsTorusNoThreeInLineSet 39 P ∧ 27 ≤ P.length := by
  sorry

theorem oeis_a400437_n40_ge_30 :
    ∃ P : List (Nat × Nat), IsTorusNoThreeInLineSet 40 P ∧ 30 ≤ P.length := by
  sorry

theorem oeis_a400437_n42_ge_27 :
    ∃ P : List (Nat × Nat), IsTorusNoThreeInLineSet 42 P ∧ 27 ≤ P.length := by
  sorry
