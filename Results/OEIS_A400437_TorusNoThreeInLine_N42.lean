/-!
# OEIS A400437(42) ≥ 27 — Full End-to-End Prop Theorem (Torus No-Three-In-Line on Z_42 × Z_42)
Pure Lean 4.37.1 kernel verification (zero unproved placeholders, zero untrusted evaluators, zero Mathlib imports, standard axioms only).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace ZimnyCreative.Combinatorics.OEISA400437.N42

def pts42 : List (Nat × Nat) := [(0, 10), (3, 9), (4, 24), (5, 0), (7, 7), (8, 10), (9, 19), (10, 27), (10, 40), (13, 36), (14, 32), (15, 41), (19, 34), (22, 11), (23, 11), (24, 1), (26, 1), (27, 32), (28, 19), (28, 20), (29, 15), (29, 16), (30, 15), (30, 24), (31, 35), (32, 41), (33, 18)]
def canonDirs42 : List (Nat × Nat) := [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 27), (1, 28), (1, 29), (1, 30), (1, 31), (1, 32), (1, 33), (1, 34), (1, 35), (1, 36), (1, 37), (1, 38), (1, 39), (1, 40), (1, 41), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (2, 13), (2, 15), (2, 17), (2, 19), (2, 21), (2, 23), (2, 25), (2, 27), (2, 29), (2, 31), (2, 33), (2, 35), (2, 37), (2, 39), (2, 41), (3, 1), (3, 2), (3, 4), (3, 5), (3, 7), (3, 8), (3, 10), (3, 11), (3, 13), (3, 14), (3, 17), (3, 20), (3, 23), (3, 26), (6, 1), (6, 5), (6, 7), (6, 11), (6, 13), (6, 17), (6, 23), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6), (14, 1), (14, 3), (14, 5), (21, 1), (21, 2)]
def units42 : List Nat := [1, 5, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41]

/-- Exact OEIS A400437 torus line membership on Z_42 × Z_42:
    p lies on {(a + w * t1 mod 42, b + w * t2 mod 42)}. -/
def onTorusLine42 (a b t1 t2 : Nat) (p : Nat × Nat) : Prop :=
  ∃ w : Nat, p.1 = (a + w * t1) % 42 ∧ p.2 = (b + w * t2) % 42

/-- Modular cross-product residue invariant for direction (t1, t2): (x * t2 + (42 - y % 42) * t1) % 42. -/
def lineKey42 (t1 t2 : Nat) (p : Nat × Nat) : Nat :=
  (p.1 * t2 + (42 - p.2 % 42) * t1) % 42

def countEq (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (match Nat.beq x k with | true => 1 | false => 0) + countEq k xs

def noTripleList : List Nat → Bool
  | [] => true
  | k :: rest => Nat.ble (countEq k rest) 1 && noTripleList rest

def dirNoThree42 (t1 t2 : Nat) (ps : List (Nat × Nat)) : Bool :=
  noTripleList (ps.map (lineKey42 t1 t2))

def allDirsNoThree42 : Bool :=
  canonDirs42.all (fun d => dirNoThree42 d.1 d.2 pts42)

def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictlyInc (b :: rest)

def pts42Encoded : List Nat := pts42.map (fun p => p.1 * 42 + p.2)

def unitsValid42 : Bool :=
  units42.all (fun u => Nat.blt u 42 && Nat.beq (Nat.gcd u 42) 1)

def canonDirsValid42 : Bool :=
  canonDirs42.all (fun d => Nat.blt d.1 42 && Nat.blt d.2 42 && Nat.beq (Nat.gcd (Nat.gcd d.1 d.2) 42) 1)

def mergeGo (x : Nat) (xs : List Nat) (rec : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: xs
  | y :: ys =>
    match Nat.ble x y with
    | true => x :: rec (y :: ys)
    | false => y :: mergeGo x xs rec ys

def mergeNat : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeGo x xs (mergeNat xs) ys

def mergePairs : List (List Nat) → List (List Nat)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeNat a b :: mergePairs rest

def mergeAll : Nat → List (List Nat) → List Nat
  | _, [] => []
  | _, [a] => a
  | 0, ls => ls.flatten
  | f + 1, ls => mergeAll f (mergePairs ls)

def bsort (l : List Nat) : List Nat := mergeAll 12 (l.map (fun x => [x]))

def rangeAsc : Nat → List Nat
  | 0 => []
  | k + 1 => rangeAsc k ++ [k]

def myFlatMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ myFlatMap f xs

def myFilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: myFilter p xs else myFilter p xs

def allPrimDirs42Encoded : List Nat :=
  myFlatMap (fun t1 =>
    (myFilter (fun t2 => Nat.beq (Nat.gcd (Nat.gcd t1 t2) 42) 1) (rangeAsc 42)).map (fun t2 => t1 * 42 + t2)) (rangeAsc 42)

def generatedPrimDirs42Sorted : List Nat :=
  bsort (myFlatMap (fun d => units42.map (fun u => ((u * d.1) % 42) * 42 + ((u * d.2) % 42))) canonDirs42)

/-- Direct witness tables mapping each (t1, t2) ∈ Z_42^2 with gcd(t1, t2, 42) = 1
    to (canonDirs42 index, unit u) satisfying (u * d1) % 42 = t1 ∧ (u * d2) % 42 = t2. -/
def dirIdxRow42 : Nat → List Nat
  | 0 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1 => [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42]
  | 2 => [0,43,0,44,0,45,0,46,0,47,0,48,0,49,0,50,0,51,0,52,0,53,0,54,0,55,0,56,0,57,0,58,0,59,0,60,0,61,0,62,0,63]
  | 3 => [0,64,65,0,66,67,0,68,69,0,70,71,0,72,73,0,65,74,0,67,75,0,69,76,0,71,77,0,73,64,0,74,66,0,75,68,0,76,70,0,77,72]
  | 4 => [0,48,0,59,0,49,0,60,0,50,0,61,0,51,0,62,0,52,0,63,0,53,0,43,0,54,0,44,0,55,0,45,0,56,0,46,0,57,0,47,0,58]
  | 5 => [1,18,35,10,27,2,19,36,11,28,3,20,37,12,29,4,21,38,13,30,5,22,39,14,31,6,23,40,15,32,7,24,41,16,33,8,25,42,17,34,9,26]
  | 6 => [0,78,0,0,0,79,0,80,0,0,0,81,0,82,0,0,0,83,0,79,0,0,0,84,0,81,0,0,0,78,0,83,0,0,0,80,0,84,0,0,0,82]
  | 7 => [0,85,86,87,88,89,90,0,86,87,88,89,90,85,0,87,88,89,90,85,86,0,88,89,90,85,86,87,0,89,90,85,86,87,88,0,90,85,86,87,88,89]
  | 8 => [0,61,0,56,0,51,0,46,0,62,0,57,0,52,0,47,0,63,0,58,0,53,0,48,0,43,0,59,0,54,0,49,0,44,0,60,0,55,0,50,0,45]
  | 9 => [0,67,70,0,75,71,0,68,77,0,69,72,0,76,73,0,70,64,0,71,65,0,77,74,0,72,66,0,73,67,0,64,75,0,65,68,0,74,69,0,66,76]
  | 10 => [0,51,0,47,0,43,0,60,0,56,0,52,0,48,0,44,0,61,0,57,0,53,0,49,0,45,0,62,0,58,0,54,0,50,0,46,0,63,0,59,0,55]
  | 11 => [1,24,5,28,9,32,13,36,17,40,21,2,25,6,29,10,33,14,37,18,41,22,3,26,7,30,11,34,15,38,19,42,23,4,27,8,31,12,35,16,39,20]
  | 12 => [0,81,0,0,0,82,0,80,0,0,0,84,0,83,0,0,0,79,0,82,0,0,0,78,0,84,0,0,0,81,0,79,0,0,0,80,0,78,0,0,0,83]
  | 13 => [1,14,27,40,11,24,37,8,21,34,5,18,31,2,15,28,41,12,25,38,9,22,35,6,19,32,3,16,29,42,13,26,39,10,23,36,7,20,33,4,17,30]
  | 14 => [0,91,0,92,0,93,0,0,0,92,0,93,0,91,0,92,0,93,0,91,0,0,0,93,0,91,0,92,0,93,0,91,0,92,0,0,0,91,0,92,0,93]
  | 15 => [0,74,75,0,77,64,0,68,70,0,65,67,0,71,73,0,75,76,0,64,66,0,70,72,0,67,69,0,73,74,0,76,77,0,66,68,0,72,65,0,69,71]
  | 16 => [0,57,0,44,0,52,0,60,0,47,0,55,0,63,0,50,0,58,0,45,0,53,0,61,0,48,0,56,0,43,0,51,0,59,0,46,0,54,0,62,0,49]
  | 17 => [1,6,11,16,21,26,31,36,41,4,9,14,19,24,29,34,39,2,7,12,17,22,27,32,37,42,5,10,15,20,25,30,35,40,3,8,13,18,23,28,33,38]
  | 18 => [0,79,0,0,0,81,0,80,0,0,0,82,0,84,0,0,0,78,0,81,0,0,0,83,0,82,0,0,0,79,0,78,0,0,0,80,0,83,0,0,0,84]
  | 19 => [1,32,21,10,41,30,19,8,39,28,17,6,37,26,15,4,35,24,13,2,33,22,11,42,31,20,9,40,29,18,7,38,27,16,5,36,25,14,3,34,23,12]
  | 20 => [0,52,0,50,0,48,0,46,0,44,0,63,0,61,0,59,0,57,0,55,0,53,0,51,0,49,0,47,0,45,0,43,0,62,0,60,0,58,0,56,0,54]
  | 21 => [0,94,95,0,95,94,0,0,95,0,95,94,0,94,0,0,95,94,0,94,95,0,95,94,0,94,95,0,0,94,0,94,95,0,95,0,0,94,95,0,95,94]
  | 22 => [0,54,0,56,0,58,0,60,0,62,0,43,0,45,0,47,0,49,0,51,0,53,0,55,0,57,0,59,0,61,0,63,0,44,0,46,0,48,0,50,0,52]
  | 23 => [1,12,23,34,3,14,25,36,5,16,27,38,7,18,29,40,9,20,31,42,11,22,33,2,13,24,35,4,15,26,37,6,17,28,39,8,19,30,41,10,21,32]
  | 24 => [0,84,0,0,0,83,0,80,0,0,0,78,0,79,0,0,0,82,0,83,0,0,0,81,0,78,0,0,0,84,0,82,0,0,0,80,0,81,0,0,0,79]
  | 25 => [1,38,33,28,23,18,13,8,3,40,35,30,25,20,15,10,5,42,37,32,27,22,17,12,7,2,39,34,29,24,19,14,9,4,41,36,31,26,21,16,11,6]
  | 26 => [0,49,0,62,0,54,0,46,0,59,0,51,0,43,0,56,0,48,0,61,0,53,0,45,0,58,0,50,0,63,0,55,0,47,0,60,0,52,0,44,0,57]
  | 27 => [0,71,69,0,65,72,0,68,66,0,77,76,0,74,73,0,69,67,0,72,70,0,66,64,0,76,75,0,73,71,0,67,65,0,70,68,0,64,77,0,75,74]
  | 28 => [0,93,0,92,0,91,0,0,0,92,0,91,0,93,0,92,0,91,0,93,0,0,0,91,0,93,0,92,0,91,0,93,0,92,0,0,0,93,0,92,0,91]
  | 29 => [1,30,17,4,33,20,7,36,23,10,39,26,13,42,29,16,3,32,19,6,35,22,9,38,25,12,41,28,15,2,31,18,5,34,21,8,37,24,11,40,27,14]
  | 30 => [0,83,0,0,0,78,0,80,0,0,0,79,0,81,0,0,0,84,0,78,0,0,0,82,0,79,0,0,0,83,0,84,0,0,0,80,0,82,0,0,0,81]
  | 31 => [1,20,39,16,35,12,31,8,27,4,23,42,19,38,15,34,11,30,7,26,3,22,41,18,37,14,33,10,29,6,25,2,21,40,17,36,13,32,9,28,5,24]
  | 32 => [0,55,0,59,0,63,0,46,0,50,0,54,0,58,0,62,0,45,0,49,0,53,0,57,0,61,0,44,0,48,0,52,0,56,0,60,0,43,0,47,0,51]
  | 33 => [0,76,66,0,69,74,0,68,65,0,75,64,0,67,73,0,66,72,0,74,77,0,65,71,0,64,70,0,73,76,0,72,69,0,77,68,0,71,75,0,70,67]
  | 34 => [0,45,0,50,0,55,0,60,0,44,0,49,0,54,0,59,0,43,0,48,0,53,0,58,0,63,0,47,0,52,0,57,0,62,0,46,0,51,0,56,0,61]
  | 35 => [0,89,88,87,86,85,90,0,88,87,86,85,90,89,0,87,86,85,90,89,88,0,86,85,90,89,88,87,0,85,90,89,88,87,86,0,90,89,88,87,86,85]
  | 36 => [0,82,0,0,0,84,0,80,0,0,0,83,0,78,0,0,0,81,0,84,0,0,0,79,0,83,0,0,0,82,0,81,0,0,0,80,0,79,0,0,0,78]
  | 37 => [1,26,9,34,17,42,25,8,33,16,41,24,7,32,15,40,23,6,31,14,39,22,5,30,13,38,21,4,29,12,37,20,3,28,11,36,19,2,27,10,35,18]
  | 38 => [0,58,0,47,0,57,0,46,0,56,0,45,0,55,0,44,0,54,0,43,0,53,0,63,0,52,0,62,0,51,0,61,0,50,0,60,0,49,0,59,0,48]
  | 39 => [0,72,77,0,70,76,0,68,75,0,66,74,0,64,73,0,77,71,0,76,69,0,75,67,0,74,65,0,73,72,0,71,70,0,69,68,0,67,66,0,65,64]
  | 40 => [0,63,0,62,0,61,0,60,0,59,0,58,0,57,0,56,0,55,0,54,0,53,0,52,0,51,0,50,0,49,0,48,0,47,0,46,0,45,0,44,0,43]
  | 41 => [1,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2]
  | _ => []

def unitRow42 : Nat → List Nat
  | 0 => [0,1,0,0,0,5,0,0,0,0,0,11,0,13,0,0,0,17,0,19,0,0,0,23,0,25,0,0,0,29,0,31,0,0,0,0,0,37,0,0,0,41]
  | 1 => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 2 => [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]
  | 3 => [0,1,1,0,1,1,0,1,1,0,1,1,0,1,1,0,29,1,0,29,1,0,29,1,0,29,1,0,29,29,0,29,29,0,29,29,0,29,29,0,29,29]
  | 4 => [0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23,0,23]
  | 5 => [5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5]
  | 6 => [0,1,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,29,0,0,0,1,0,29,0,0,0,29,0,29,0,0,0,29,0,29,0,0,0,29]
  | 7 => [0,1,1,1,1,1,1,0,25,31,13,19,37,13,0,19,25,37,31,19,31,0,37,13,25,25,13,37,0,31,19,31,37,25,19,0,13,37,19,13,31,25]
  | 8 => [0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25,0,25]
  | 9 => [0,17,17,0,17,31,0,31,31,0,17,17,0,17,31,0,31,17,0,17,31,0,17,31,0,31,17,0,17,31,0,31,31,0,17,17,0,17,31,0,31,31]
  | 10 => [0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5,0,5]
  | 11 => [11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]
  | 12 => [0,23,0,0,0,23,0,37,0,0,0,37,0,23,0,0,0,37,0,37,0,0,0,23,0,23,0,0,0,37,0,23,0,0,0,23,0,37,0,0,0,37]
  | 13 => [13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13]
  | 14 => [0,1,0,1,0,1,0,0,0,31,0,19,0,13,0,19,0,37,0,19,0,0,0,13,0,25,0,37,0,31,0,31,0,25,0,0,0,37,0,13,0,25]
  | 15 => [0,5,19,0,5,5,0,19,5,0,5,19,0,5,19,0,5,19,0,19,5,0,19,5,0,5,19,0,5,19,0,5,19,0,19,5,0,19,19,0,5,19]
  | 16 => [0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29,0,29]
  | 17 => [17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17]
  | 18 => [0,17,0,0,0,31,0,31,0,0,0,17,0,17,0,0,0,17,0,17,0,0,0,31,0,31,0,0,0,31,0,31,0,0,0,17,0,17,0,0,0,31]
  | 19 => [19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19]
  | 20 => [0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31,0,31]
  | 21 => [0,1,1,0,23,5,0,0,25,0,5,11,0,13,0,0,29,17,0,19,31,0,11,23,0,25,13,0,0,29,0,31,37,0,17,0,0,37,19,0,41,41]
  | 22 => [0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11,0,11]
  | 23 => [23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23]
  | 24 => [0,11,0,0,0,25,0,25,0,0,0,11,0,11,0,0,0,11,0,11,0,0,0,25,0,25,0,0,0,25,0,25,0,0,0,11,0,11,0,0,0,25]
  | 25 => [25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25]
  | 26 => [0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13,0,13]
  | 27 => [0,23,37,0,23,23,0,37,23,0,23,37,0,23,37,0,23,37,0,37,23,0,37,23,0,23,37,0,23,37,0,23,37,0,37,23,0,37,37,0,23,37]
  | 28 => [0,17,0,29,0,5,0,0,0,17,0,11,0,11,0,5,0,17,0,29,0,0,0,23,0,5,0,23,0,29,0,23,0,11,0,0,0,41,0,41,0,41]
  | 29 => [29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29]
  | 30 => [0,5,0,0,0,5,0,19,0,0,0,19,0,5,0,0,0,19,0,19,0,0,0,5,0,5,0,0,0,19,0,5,0,0,0,5,0,19,0,0,0,19]
  | 31 => [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31]
  | 32 => [0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37,0,37]
  | 33 => [0,11,11,0,11,25,0,25,25,0,11,11,0,11,25,0,25,11,0,11,25,0,11,25,0,25,11,0,11,25,0,25,25,0,11,11,0,11,25,0,25,25]
  | 34 => [0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17,0,17]
  | 35 => [0,17,11,29,23,5,29,0,23,17,5,11,23,11,0,5,29,17,17,29,5,0,11,23,11,5,17,23,0,29,5,23,29,11,17,0,41,41,41,41,41,41]
  | 36 => [0,13,0,0,0,13,0,13,0,0,0,13,0,13,0,0,0,13,0,41,0,0,0,13,0,41,0,0,0,41,0,41,0,0,0,41,0,41,0,0,0,41]
  | 37 => [37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37]
  | 38 => [0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19]
  | 39 => [0,13,13,0,13,13,0,13,13,0,13,13,0,13,13,0,41,13,0,41,13,0,41,13,0,41,13,0,41,41,0,41,41,0,41,41,0,41,41,0,41,41]
  | 40 => [0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41,0,41]
  | 41 => [41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41,41]
  | _ => []

def isCoprime42 (t1 t2 : Nat) : Bool :=
  !((Nat.beq (t1 % 2) 0 && Nat.beq (t2 % 2) 0) ||
    (Nat.beq (t1 % 3) 0 && Nat.beq (t2 % 3) 0) ||
    (Nat.beq (t1 % 7) 0 && Nat.beq (t2 % 7) 0))

theorem isCoprime42_of_gcd_one (t1 t2 : Nat)
    (hg : Nat.gcd (Nat.gcd t1 t2) 42 = 1) : isCoprime42 t1 t2 = true := by
  unfold isCoprime42
  by_cases h2 : t1 % 2 = 0 ∧ t2 % 2 = 0
  · have hd : 2 ∣ Nat.gcd (Nat.gcd t1 t2) 42 :=
      Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2.1) (Nat.dvd_of_mod_eq_zero h2.2)) (by decide)
    rw [hg] at hd; omega
  · by_cases h3 : t1 % 3 = 0 ∧ t2 % 3 = 0
    · have hd : 3 ∣ Nat.gcd (Nat.gcd t1 t2) 42 :=
        Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3.1) (Nat.dvd_of_mod_eq_zero h3.2)) (by decide)
      rw [hg] at hd; omega
    · by_cases h7 : t1 % 7 = 0 ∧ t2 % 7 = 0
      · have hd : 7 ∣ Nat.gcd (Nat.gcd t1 t2) 42 :=
          Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h7.1) (Nat.dvd_of_mod_eq_zero h7.2)) (by decide)
        rw [hg] at hd; omega
      · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · by_cases ha : t1 % 2 = 0
          · right; exact beq_false_of_ne (fun hb => h2 ⟨ha, hb⟩)
          · left; exact beq_false_of_ne ha
        · by_cases ha : t1 % 3 = 0
          · right; exact beq_false_of_ne (fun hb => h3 ⟨ha, hb⟩)
          · left; exact beq_false_of_ne ha
        · by_cases ha : t1 % 7 = 0
          · right; exact beq_false_of_ne (fun hb => h7 ⟨ha, hb⟩)
          · left; exact beq_false_of_ne ha

def isUnit42 (u : Nat) : Bool :=
  Nat.blt u 42 && !(Nat.beq (u % 2) 0) && !(Nat.beq (u % 3) 0) && !(Nat.beq (u % 7) 0)

def checkDirPair42 (t1 t2 : Nat) : Bool :=
  if isCoprime42 t1 t2 then
    let di := (dirIdxRow42 t1).getD t2 999
    let u := (unitRow42 t1).getD t2 0
    let d := canonDirs42.getD di (0, 0)
    Nat.blt di 96 &&
    isUnit42 u &&
    Nat.beq ((u * d.1) % 42) t1 &&
    Nat.beq ((u * d.2) % 42) t2
  else
    true

def checkDirRow42 (t1 : Nat) : Bool :=
  (List.range 42).all (fun t2 => checkDirPair42 t1 t2)

theorem row42_00_covered : checkDirRow42 0 = true := rfl
theorem row42_01_covered : checkDirRow42 1 = true := rfl
theorem row42_02_covered : checkDirRow42 2 = true := rfl
theorem row42_03_covered : checkDirRow42 3 = true := rfl
theorem row42_04_covered : checkDirRow42 4 = true := rfl
theorem row42_05_covered : checkDirRow42 5 = true := rfl
theorem row42_06_covered : checkDirRow42 6 = true := rfl
theorem row42_07_covered : checkDirRow42 7 = true := rfl
theorem row42_08_covered : checkDirRow42 8 = true := rfl
theorem row42_09_covered : checkDirRow42 9 = true := rfl
theorem row42_10_covered : checkDirRow42 10 = true := rfl
theorem row42_11_covered : checkDirRow42 11 = true := rfl
theorem row42_12_covered : checkDirRow42 12 = true := rfl
theorem row42_13_covered : checkDirRow42 13 = true := rfl
theorem row42_14_covered : checkDirRow42 14 = true := rfl
theorem row42_15_covered : checkDirRow42 15 = true := rfl
theorem row42_16_covered : checkDirRow42 16 = true := rfl
theorem row42_17_covered : checkDirRow42 17 = true := rfl
theorem row42_18_covered : checkDirRow42 18 = true := rfl
theorem row42_19_covered : checkDirRow42 19 = true := rfl
theorem row42_20_covered : checkDirRow42 20 = true := rfl
theorem row42_21_covered : checkDirRow42 21 = true := rfl
theorem row42_22_covered : checkDirRow42 22 = true := rfl
theorem row42_23_covered : checkDirRow42 23 = true := rfl
theorem row42_24_covered : checkDirRow42 24 = true := rfl
theorem row42_25_covered : checkDirRow42 25 = true := rfl
theorem row42_26_covered : checkDirRow42 26 = true := rfl
theorem row42_27_covered : checkDirRow42 27 = true := rfl
theorem row42_28_covered : checkDirRow42 28 = true := rfl
theorem row42_29_covered : checkDirRow42 29 = true := rfl
theorem row42_30_covered : checkDirRow42 30 = true := rfl
theorem row42_31_covered : checkDirRow42 31 = true := rfl
theorem row42_32_covered : checkDirRow42 32 = true := rfl
theorem row42_33_covered : checkDirRow42 33 = true := rfl
theorem row42_34_covered : checkDirRow42 34 = true := rfl
theorem row42_35_covered : checkDirRow42 35 = true := rfl
theorem row42_36_covered : checkDirRow42 36 = true := rfl
theorem row42_37_covered : checkDirRow42 37 = true := rfl
theorem row42_38_covered : checkDirRow42 38 = true := rfl
theorem row42_39_covered : checkDirRow42 39 = true := rfl
theorem row42_40_covered : checkDirRow42 40 = true := rfl
theorem row42_41_covered : checkDirRow42 41 = true := rfl

theorem all_rows42_covered (t1 : Nat) (h : t1 < 42) : checkDirRow42 t1 = true := by
  match t1 with
  | 0 => exact row42_00_covered
  | 1 => exact row42_01_covered
  | 2 => exact row42_02_covered
  | 3 => exact row42_03_covered
  | 4 => exact row42_04_covered
  | 5 => exact row42_05_covered
  | 6 => exact row42_06_covered
  | 7 => exact row42_07_covered
  | 8 => exact row42_08_covered
  | 9 => exact row42_09_covered
  | 10 => exact row42_10_covered
  | 11 => exact row42_11_covered
  | 12 => exact row42_12_covered
  | 13 => exact row42_13_covered
  | 14 => exact row42_14_covered
  | 15 => exact row42_15_covered
  | 16 => exact row42_16_covered
  | 17 => exact row42_17_covered
  | 18 => exact row42_18_covered
  | 19 => exact row42_19_covered
  | 20 => exact row42_20_covered
  | 21 => exact row42_21_covered
  | 22 => exact row42_22_covered
  | 23 => exact row42_23_covered
  | 24 => exact row42_24_covered
  | 25 => exact row42_25_covered
  | 26 => exact row42_26_covered
  | 27 => exact row42_27_covered
  | 28 => exact row42_28_covered
  | 29 => exact row42_29_covered
  | 30 => exact row42_30_covered
  | 31 => exact row42_31_covered
  | 32 => exact row42_32_covered
  | 33 => exact row42_33_covered
  | 34 => exact row42_34_covered
  | 35 => exact row42_35_covered
  | 36 => exact row42_36_covered
  | 37 => exact row42_37_covered
  | 38 => exact row42_38_covered
  | 39 => exact row42_39_covered
  | 40 => exact row42_40_covered
  | 41 => exact row42_41_covered
  | _ + 42 => omega

theorem list_all_mem {α : Type} (p : α → Bool) :
    ∀ l : List α, l.all p = true → ∀ x ∈ l, p x = true
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact h.1
    · exact list_all_mem p as h.2 x hxs

theorem checkDirPair42_true (t1 t2 : Nat) (h1 : t1 < 42) (h2 : t2 < 42) :
    checkDirPair42 t1 t2 = true := by
  have hr := all_rows42_covered t1 h1
  unfold checkDirRow42 at hr
  have hm : t2 ∈ List.range 42 := List.mem_range.mpr h2
  exact list_all_mem (fun k => checkDirPair42 t1 k) (List.range 42) hr t2 hm

theorem getD_mem {α : Type} [Inhabited α] :
    ∀ (l : List α) (i : Nat), i < l.length → l.getD i default ∈ l
  | [], i, h => by simp at h
  | _ :: _, 0, _ => by simp [List.getD]
  | a :: as, i + 1, h => by
    simp only [List.length_cons] at h
    have ih := getD_mem as i (by omega)
    simpa [List.getD] using List.mem_cons_of_mem a ih

theorem gcd3_mod_42_eq (t1 t2 : Nat) :
    Nat.gcd (Nat.gcd (t1 % 42) (t2 % 42)) 42 = Nat.gcd (Nat.gcd t1 t2) 42 := by
  have helper : ∀ (x y : Nat), Nat.gcd (Nat.gcd (x % 42) y) 42 = Nat.gcd (Nat.gcd x y) 42 := by
    intro x y
    let gL := Nat.gcd (Nat.gcd (x % 42) y) 42
    let gR := Nat.gcd (Nat.gcd x y) 42
    have hd : ∀ (k : Nat), (k ∣ x % 42 ∧ k ∣ y ∧ k ∣ 42) ↔ (k ∣ x ∧ k ∣ y ∧ k ∣ 42) := by
      intro k
      have hdiv : 42 * (x / 42) + x % 42 = x := Nat.div_add_mod x 42
      constructor
      · rintro ⟨hx, hy, h42⟩
        refine ⟨?_, hy, h42⟩
        rw [← hdiv]
        exact Nat.dvd_add (Nat.dvd_trans h42 (Nat.dvd_mul_right 42 (x / 42))) hx
      · rintro ⟨hx, hy, h42⟩
        refine ⟨?_, hy, h42⟩
        rw [← hdiv] at hx
        exact (Nat.dvd_add_right (Nat.dvd_trans h42 (Nat.dvd_mul_right 42 (x / 42)))).mp hx
    apply Nat.dvd_antisymm
    · have h1 : gL ∣ x % 42 := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have h2 : gL ∣ y := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h3 : gL ∣ 42 := Nat.gcd_dvd_right _ _
      rcases (hd gL).mp ⟨h1, h2, h3⟩ with ⟨hx, hy, h42⟩
      exact Nat.dvd_gcd (Nat.dvd_gcd hx hy) h42
    · have h1 : gR ∣ x := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have h2 : gR ∣ y := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h3 : gR ∣ 42 := Nat.gcd_dvd_right _ _
      rcases (hd gR).mpr ⟨h1, h2, h3⟩ with ⟨hx, hy, h42⟩
      exact Nat.dvd_gcd (Nat.dvd_gcd hx hy) h42
  rw [helper t1 (t2 % 42), Nat.gcd_comm t1 (t2 % 42), helper t2 t1, Nat.gcd_comm t2 t1]

theorem a400437_n42_canonDirs_length : canonDirs42.length = 96 := rfl

/-- Exhaustiveness theorem: every direction (t1, t2) with gcd(t1, t2, 42) = 1
    is a unit multiple mod 42 of one of the 96 canonical directions in `canonDirs42`. -/
theorem canonDirs42_exhaustive (t1 t2 : Nat)
    (hg : Nat.gcd (Nat.gcd t1 t2) 42 = 1) :
    ∃ d ∈ canonDirs42, ∃ u : Nat, u < 42 ∧
      (u * d.1) % 42 = t1 % 42 ∧ (u * d.2) % 42 = t2 % 42 := by
  have hm1 : t1 % 42 < 42 := Nat.mod_lt _ (by omega)
  have hm2 : t2 % 42 < 42 := Nat.mod_lt _ (by omega)
  have hgm : Nat.gcd (Nat.gcd (t1 % 42) (t2 % 42)) 42 = 1 := by
    rw [gcd3_mod_42_eq, hg]
  have hcp : isCoprime42 (t1 % 42) (t2 % 42) = true := isCoprime42_of_gcd_one _ _ hgm
  have hc := checkDirPair42_true (t1 % 42) (t2 % 42) hm1 hm2
  unfold checkDirPair42 at hc
  simp only [hcp, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, isUnit42] at hc
  rcases hc with ⟨⟨⟨hdi, ⟨⟨⟨hu_lt, _⟩, _⟩, _⟩⟩, hd1⟩, hd2⟩
  refine ⟨canonDirs42.getD ((dirIdxRow42 (t1 % 42)).getD (t2 % 42) 999) (0, 0), ?_, ?_⟩
  · exact getD_mem canonDirs42 ((dirIdxRow42 (t1 % 42)).getD (t2 % 42) 999)
      (by rw [a400437_n42_canonDirs_length]; exact hdi)
  · exact ⟨(unitRow42 (t1 % 42)).getD (t2 % 42) 0, hu_lt, hd1, hd2⟩

/-- Line reduction lemma: scaling a direction by a unit keeps all points on the canonical line. -/
theorem onTorusLine42_of_unit_mul (a b t1 t2 d1 d2 u : Nat)
    (hu1 : (u * d1) % 42 = t1 % 42)
    (hu2 : (u * d2) % 42 = t2 % 42)
    (p : Nat × Nat) (hp : onTorusLine42 a b t1 t2 p) :
    onTorusLine42 a b d1 d2 p := by
  rcases hp with ⟨w, hx, hy⟩
  refine ⟨w * u, ?_, ?_⟩
  · rw [hx, Nat.mul_assoc]
    rw [Nat.add_mod, Nat.mul_mod, ← hu1, ← Nat.mul_mod, ← Nat.add_mod]
  · rw [hy, Nat.mul_assoc]
    rw [Nat.add_mod, Nat.mul_mod, ← hu2, ← Nat.mul_mod, ← Nat.add_mod]

theorem a400437_n42_int_key_eq_of_onTorusLine (a b t1 t2 : Nat) (p : Nat × Nat)
    (hp : onTorusLine42 a b t1 t2 p) :
    ((p.1 : Int) * (t2 : Int) - (p.2 : Int) * (t1 : Int)) % (42 : Int) =
    ((a : Int) * (t2 : Int) - (b : Int) * (t1 : Int)) % (42 : Int) := by
  rcases hp with ⟨w, hx, hy⟩
  rw [hx, hy]
  have hsub : ((a + w * t1 : Nat) : Int) * (t2 : Int) - ((b + w * t2 : Nat) : Int) * (t1 : Int) =
      (a : Int) * (t2 : Int) - (b : Int) * (t1 : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul, Int.add_mul]
    have hcomm : (w : Int) * (t1 : Int) * (t2 : Int) = (w : Int) * (t2 : Int) * (t1 : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (t1 : Int) (t2 : Int), ← Int.mul_assoc]
    omega
  rw [← hsub]
  rw [Int.sub_emod, Int.sub_emod (((a + w * t1 : Nat) : Int) * (t2 : Int))]
  rw [Int.mul_emod, Int.mul_emod (((b + w * t2) % 42 : Nat) : Int)]
  rw [Int.mul_emod ((a + w * t1 : Nat) : Int), Int.mul_emod ((b + w * t2 : Nat) : Int)]
  have h1 : (((a + w * t1) % 42 : Nat) : Int) % (42 : Int) = ((a + w * t1 : Nat) : Int) % (42 : Int) := by omega
  have h2 : (((b + w * t2) % 42 : Nat) : Int) % (42 : Int) = ((b + w * t2 : Nat) : Int) % (42 : Int) := by omega
  rw [h1, h2]

theorem lineKey42_eq_of_onTorusLine42 (a b t1 t2 : Nat) (p : Nat × Nat)
    (hp : onTorusLine42 a b t1 t2 p) :
    lineKey42 t1 t2 p = lineKey42 t1 t2 (a, b) := by
  have hint := a400437_n42_int_key_eq_of_onTorusLine a b t1 t2 p hp
  unfold lineKey42
  have hmod : ∀ (x y : Nat),
      (((x * t2 + (42 - y % 42) * t1) % 42 : Nat) : Int) =
      ((x : Int) * (t2 : Int) - (y : Int) * (t1 : Int)) % (42 : Int) := by
    intro x y
    have hy : (y : Int) = ((y / 42 : Nat) : Int) * 42 + ((y % 42 : Nat) : Int) := by omega
    have hr : (y % 42 : Nat) < 42 := Nat.mod_lt _ (by omega)
    have h42 : ((42 - y % 42 : Nat) : Int) = 42 - ((y % 42 : Nat) : Int) := by omega
    have hrew : ((x * t2 + (42 - y % 42) * t1 : Nat) : Int) =
        ((x : Int) * (t2 : Int) - (y : Int) * (t1 : Int)) +
        42 * (((y / 42 : Nat) : Int) + 1) * (t1 : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, h42]
      rw [hy]
      rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_one, Int.add_mul]
      have hcomm : (42 : Int) * ((y / 42 : Nat) : Int) * (t1 : Int) =
                   ((y / 42 : Nat) : Int) * 42 * (t1 : Int) := by
        rw [Int.mul_comm (42 : Int)]
      omega
    have hstep : (((x * t2 + (42 - y % 42) * t1) % 42 : Nat) : Int) =
        ((x * t2 + (42 - y % 42) * t1 : Nat) : Int) % (42 : Int) :=
      Int.natCast_emod _ _
    rw [hstep, hrew]
    rw [Int.mul_assoc (42 : Int), Int.add_mul_emod_self_left]
  have hl := hmod p.1 p.2
  have hr := hmod a b
  have heq : (((p.1 * t2 + (42 - p.2 % 42) * t1) % 42 : Nat) : Int) =
             (((a * t2 + (42 - b % 42) * t1) % 42 : Nat) : Int) := by
    rw [hl, hr, hint]
  exact Int.ofNat.inj heq

theorem countEq_ge_one_of_mem {k : Nat} : ∀ {l : List Nat}, k ∈ l → 1 ≤ countEq k l
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [countEq]
    rcases List.mem_cons.mp h with rfl | hxs
    · simp [Nat.beq_refl]
    · have ih := countEq_ge_one_of_mem hxs
      cases Nat.beq x k <;> omega

theorem countEq_ge_two_of_two_distinct {α : Type} (f : α → Nat) (k : Nat) :
    ∀ {l : List α} {p q : α}, p ∈ l → q ∈ l → p ≠ q → f p = k → f q = k →
      2 ≤ countEq k (l.map f)
  | [], _, _, hp, _, _, _, _ => nomatch hp
  | a :: as, p, q, hp, hq, hne, hfp, hfq => by
    simp only [List.map_cons, countEq]
    rcases List.mem_cons.mp hp with rfl | hps
    · rcases List.mem_cons.mp hq with rfl | hqs
      · exact absurd rfl hne
      · have h1 : 1 ≤ countEq k (as.map f) :=
          countEq_ge_one_of_mem (hfq ▸ List.mem_map_of_mem hqs)
        rw [hfp]; simp [Nat.beq_refl]; omega
    · rcases List.mem_cons.mp hq with rfl | hqs
      · have h1 : 1 ≤ countEq k (as.map f) :=
          countEq_ge_one_of_mem (hfp ▸ List.mem_map_of_mem hps)
        rw [hfq]; simp [Nat.beq_refl]; omega
      · have ih := countEq_ge_two_of_two_distinct f k hps hqs hne hfp hfq
        cases Nat.beq (f a) k <;> omega

theorem no_three_same_key_of_noTripleList {α : Type} (f : α → Nat) :
    ∀ {l : List α}, noTripleList (l.map f) = true →
      ∀ p1 ∈ l, ∀ p2 ∈ l, ∀ p3 ∈ l,
        p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
        ¬ (f p1 = f p2 ∧ f p1 = f p3)
  | [], _, _, hp1, _, _, _, _, _, _, _, _ => nomatch hp1
  | _ :: as, h, p1, hp1, p2, hp2, p3, hp3, h12, h13, h23, ⟨e12, e13⟩ => by
    simp only [List.map_cons, noTripleList, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with ⟨hcnt, hrest⟩
    rcases List.mem_cons.mp hp1 with rfl | hs1
    · rcases List.mem_cons.mp hp2 with rfl | hs2
      · exact h12 rfl
      · rcases List.mem_cons.mp hp3 with rfl | hs3
        · exact h13 rfl
        · have hge := countEq_ge_two_of_two_distinct f (f p1) hs2 hs3 h23 e12.symm e13.symm
          omega
    · rcases List.mem_cons.mp hp2 with rfl | hs2
      · rcases List.mem_cons.mp hp3 with rfl | hs3
        · exact h23 rfl
        · have hge := countEq_ge_two_of_two_distinct f (f p2) hs1 hs3 h13 e12 (e13.symm.trans e12)
          omega
      · rcases List.mem_cons.mp hp3 with rfl | hs3
        · have hge := countEq_ge_two_of_two_distinct f (f p3) hs1 hs2 h12 e13 (e12.symm.trans e13)
          omega
        · exact no_three_same_key_of_noTripleList f hrest p1 hs1 p2 hs2 p3 hs3 h12 h13 h23 ⟨e12, e13⟩

theorem pairwise_lt_of_isStrictlyInc : ∀ l, isStrictlyInc l = true → List.Pairwise (· < ·) l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictlyInc, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := pairwise_lt_of_isStrictlyInc (b :: rest) h.2
    refine List.Pairwise.cons ?_ ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hzr)

theorem nodup_of_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).Nodup → l.Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, nodup_of_map f as h.2⟩
    intro ha
    exact h.1 (List.mem_map_of_mem ha)

theorem a400437_n42_length : pts42.length = 27 := rfl
theorem a400437_n42_in_bounds : pts42.all (fun p => Nat.blt p.1 42 && Nat.blt p.2 42) = true := rfl
theorem a400437_n42_encoded_strictly_inc : isStrictlyInc pts42Encoded = true := rfl

theorem a400437_n42_nodup : pts42.Nodup := by
  have h1 : (pts42.map (fun p : Nat × Nat => p.1 * 42 + p.2)).Nodup :=
    (pairwise_lt_of_isStrictlyInc pts42Encoded a400437_n42_encoded_strictly_inc).imp (fun hab => Nat.ne_of_lt hab)
  exact nodup_of_map (fun p : Nat × Nat => p.1 * 42 + p.2) pts42 h1

theorem a400437_n42_units_valid : unitsValid42 = true := rfl
theorem a400437_n42_canonDirs_valid : canonDirsValid42 = true := rfl
theorem a400437_n42_allDirsNoThree : allDirsNoThree42 = true := rfl
theorem a400437_n42_generated_equals_allPrimDirs : generatedPrimDirs42Sorted = allPrimDirs42Encoded := rfl
theorem a400437_n42_allPrimDirs_length : allPrimDirs42Encoded.length = 1152 := rfl

/-- END-TO-END PROP THEOREM for OEIS A400437 (n = 42, 27 points):
    For EVERY torus line with gcd(t1, t2, 42) = 1, no 3 distinct points of `pts42` lie on it. -/
theorem a400437_n42_27_no_three_in_line :
    ∀ (a b t1 t2 : Nat), Nat.gcd (Nat.gcd t1 t2) 42 = 1 →
    ∀ p1 ∈ pts42, ∀ p2 ∈ pts42, ∀ p3 ∈ pts42,
      p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      ¬ (onTorusLine42 a b t1 t2 p1 ∧ onTorusLine42 a b t1 t2 p2 ∧ onTorusLine42 a b t1 t2 p3) := by
  intro a b t1 t2 hg p1 hp1 p2 hp2 p3 hp3 h12 h13 h23 ⟨hl1, hl2, hl3⟩
  rcases canonDirs42_exhaustive t1 t2 hg with ⟨d, hd_mem, u, _, hu1, hu2⟩
  have hc1 := onTorusLine42_of_unit_mul a b t1 t2 d.1 d.2 u hu1 hu2 p1 hl1
  have hc2 := onTorusLine42_of_unit_mul a b t1 t2 d.1 d.2 u hu1 hu2 p2 hl2
  have hc3 := onTorusLine42_of_unit_mul a b t1 t2 d.1 d.2 u hu1 hu2 p3 hl3
  have hk1 := lineKey42_eq_of_onTorusLine42 a b d.1 d.2 p1 hc1
  have hk2 := lineKey42_eq_of_onTorusLine42 a b d.1 d.2 p2 hc2
  have hk3 := lineKey42_eq_of_onTorusLine42 a b d.1 d.2 p3 hc3
  have hdir : dirNoThree42 d.1 d.2 pts42 = true := by
    have hall := a400437_n42_allDirsNoThree
    unfold allDirsNoThree42 at hall
    exact List.all_eq_true.mp hall d hd_mem
  unfold dirNoThree42 at hdir
  exact no_three_same_key_of_noTripleList (lineKey42 d.1 d.2) hdir
    p1 hp1 p2 hp2 p3 hp3 h12 h13 h23 ⟨hk1.trans hk2.symm, hk1.trans hk3.symm⟩

theorem a400437_n42_27_main :
    pts42.length = 27 ∧
    pts42.Nodup ∧
    pts42.all (fun p => Nat.blt p.1 42 && Nat.blt p.2 42) = true ∧
    (∀ (a b t1 t2 : Nat), Nat.gcd (Nat.gcd t1 t2) 42 = 1 →
      ∀ p1 ∈ pts42, ∀ p2 ∈ pts42, ∀ p3 ∈ pts42,
        p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
        ¬ (onTorusLine42 a b t1 t2 p1 ∧ onTorusLine42 a b t1 t2 p2 ∧ onTorusLine42 a b t1 t2 p3)) :=
  ⟨a400437_n42_length, a400437_n42_nodup, a400437_n42_in_bounds, a400437_n42_27_no_three_in_line⟩

end ZimnyCreative.Combinatorics.OEISA400437.N42
