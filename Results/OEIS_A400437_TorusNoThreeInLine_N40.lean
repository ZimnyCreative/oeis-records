/-
  Lean 4.37.1 proof source for OEIS A400437 (n = 40, 30 points).
  This is three above the OEIS-listed lower bound of 27 checked on 2027-01-02.
  See README for reproduction and verification status.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

-- ============================================================================
-- OEIS A400437 (n = 40, 30 points) — Full End-to-End Prop Theorem
-- ============================================================================
namespace OEIS_A400437_N40

def pts : List (Nat × Nat) :=
  [(2, 3), (2, 21), (3, 19), (3, 37), (4, 7), (4, 25), (6, 9), (7, 25), (8, 8), (8, 13), (9, 2), (9, 11), (10, 12), (12, 34), (12, 36), (14, 0), (14, 38), (25, 1), (25, 23), (26, 31), (27, 7), (27, 20), (28, 6), (29, 4), (29, 29), (30, 10), (31, 6), (31, 8), (33, 30), (33, 32)]

def canonDirs : List (Nat × Nat) :=
  [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 27), (1, 28), (1, 29), (1, 30), (1, 31), (1, 32), (1, 33), (1, 34), (1, 35), (1, 36), (1, 37), (1, 38), (1, 39), (2, 1), (2, 3), (2, 5), (2, 7), (2, 9), (2, 11), (2, 13), (2, 15), (2, 17), (2, 19), (4, 1), (4, 3), (4, 5), (4, 7), (4, 9), (5, 1), (5, 2), (5, 3), (5, 4), (5, 6), (5, 7), (5, 8), (5, 13), (8, 1), (8, 3), (8, 5), (8, 7), (8, 9), (10, 1), (10, 3), (20, 1)]

def units : List Nat := [1, 3, 7, 9, 11, 13, 17, 19, 21, 23, 27, 29, 31, 33, 37, 39]

/-- Exact OEIS A400437 torus line membership: p lies on {(a + w*t1 mod 40, b + w*t2 mod 40)}. -/
def onTorusLine40 (a b t1 t2 : Nat) (p : Nat × Nat) : Prop :=
  ∃ w : Nat, p.1 = (a + w * t1) % 40 ∧ p.2 = (b + w * t2) % 40

/-- Residue invariant for direction (t1, t2): (x * t2 + (40 - y % 40) * t1) % 40. -/
def lineKey (t1 t2 : Nat) (p : Nat × Nat) : Nat :=
  (p.1 * t2 + (40 - p.2 % 40) * t1) % 40

def countEq (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (match Nat.beq x k with | true => 1 | false => 0) + countEq k xs

def noTripleList : List Nat → Bool
  | [] => true
  | k :: rest => Nat.ble (countEq k rest) 1 && noTripleList rest

def dirNoThree (t1 t2 : Nat) (ps : List (Nat × Nat)) : Bool :=
  noTripleList (ps.map (lineKey t1 t2))

def allDirsNoThree : Bool :=
  canonDirs.all (fun d => dirNoThree d.1 d.2 pts)

def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictlyInc (b :: rest)

def ptsEncoded : List Nat := pts.map (fun p => p.1 * 40 + p.2)

/-- Direct witness tables mapping each (t1, t2) ∈ Z_40^2 with gcd(t1, t2, 40) = 1
    to (canonDirs index, unit u) satisfying (u * d1) % 40 = t1 ∧ (u * d2) % 40 = t2. -/
def dirIdxRow : Nat → List Nat
  | 0 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1 => [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40]
  | 2 => [0,41,0,42,0,43,0,44,0,45,0,46,0,47,0,48,0,49,0,50,0,41,0,42,0,43,0,44,0,45,0,46,0,47,0,48,0,49,0,50]
  | 3 => [1,28,15,2,29,16,3,30,17,4,31,18,5,32,19,6,33,20,7,34,21,8,35,22,9,36,23,10,37,24,11,38,25,12,39,26,13,40,27,14]
  | 4 => [0,51,0,52,0,53,0,54,0,55,0,51,0,52,0,53,0,54,0,55,0,51,0,52,0,53,0,54,0,55,0,51,0,52,0,53,0,54,0,55]
  | 5 => [0,56,57,58,59,0,60,61,62,56,0,58,59,63,60,0,62,56,57,58,0,63,60,61,62,0,57,58,59,63,0,61,62,56,57,0,59,63,60,61]
  | 6 => [0,44,0,41,0,48,0,45,0,42,0,49,0,46,0,43,0,50,0,47,0,44,0,41,0,48,0,45,0,42,0,49,0,46,0,43,0,50,0,47]
  | 7 => [1,24,7,30,13,36,19,2,25,8,31,14,37,20,3,26,9,32,15,38,21,4,27,10,33,16,39,22,5,28,11,34,17,40,23,6,29,12,35,18]
  | 8 => [0,64,0,65,0,66,0,67,0,68,0,64,0,65,0,66,0,67,0,68,0,64,0,65,0,66,0,67,0,68,0,64,0,65,0,66,0,67,0,68]
  | 9 => [1,10,19,28,37,6,15,24,33,2,11,20,29,38,7,16,25,34,3,12,21,30,39,8,17,26,35,4,13,22,31,40,9,18,27,36,5,14,23,32]
  | 10 => [0,69,0,70,0,0,0,70,0,69,0,70,0,69,0,0,0,69,0,70,0,69,0,70,0,0,0,70,0,69,0,70,0,69,0,0,0,69,0,70]
  | 11 => [1,12,23,34,5,16,27,38,9,20,31,2,13,24,35,6,17,28,39,10,21,32,3,14,25,36,7,18,29,40,11,22,33,4,15,26,37,8,19,30]
  | 12 => [0,54,0,51,0,53,0,55,0,52,0,54,0,51,0,53,0,55,0,52,0,54,0,51,0,53,0,55,0,52,0,54,0,51,0,53,0,55,0,52]
  | 13 => [1,38,35,32,29,26,23,20,17,14,11,8,5,2,39,36,33,30,27,24,21,18,15,12,9,6,3,40,37,34,31,28,25,22,19,16,13,10,7,4]
  | 14 => [0,42,0,45,0,48,0,41,0,44,0,47,0,50,0,43,0,46,0,49,0,42,0,45,0,48,0,41,0,44,0,47,0,50,0,43,0,46,0,49]
  | 15 => [0,58,60,56,59,0,57,63,62,58,0,56,59,61,57,0,62,58,60,56,0,61,57,63,62,0,60,56,59,61,0,63,62,58,60,0,59,61,57,63]
  | 16 => [0,65,0,68,0,66,0,64,0,67,0,65,0,68,0,66,0,64,0,67,0,65,0,68,0,66,0,64,0,67,0,65,0,68,0,66,0,64,0,67]
  | 17 => [1,34,27,20,13,6,39,32,25,18,11,4,37,30,23,16,9,2,35,28,21,14,7,40,33,26,19,12,5,38,31,24,17,10,3,36,29,22,15,8]
  | 18 => [0,45,0,44,0,43,0,42,0,41,0,50,0,49,0,48,0,47,0,46,0,45,0,44,0,43,0,42,0,41,0,50,0,49,0,48,0,47,0,46]
  | 19 => [1,20,39,18,37,16,35,14,33,12,31,10,29,8,27,6,25,4,23,2,21,40,19,38,17,36,15,34,13,32,11,30,9,28,7,26,5,24,3,22]
  | 20 => [0,71,0,71,0,0,0,71,0,71,0,71,0,71,0,0,0,71,0,71,0,71,0,71,0,0,0,71,0,71,0,71,0,71,0,0,0,71,0,71]
  | 21 => [1,22,3,24,5,26,7,28,9,30,11,32,13,34,15,36,17,38,19,40,21,2,23,4,25,6,27,8,29,10,31,12,33,14,35,16,37,18,39,20]
  | 22 => [0,46,0,47,0,48,0,49,0,50,0,41,0,42,0,43,0,44,0,45,0,46,0,47,0,48,0,49,0,50,0,41,0,42,0,43,0,44,0,45]
  | 23 => [1,8,15,22,29,36,3,10,17,24,31,38,5,12,19,26,33,40,7,14,21,28,35,2,9,16,23,30,37,4,11,18,25,32,39,6,13,20,27,34]
  | 24 => [0,67,0,64,0,66,0,68,0,65,0,67,0,64,0,66,0,68,0,65,0,67,0,64,0,66,0,68,0,65,0,67,0,64,0,66,0,68,0,65]
  | 25 => [0,63,57,61,59,0,60,58,62,63,0,61,59,56,60,0,62,63,57,61,0,56,60,58,62,0,57,61,59,56,0,58,62,63,57,0,59,56,60,58]
  | 26 => [0,49,0,46,0,43,0,50,0,47,0,44,0,41,0,48,0,45,0,42,0,49,0,46,0,43,0,50,0,47,0,44,0,41,0,48,0,45,0,42]
  | 27 => [1,4,7,10,13,16,19,22,25,28,31,34,37,40,3,6,9,12,15,18,21,24,27,30,33,36,39,2,5,8,11,14,17,20,23,26,29,32,35,38]
  | 28 => [0,52,0,55,0,53,0,51,0,54,0,52,0,55,0,53,0,51,0,54,0,52,0,55,0,53,0,51,0,54,0,52,0,55,0,53,0,51,0,54]
  | 29 => [1,30,19,8,37,26,15,4,33,22,11,40,29,18,7,36,25,14,3,32,21,10,39,28,17,6,35,24,13,2,31,20,9,38,27,16,5,34,23,12]
  | 30 => [0,70,0,69,0,0,0,69,0,70,0,69,0,70,0,0,0,70,0,69,0,70,0,69,0,0,0,69,0,70,0,69,0,70,0,0,0,70,0,69]
  | 31 => [1,32,23,14,5,36,27,18,9,40,31,22,13,4,35,26,17,8,39,30,21,12,3,34,25,16,7,38,29,20,11,2,33,24,15,6,37,28,19,10]
  | 32 => [0,68,0,67,0,66,0,65,0,64,0,68,0,67,0,66,0,65,0,64,0,68,0,67,0,66,0,65,0,64,0,68,0,67,0,66,0,65,0,64]
  | 33 => [1,18,35,12,29,6,23,40,17,34,11,28,5,22,39,16,33,10,27,4,21,38,15,32,9,26,3,20,37,14,31,8,25,2,19,36,13,30,7,24]
  | 34 => [0,47,0,50,0,43,0,46,0,49,0,42,0,45,0,48,0,41,0,44,0,47,0,50,0,43,0,46,0,49,0,42,0,45,0,48,0,41,0,44]
  | 35 => [0,61,60,63,59,0,57,56,62,61,0,63,59,58,57,0,62,61,60,63,0,58,57,56,62,0,60,63,59,58,0,56,62,61,60,0,59,58,57,56]
  | 36 => [0,55,0,54,0,53,0,52,0,51,0,55,0,54,0,53,0,52,0,51,0,55,0,54,0,53,0,52,0,51,0,55,0,54,0,53,0,52,0,51]
  | 37 => [1,14,27,40,13,26,39,12,25,38,11,24,37,10,23,36,9,22,35,8,21,34,7,20,33,6,19,32,5,18,31,4,17,30,3,16,29,2,15,28]
  | 38 => [0,50,0,49,0,48,0,47,0,46,0,45,0,44,0,43,0,42,0,41,0,50,0,49,0,48,0,47,0,46,0,45,0,44,0,43,0,42,0,41]
  | 39 => [1,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2]
  | _ => []

def unitRow : Nat → List Nat
  | 0 => [0,1,0,3,0,0,0,7,0,9,0,11,0,13,0,0,0,17,0,19,0,21,0,23,0,0,0,27,0,29,0,31,0,33,0,0,0,37,0,39]
  | 1 => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 2 => [0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,21,0,21,0,21,0,21,0,21,0,21,0,21,0,21,0,21,0,21]
  | 3 => [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 4 => [0,1,0,1,0,1,0,1,0,1,0,11,0,31,0,11,0,31,0,11,0,21,0,21,0,21,0,21,0,21,0,31,0,11,0,31,0,11,0,31]
  | 5 => [0,1,1,1,1,0,1,1,1,9,0,17,33,1,9,0,17,17,9,33,0,17,17,9,33,0,33,9,17,33,0,33,9,33,17,0,9,9,33,17]
  | 6 => [0,23,0,3,0,3,0,23,0,3,0,3,0,23,0,3,0,3,0,23,0,3,0,23,0,23,0,3,0,23,0,23,0,3,0,23,0,23,0,3]
  | 7 => [7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]
  | 8 => [0,1,0,1,0,1,0,1,0,1,0,11,0,31,0,11,0,31,0,11,0,21,0,21,0,21,0,21,0,21,0,31,0,11,0,31,0,11,0,31]
  | 9 => [9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]
  | 10 => [0,1,0,1,0,0,0,29,0,9,0,17,0,13,0,0,0,17,0,33,0,21,0,21,0,0,0,9,0,29,0,37,0,33,0,0,0,37,0,13]
  | 11 => [11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]
  | 12 => [0,23,0,3,0,33,0,23,0,3,0,13,0,13,0,3,0,33,0,33,0,3,0,23,0,13,0,3,0,23,0,33,0,33,0,23,0,13,0,13]
  | 13 => [13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13]
  | 14 => [0,27,0,27,0,27,0,7,0,7,0,7,0,7,0,27,0,27,0,27,0,7,0,7,0,7,0,27,0,27,0,27,0,27,0,7,0,7,0,7]
  | 15 => [0,27,27,3,11,0,3,19,11,3,0,11,3,19,27,0,27,19,3,19,0,3,11,11,3,0,11,27,27,27,0,27,19,11,19,0,19,11,19,3]
  | 16 => [0,27,0,27,0,17,0,7,0,7,0,17,0,37,0,27,0,17,0,37,0,7,0,7,0,37,0,27,0,27,0,37,0,17,0,7,0,37,0,17]
  | 17 => [17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17]
  | 18 => [0,9,0,29,0,9,0,29,0,9,0,9,0,29,0,9,0,29,0,9,0,29,0,9,0,29,0,9,0,29,0,29,0,9,0,29,0,9,0,29]
  | 19 => [19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19]
  | 20 => [0,1,0,3,0,0,0,7,0,9,0,11,0,13,0,0,0,17,0,19,0,21,0,23,0,0,0,27,0,29,0,31,0,33,0,0,0,37,0,39]
  | 21 => [21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21]
  | 22 => [0,11,0,31,0,11,0,31,0,11,0,11,0,31,0,11,0,31,0,11,0,31,0,11,0,31,0,11,0,31,0,31,0,11,0,31,0,11,0,31]
  | 23 => [23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23]
  | 24 => [0,23,0,3,0,33,0,23,0,3,0,13,0,13,0,3,0,33,0,33,0,3,0,23,0,13,0,3,0,23,0,33,0,33,0,23,0,13,0,13]
  | 25 => [0,37,21,29,21,0,21,29,21,13,0,13,13,13,29,0,37,29,29,37,0,21,37,21,13,0,13,21,37,29,0,37,29,21,37,0,29,37,13,13]
  | 26 => [0,33,0,33,0,33,0,13,0,13,0,13,0,13,0,33,0,33,0,33,0,13,0,13,0,13,0,33,0,33,0,33,0,33,0,13,0,13,0,13]
  | 27 => [27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27]
  | 28 => [0,27,0,27,0,17,0,7,0,7,0,17,0,37,0,27,0,17,0,37,0,7,0,7,0,37,0,27,0,27,0,37,0,17,0,7,0,37,0,17]
  | 29 => [29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29]
  | 30 => [0,27,0,3,0,0,0,7,0,3,0,11,0,31,0,0,0,19,0,19,0,7,0,23,0,0,0,27,0,23,0,31,0,11,0,0,0,39,0,39]
  | 31 => [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31]
  | 32 => [0,9,0,29,0,9,0,29,0,9,0,19,0,19,0,19,0,19,0,19,0,29,0,9,0,29,0,9,0,29,0,39,0,39,0,39,0,39,0,39]
  | 33 => [33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33]
  | 34 => [0,37,0,17,0,17,0,37,0,17,0,17,0,37,0,17,0,17,0,37,0,17,0,37,0,37,0,17,0,37,0,37,0,17,0,37,0,37,0,17]
  | 35 => [0,23,7,31,31,0,23,7,31,7,0,7,23,31,7,0,7,31,23,23,0,7,31,23,23,0,31,39,7,23,0,31,39,39,39,0,39,39,39,39]
  | 36 => [0,9,0,29,0,9,0,29,0,9,0,19,0,19,0,19,0,19,0,19,0,29,0,9,0,29,0,9,0,29,0,39,0,39,0,39,0,39,0,39]
  | 37 => [37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37]
  | 38 => [0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,19,0,39,0,39,0,39,0,39,0,39,0,39,0,39,0,39,0,39,0,39]
  | 39 => [39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39]
  | _ => []

def isCoprime40 (t1 t2 : Nat) : Bool :=
  !((Nat.beq (t1 % 2) 0 && Nat.beq (t2 % 2) 0) ||
    (Nat.beq (t1 % 5) 0 && Nat.beq (t2 % 5) 0))

theorem isCoprime40_of_gcd_one (t1 t2 : Nat)
    (hg : Nat.gcd (Nat.gcd t1 t2) 40 = 1) : isCoprime40 t1 t2 = true := by
  unfold isCoprime40
  by_cases h2 : t1 % 2 = 0 ∧ t2 % 2 = 0
  · have hd : 2 ∣ Nat.gcd (Nat.gcd t1 t2) 40 :=
      Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2.1) (Nat.dvd_of_mod_eq_zero h2.2)) (by decide)
    rw [hg] at hd; omega
  · by_cases h5 : t1 % 5 = 0 ∧ t2 % 5 = 0
    · have hd : 5 ∣ Nat.gcd (Nat.gcd t1 t2) 40 :=
        Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h5.1) (Nat.dvd_of_mod_eq_zero h5.2)) (by decide)
      rw [hg] at hd; omega
    · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff]
      constructor
      · by_cases ha : t1 % 2 = 0
        · right; exact beq_false_of_ne (fun hb => h2 ⟨ha, hb⟩)
        · left; exact beq_false_of_ne ha
      · by_cases ha : t1 % 5 = 0
        · right; exact beq_false_of_ne (fun hb => h5 ⟨ha, hb⟩)
        · left; exact beq_false_of_ne ha

def isUnit40 (u : Nat) : Bool :=
  Nat.blt u 40 && !(Nat.beq (u % 2) 0) && !(Nat.beq (u % 5) 0)

def checkDirPair (t1 t2 : Nat) : Bool :=
  if isCoprime40 t1 t2 then
    let di := (dirIdxRow t1).getD t2 99
    let u := (unitRow t1).getD t2 0
    let d := canonDirs.getD di (0, 0)
    Nat.blt di 72 &&
    isUnit40 u &&
    Nat.beq ((u * d.1) % 40) t1 &&
    Nat.beq ((u * d.2) % 40) t2
  else
    true

def checkDirRow (t1 : Nat) : Bool :=
  (List.range 40).all (fun t2 => checkDirPair t1 t2)

theorem row_00_covered : checkDirRow 0 = true := rfl
theorem row_01_covered : checkDirRow 1 = true := rfl
theorem row_02_covered : checkDirRow 2 = true := rfl
theorem row_03_covered : checkDirRow 3 = true := rfl
theorem row_04_covered : checkDirRow 4 = true := rfl
theorem row_05_covered : checkDirRow 5 = true := rfl
theorem row_06_covered : checkDirRow 6 = true := rfl
theorem row_07_covered : checkDirRow 7 = true := rfl
theorem row_08_covered : checkDirRow 8 = true := rfl
theorem row_09_covered : checkDirRow 9 = true := rfl
theorem row_10_covered : checkDirRow 10 = true := rfl
theorem row_11_covered : checkDirRow 11 = true := rfl
theorem row_12_covered : checkDirRow 12 = true := rfl
theorem row_13_covered : checkDirRow 13 = true := rfl
theorem row_14_covered : checkDirRow 14 = true := rfl
theorem row_15_covered : checkDirRow 15 = true := rfl
theorem row_16_covered : checkDirRow 16 = true := rfl
theorem row_17_covered : checkDirRow 17 = true := rfl
theorem row_18_covered : checkDirRow 18 = true := rfl
theorem row_19_covered : checkDirRow 19 = true := rfl
theorem row_20_covered : checkDirRow 20 = true := rfl
theorem row_21_covered : checkDirRow 21 = true := rfl
theorem row_22_covered : checkDirRow 22 = true := rfl
theorem row_23_covered : checkDirRow 23 = true := rfl
theorem row_24_covered : checkDirRow 24 = true := rfl
theorem row_25_covered : checkDirRow 25 = true := rfl
theorem row_26_covered : checkDirRow 26 = true := rfl
theorem row_27_covered : checkDirRow 27 = true := rfl
theorem row_28_covered : checkDirRow 28 = true := rfl
theorem row_29_covered : checkDirRow 29 = true := rfl
theorem row_30_covered : checkDirRow 30 = true := rfl
theorem row_31_covered : checkDirRow 31 = true := rfl
theorem row_32_covered : checkDirRow 32 = true := rfl
theorem row_33_covered : checkDirRow 33 = true := rfl
theorem row_34_covered : checkDirRow 34 = true := rfl
theorem row_35_covered : checkDirRow 35 = true := rfl
theorem row_36_covered : checkDirRow 36 = true := rfl
theorem row_37_covered : checkDirRow 37 = true := rfl
theorem row_38_covered : checkDirRow 38 = true := rfl
theorem row_39_covered : checkDirRow 39 = true := rfl

theorem all_rows_covered (t1 : Nat) (h : t1 < 40) : checkDirRow t1 = true := by
  match t1 with
  | 0 => exact row_00_covered
  | 1 => exact row_01_covered
  | 2 => exact row_02_covered
  | 3 => exact row_03_covered
  | 4 => exact row_04_covered
  | 5 => exact row_05_covered
  | 6 => exact row_06_covered
  | 7 => exact row_07_covered
  | 8 => exact row_08_covered
  | 9 => exact row_09_covered
  | 10 => exact row_10_covered
  | 11 => exact row_11_covered
  | 12 => exact row_12_covered
  | 13 => exact row_13_covered
  | 14 => exact row_14_covered
  | 15 => exact row_15_covered
  | 16 => exact row_16_covered
  | 17 => exact row_17_covered
  | 18 => exact row_18_covered
  | 19 => exact row_19_covered
  | 20 => exact row_20_covered
  | 21 => exact row_21_covered
  | 22 => exact row_22_covered
  | 23 => exact row_23_covered
  | 24 => exact row_24_covered
  | 25 => exact row_25_covered
  | 26 => exact row_26_covered
  | 27 => exact row_27_covered
  | 28 => exact row_28_covered
  | 29 => exact row_29_covered
  | 30 => exact row_30_covered
  | 31 => exact row_31_covered
  | 32 => exact row_32_covered
  | 33 => exact row_33_covered
  | 34 => exact row_34_covered
  | 35 => exact row_35_covered
  | 36 => exact row_36_covered
  | 37 => exact row_37_covered
  | 38 => exact row_38_covered
  | 39 => exact row_39_covered
  | n + 40 => omega

theorem list_all_mem {α : Type} (p : α → Bool) :
    ∀ l : List α, l.all p = true → ∀ x ∈ l, p x = true
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact h.1
    · exact list_all_mem p as h.2 x hxs

theorem checkDirPair_true (t1 t2 : Nat) (h1 : t1 < 40) (h2 : t2 < 40) :
    checkDirPair t1 t2 = true := by
  have hr := all_rows_covered t1 h1
  unfold checkDirRow at hr
  have hm : t2 ∈ List.range 40 := List.mem_range.mpr h2
  exact list_all_mem (fun k => checkDirPair t1 k) (List.range 40) hr t2 hm

theorem getD_mem {α : Type} [Inhabited α] :
    ∀ (l : List α) (i : Nat), i < l.length → l.getD i default ∈ l
  | [], i, h => by simp at h
  | a :: as, 0, _ => by
    simp [List.getD]
  | a :: as, i + 1, h => by
    simp only [List.length_cons] at h
    have ih := getD_mem as i (by omega)
    simpa [List.getD] using List.mem_cons_of_mem a ih

theorem gcd_mod_40_eq (a : Nat) : Nat.gcd (a % 40) 40 = Nat.gcd a 40 := by
  have := Nat.gcd_rec 40 a
  rw [Nat.gcd_comm] at this
  exact this.symm

theorem gcd3_mod_40_eq (t1 t2 : Nat) :
    Nat.gcd (Nat.gcd (t1 % 40) (t2 % 40)) 40 = Nat.gcd (Nat.gcd t1 t2) 40 := by
  have helper : ∀ (x y : Nat), Nat.gcd (Nat.gcd (x % 40) y) 40 = Nat.gcd (Nat.gcd x y) 40 := by
    intro x y
    let gL := Nat.gcd (Nat.gcd (x % 40) y) 40
    let gR := Nat.gcd (Nat.gcd x y) 40
    have hd : ∀ (k : Nat), (k ∣ x % 40 ∧ k ∣ y ∧ k ∣ 40) ↔ (k ∣ x ∧ k ∣ y ∧ k ∣ 40) := by
      intro k
      have hdiv : 40 * (x / 40) + x % 40 = x := Nat.div_add_mod x 40
      constructor
      · rintro ⟨hx, hy, h40⟩
        refine ⟨?_, hy, h40⟩
        rw [← hdiv]
        exact Nat.dvd_add (Nat.dvd_trans h40 (Nat.dvd_mul_right 40 (x / 40))) hx
      · rintro ⟨hx, hy, h40⟩
        refine ⟨?_, hy, h40⟩
        rw [← hdiv] at hx
        exact (Nat.dvd_add_right (Nat.dvd_trans h40 (Nat.dvd_mul_right 40 (x / 40)))).mp hx
    apply Nat.dvd_antisymm
    · have h1 : gL ∣ x % 40 := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have h2 : gL ∣ y := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h3 : gL ∣ 40 := Nat.gcd_dvd_right _ _
      rcases (hd gL).mp ⟨h1, h2, h3⟩ with ⟨hx, hy, h40⟩
      exact Nat.dvd_gcd (Nat.dvd_gcd hx hy) h40
    · have h1 : gR ∣ x := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have h2 : gR ∣ y := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h3 : gR ∣ 40 := Nat.gcd_dvd_right _ _
      rcases (hd gR).mpr ⟨h1, h2, h3⟩ with ⟨hx, hy, h40⟩
      exact Nat.dvd_gcd (Nat.dvd_gcd hx hy) h40
  rw [helper t1 (t2 % 40), Nat.gcd_comm t1 (t2 % 40), helper t2 t1, Nat.gcd_comm t2 t1]

theorem canonDirs_length : canonDirs.length = 72 := rfl

/-- Exhaustiveness theorem: every direction (t1, t2) with gcd(t1, t2, 40) = 1
    is a unit multiple mod 40 of one of the 72 canonical directions in `canonDirs`. -/
theorem canonDirs_exhaustive (t1 t2 : Nat)
    (hg : Nat.gcd (Nat.gcd t1 t2) 40 = 1) :
    ∃ d ∈ canonDirs, ∃ u : Nat, u < 40 ∧
      (u * d.1) % 40 = t1 % 40 ∧ (u * d.2) % 40 = t2 % 40 := by
  have hm1 : t1 % 40 < 40 := Nat.mod_lt _ (by omega)
  have hm2 : t2 % 40 < 40 := Nat.mod_lt _ (by omega)
  have hgm : Nat.gcd (Nat.gcd (t1 % 40) (t2 % 40)) 40 = 1 := by
    rw [gcd3_mod_40_eq, hg]
  have hcp : isCoprime40 (t1 % 40) (t2 % 40) = true := isCoprime40_of_gcd_one _ _ hgm
  have hc := checkDirPair_true (t1 % 40) (t2 % 40) hm1 hm2
  unfold checkDirPair at hc
  simp only [hcp, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, isUnit40] at hc
  rcases hc with ⟨⟨⟨hdi, ⟨⟨hu_lt, _⟩, _⟩⟩, hd1⟩, hd2⟩
  refine ⟨canonDirs.getD ((dirIdxRow (t1 % 40)).getD (t2 % 40) 99) (0, 0), ?_, ?_⟩
  · exact getD_mem canonDirs ((dirIdxRow (t1 % 40)).getD (t2 % 40) 99) (by rw [canonDirs_length]; exact hdi)
  · exact ⟨(unitRow (t1 % 40)).getD (t2 % 40) 0, hu_lt, hd1, hd2⟩

/-- Line reduction lemma: scaling a direction by a unit keeps all points on the canonical line. -/
theorem onTorusLine40_of_unit_mul (a b t1 t2 d1 d2 u : Nat)
    (hu1 : (u * d1) % 40 = t1 % 40)
    (hu2 : (u * d2) % 40 = t2 % 40)
    (p : Nat × Nat) (hp : onTorusLine40 a b t1 t2 p) :
    onTorusLine40 a b d1 d2 p := by
  rcases hp with ⟨w, hx, hy⟩
  refine ⟨w * u, ?_, ?_⟩
  · rw [hx, Nat.mul_assoc]
    rw [Nat.add_mod, Nat.mul_mod, ← hu1, ← Nat.mul_mod, ← Nat.add_mod]
  · rw [hy, Nat.mul_assoc]
    rw [Nat.add_mod, Nat.mul_mod, ← hu2, ← Nat.mul_mod, ← Nat.add_mod]

theorem int_key_eq_of_onTorusLine40 (a b t1 t2 : Nat) (p : Nat × Nat)
    (hp : onTorusLine40 a b t1 t2 p) :
    ((p.1 : Int) * (t2 : Int) - (p.2 : Int) * (t1 : Int)) % (40 : Int) =
    ((a : Int) * (t2 : Int) - (b : Int) * (t1 : Int)) % (40 : Int) := by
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
  rw [Int.mul_emod, Int.mul_emod (((b + w * t2) % 40 : Nat) : Int)]
  rw [Int.mul_emod ((a + w * t1 : Nat) : Int), Int.mul_emod ((b + w * t2 : Nat) : Int)]
  have h1 : (((a + w * t1) % 40 : Nat) : Int) % (40 : Int) = ((a + w * t1 : Nat) : Int) % (40 : Int) := by omega
  have h2 : (((b + w * t2) % 40 : Nat) : Int) % (40 : Int) = ((b + w * t2 : Nat) : Int) % (40 : Int) := by omega
  rw [h1, h2]

theorem lineKey_eq_of_onTorusLine40 (a b t1 t2 : Nat) (p : Nat × Nat)
    (hp : onTorusLine40 a b t1 t2 p) :
    lineKey t1 t2 p = lineKey t1 t2 (a, b) := by
  have hint := int_key_eq_of_onTorusLine40 a b t1 t2 p hp
  unfold lineKey
  have hmod : ∀ (x y : Nat),
      (((x * t2 + (40 - y % 40) * t1) % 40 : Nat) : Int) =
      ((x : Int) * (t2 : Int) - (y : Int) * (t1 : Int)) % (40 : Int) := by
    intro x y
    have hy : (y : Int) = ((y / 40 : Nat) : Int) * 40 + ((y % 40 : Nat) : Int) := by omega
    have hr : (y % 40 : Nat) < 40 := Nat.mod_lt _ (by omega)
    have h40 : ((40 - y % 40 : Nat) : Int) = 40 - ((y % 40 : Nat) : Int) := by omega
    have hrew : ((x * t2 + (40 - y % 40) * t1 : Nat) : Int) =
        ((x : Int) * (t2 : Int) - (y : Int) * (t1 : Int)) +
        40 * (((y / 40 : Nat) : Int) + 1) * (t1 : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, h40]
      rw [hy]
      rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_one, Int.add_mul]
      have hcomm : (40 : Int) * ((y / 40 : Nat) : Int) * (t1 : Int) =
                   ((y / 40 : Nat) : Int) * 40 * (t1 : Int) := by
        rw [Int.mul_comm (40 : Int)]
      omega
    have hstep : (((x * t2 + (40 - y % 40) * t1) % 40 : Nat) : Int) =
        ((x * t2 + (40 - y % 40) * t1 : Nat) : Int) % (40 : Int) :=
      Int.natCast_emod _ _
    rw [hstep, hrew]
    rw [Int.mul_assoc (40 : Int), Int.add_mul_emod_self_left]
  have hl := hmod p.1 p.2
  have hr := hmod a b
  have heq : (((p.1 * t2 + (40 - p.2 % 40) * t1) % 40 : Nat) : Int) =
             (((a * t2 + (40 - b % 40) * t1) % 40 : Nat) : Int) := by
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
  | a :: as, h, p1, hp1, p2, hp2, p3, hp3, h12, h13, h23, ⟨e12, e13⟩ => by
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

theorem pts_length : pts.length = 30 := rfl
-- Historical numerical comparison to the OEIS-listed baseline, not a priority claim.
theorem pts_beats_published_by_3 : 27 + 3 = pts.length := rfl
theorem pts_in_bounds : pts.all (fun p => Nat.blt p.1 40 && Nat.blt p.2 40) = true := rfl
theorem pts_encoded_strictly_inc : isStrictlyInc ptsEncoded = true := rfl
theorem allDirsNoThree_true : allDirsNoThree = true := rfl

theorem pts_nodup : pts.Nodup := by
  have h1 : (pts.map (fun p : Nat × Nat => p.1 * 40 + p.2)).Nodup :=
    (pairwise_lt_of_isStrictlyInc ptsEncoded pts_encoded_strictly_inc).imp (fun hab => Nat.ne_of_lt hab)
  exact nodup_of_map (fun p : Nat × Nat => p.1 * 40 + p.2) pts h1

/-- END-TO-END PROP THEOREM for OEIS A400437 (n = 40, 30 points):
    For EVERY torus line with gcd(t1, t2, 40) = 1, no 3 distinct points of `pts` lie on it. -/
theorem a400437_n40_30_no_three_in_line :
    ∀ (a b t1 t2 : Nat), Nat.gcd (Nat.gcd t1 t2) 40 = 1 →
    ∀ p1 ∈ pts, ∀ p2 ∈ pts, ∀ p3 ∈ pts,
      p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      ¬ (onTorusLine40 a b t1 t2 p1 ∧ onTorusLine40 a b t1 t2 p2 ∧ onTorusLine40 a b t1 t2 p3) := by
  intro a b t1 t2 hg p1 hp1 p2 hp2 p3 hp3 h12 h13 h23 ⟨hl1, hl2, hl3⟩
  rcases canonDirs_exhaustive t1 t2 hg with ⟨d, hd_mem, u, _, hu1, hu2⟩
  have hc1 := onTorusLine40_of_unit_mul a b t1 t2 d.1 d.2 u hu1 hu2 p1 hl1
  have hc2 := onTorusLine40_of_unit_mul a b t1 t2 d.1 d.2 u hu1 hu2 p2 hl2
  have hc3 := onTorusLine40_of_unit_mul a b t1 t2 d.1 d.2 u hu1 hu2 p3 hl3
  have hk1 := lineKey_eq_of_onTorusLine40 a b d.1 d.2 p1 hc1
  have hk2 := lineKey_eq_of_onTorusLine40 a b d.1 d.2 p2 hc2
  have hk3 := lineKey_eq_of_onTorusLine40 a b d.1 d.2 p3 hc3
  have hdir : dirNoThree d.1 d.2 pts = true := by
    have hall := allDirsNoThree_true
    unfold allDirsNoThree at hall
    exact List.all_eq_true.mp hall d hd_mem
  unfold dirNoThree at hdir
  exact no_three_same_key_of_noTripleList (lineKey d.1 d.2) hdir
    p1 hp1 p2 hp2 p3 hp3 h12 h13 h23 ⟨hk1.trans hk2.symm, hk1.trans hk3.symm⟩

theorem a400437_n40_30_main :
    pts.length = 30 ∧
    pts.Nodup ∧
    pts.all (fun p => Nat.blt p.1 40 && Nat.blt p.2 40) = true ∧
    (∀ (a b t1 t2 : Nat), Nat.gcd (Nat.gcd t1 t2) 40 = 1 →
      ∀ p1 ∈ pts, ∀ p2 ∈ pts, ∀ p3 ∈ pts,
        p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
        ¬ (onTorusLine40 a b t1 t2 p1 ∧ onTorusLine40 a b t1 t2 p2 ∧ onTorusLine40 a b t1 t2 p3)) :=
  ⟨pts_length, pts_nodup, pts_in_bounds, a400437_n40_30_no_three_in_line⟩

end OEIS_A400437_N40

-- ============================================================================
