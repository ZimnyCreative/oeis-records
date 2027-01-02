/-
  Lean 4.37.1 proof source for OEIS A400437 (n = 39, 27 points).
  This is one above the OEIS-listed lower bound of 26 checked on 2027-01-02;
  no claim of worldwide priority is made. See README for reproduction and verification status.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace OEIS_A400437_N39

def pts : List (Nat × Nat) :=
  [(2, 16), (2, 21), (7, 25), (7, 34), (10, 1), (10, 21), (11, 28), (12, 33), (13, 5), (13, 27), (14, 27), (14, 38), (15, 25), (15, 36), (17, 16), (17, 30), (18, 10), (18, 34), (21, 26), (21, 38), (23, 26), (25, 10), (30, 1), (30, 33), (37, 5), (37, 30), (38, 28)]

def canonDirs : List (Nat × Nat) :=
  [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 19), (1, 20), (1, 21), (1, 22), (1, 23), (1, 24), (1, 25), (1, 26), (1, 27), (1, 28), (1, 29), (1, 30), (1, 31), (1, 32), (1, 33), (1, 34), (1, 35), (1, 36), (1, 37), (1, 38), (3, 1), (3, 2), (3, 4), (3, 5), (3, 7), (3, 8), (3, 10), (3, 11), (3, 13), (3, 16), (3, 19), (3, 22), (3, 25), (13, 1), (13, 2), (13, 3)]

def units : List Nat := [1, 2, 4, 5, 7, 8, 10, 11, 14, 16, 17, 19, 20, 22, 23, 25, 28, 29, 31, 32, 34, 35, 37, 38]

/-- Exact OEIS A400437 torus line membership: p lies on {(a + w*t1 mod 39, b + w*t2 mod 39)}. -/
def onTorusLine39 (a b t1 t2 : Nat) (p : Nat × Nat) : Prop :=
  ∃ w : Nat, p.1 = (a + w * t1) % 39 ∧ p.2 = (b + w * t2) % 39

/-- Residue invariant for direction (t1, t2): (x * t2 + (39 - y % 39) * t1) % 39. -/
def lineKey (t1 t2 : Nat) (p : Nat × Nat) : Nat :=
  (p.1 * t2 + (39 - p.2 % 39) * t1) % 39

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

def ptsEncoded : List Nat := pts.map (fun p => p.1 * 39 + p.2)

def dirIdxRow : Nat → List Nat
  | 0 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1 => [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
  | 2 => [1,21,2,22,3,23,4,24,5,25,6,26,7,27,8,28,9,29,10,30,11,31,12,32,13,33,14,34,15,35,16,36,17,37,18,38,19,39,20]
  | 3 => [0,40,41,0,42,43,0,44,45,0,46,47,0,48,40,0,49,42,0,50,44,0,51,46,0,52,48,0,41,49,0,43,50,0,45,51,0,47,52]
  | 4 => [1,11,21,31,2,12,22,32,3,13,23,33,4,14,24,34,5,15,25,35,6,16,26,36,7,17,27,37,8,18,28,38,9,19,29,39,10,20,30]
  | 5 => [1,9,17,25,33,2,10,18,26,34,3,11,19,27,35,4,12,20,28,36,5,13,21,29,37,6,14,22,30,38,7,15,23,31,39,8,16,24,32]
  | 6 => [0,44,40,0,41,51,0,46,42,0,43,52,0,48,44,0,45,41,0,49,46,0,47,43,0,50,48,0,40,45,0,51,49,0,42,47,0,52,50]
  | 7 => [1,29,18,7,35,24,13,2,30,19,8,36,25,14,3,31,20,9,37,26,15,4,32,21,10,38,27,16,5,33,22,11,39,28,17,6,34,23,12]
  | 8 => [1,6,11,16,21,26,31,36,2,7,12,17,22,27,32,37,3,8,13,18,23,28,33,38,4,9,14,19,24,29,34,39,5,10,15,20,25,30,35]
  | 9 => [0,51,43,0,46,50,0,47,44,0,52,45,0,48,51,0,40,46,0,41,47,0,49,52,0,42,48,0,43,40,0,50,41,0,44,49,0,45,42]
  | 10 => [1,5,9,13,17,21,25,29,33,37,2,6,10,14,18,22,26,30,34,38,3,7,11,15,19,23,27,31,35,39,4,8,12,16,20,24,28,32,36]
  | 11 => [1,33,26,19,12,5,37,30,23,16,9,2,34,27,20,13,6,38,31,24,17,10,3,35,28,21,14,7,39,32,25,18,11,4,36,29,22,15,8]
  | 12 => [0,46,44,0,40,47,0,43,41,0,51,50,0,48,46,0,42,40,0,45,43,0,52,51,0,49,48,0,44,42,0,47,45,0,41,52,0,50,49]
  | 13 => [0,53,54,55,53,54,55,53,54,55,53,54,55,0,54,55,53,54,55,53,54,55,53,54,55,53,0,55,53,54,55,53,54,55,53,54,55,53,54]
  | 14 => [1,15,29,4,18,32,7,21,35,10,24,38,13,27,2,16,30,5,19,33,8,22,36,11,25,39,14,28,3,17,31,6,20,34,9,23,37,12,26]
  | 15 => [0,45,49,0,50,40,0,42,52,0,41,46,0,48,45,0,47,50,0,51,42,0,44,41,0,43,48,0,49,47,0,40,51,0,52,44,0,46,43]
  | 16 => [1,23,6,28,11,33,16,38,21,4,26,9,31,14,36,19,2,24,7,29,12,34,17,39,22,5,27,10,32,15,37,20,3,25,8,30,13,35,18]
  | 17 => [1,24,8,31,15,38,22,6,29,13,36,20,4,27,11,34,18,2,25,9,32,16,39,23,7,30,14,37,21,5,28,12,35,19,3,26,10,33,17]
  | 18 => [0,47,51,0,43,49,0,52,46,0,50,42,0,48,47,0,44,43,0,40,52,0,45,50,0,41,48,0,51,44,0,49,40,0,46,45,0,42,41]
  | 19 => [1,38,36,34,32,30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,39,37,35,33,31,29,27,25,23,21,19,17,15,13,11,9,7,5,3]
  | 20 => [1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38]
  | 21 => [0,41,42,0,45,46,0,40,49,0,44,51,0,48,41,0,50,45,0,52,40,0,43,44,0,47,48,0,42,50,0,46,52,0,49,43,0,51,47]
  | 22 => [1,17,33,10,26,3,19,35,12,28,5,21,37,14,30,7,23,39,16,32,9,25,2,18,34,11,27,4,20,36,13,29,6,22,38,15,31,8,24]
  | 23 => [1,18,35,13,30,8,25,3,20,37,15,32,10,27,5,22,39,17,34,12,29,7,24,2,19,36,14,31,9,26,4,21,38,16,33,11,28,6,23]
  | 24 => [0,43,46,0,44,52,0,51,40,0,47,49,0,48,43,0,41,44,0,42,51,0,50,47,0,45,48,0,46,41,0,52,42,0,40,50,0,49,45]
  | 25 => [1,26,12,37,23,9,34,20,6,31,17,3,28,14,39,25,11,36,22,8,33,19,5,30,16,2,27,13,38,24,10,35,21,7,32,18,4,29,15]
  | 26 => [0,54,53,55,54,53,55,54,53,55,54,53,55,0,53,55,54,53,55,54,53,55,54,53,55,54,0,55,54,53,55,54,53,55,54,53,55,54,53]
  | 27 => [0,49,50,0,52,41,0,45,47,0,42,44,0,48,49,0,51,52,0,43,45,0,40,42,0,46,48,0,50,51,0,41,43,0,47,40,0,44,46]
  | 28 => [1,8,15,22,29,36,4,11,18,25,32,39,7,14,21,28,35,3,10,17,24,31,38,6,13,20,27,34,2,9,16,23,30,37,5,12,19,26,33]
  | 29 => [1,36,32,28,24,20,16,12,8,4,39,35,31,27,23,19,15,11,7,3,38,34,30,26,22,18,14,10,6,2,37,33,29,25,21,17,13,9,5]
  | 30 => [0,42,45,0,49,44,0,41,50,0,40,43,0,48,42,0,52,49,0,47,41,0,46,40,0,51,48,0,45,52,0,44,47,0,50,46,0,43,51]
  | 31 => [1,35,30,25,20,15,10,5,39,34,29,24,19,14,9,4,38,33,28,23,18,13,8,3,37,32,27,22,17,12,7,2,36,31,26,21,16,11,6]
  | 32 => [1,12,23,34,6,17,28,39,11,22,33,5,16,27,38,10,21,32,4,15,26,37,9,20,31,3,14,25,36,8,19,30,2,13,24,35,7,18,29]
  | 33 => [0,50,52,0,47,42,0,49,51,0,45,40,0,48,50,0,43,47,0,46,49,0,41,45,0,44,48,0,52,43,0,42,46,0,51,41,0,40,44]
  | 34 => [1,32,24,16,8,39,31,23,15,7,38,30,22,14,6,37,29,21,13,5,36,28,20,12,4,35,27,19,11,3,34,26,18,10,2,33,25,17,9]
  | 35 => [1,30,20,10,39,29,19,9,38,28,18,8,37,27,17,7,36,26,16,6,35,25,15,5,34,24,14,4,33,23,13,3,32,22,12,2,31,21,11]
  | 36 => [0,52,47,0,51,45,0,50,43,0,49,41,0,48,52,0,46,51,0,44,50,0,42,49,0,40,48,0,47,46,0,45,44,0,43,42,0,41,40]
  | 37 => [1,20,39,19,38,18,37,17,36,16,35,15,34,14,33,13,32,12,31,11,30,10,29,9,28,8,27,7,26,6,25,5,24,4,23,3,22,2,21]
  | 38 => [1,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2]
  | _ => []

def unitRow : Nat → List Nat
  | 0 => [0,1,2,0,4,5,0,7,8,0,10,11,0,0,14,0,16,17,0,19,20,0,22,23,0,25,0,0,28,29,0,31,32,0,34,35,0,37,38]
  | 1 => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
  | 2 => [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  | 3 => [0,1,1,0,1,1,0,1,1,0,1,1,0,1,14,0,1,14,0,1,14,0,1,14,0,1,14,0,14,14,0,14,14,0,14,14,0,14,14]
  | 4 => [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]
  | 5 => [5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5]
  | 6 => [0,28,2,0,2,2,0,28,2,0,2,2,0,28,2,0,2,28,0,28,2,0,2,28,0,28,2,0,28,28,0,28,2,0,28,28,0,28,2]
  | 7 => [7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7]
  | 8 => [8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]
  | 9 => [0,16,16,0,16,29,0,29,29,0,16,16,0,16,29,0,16,29,0,29,16,0,16,29,0,16,29,0,29,29,0,16,16,0,16,29,0,29,29]
  | 10 => [10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10]
  | 11 => [11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11]
  | 12 => [0,4,17,0,4,4,0,17,4,0,4,17,0,4,17,0,4,17,0,17,4,0,4,17,0,4,17,0,4,17,0,17,4,0,17,17,0,4,17]
  | 13 => [0,1,1,1,4,22,28,7,4,16,10,25,4,0,7,31,16,28,19,19,10,7,22,31,34,25,0,22,28,34,10,31,16,37,34,37,25,37,19]
  | 14 => [14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14]
  | 15 => [0,5,5,0,31,5,0,31,5,0,5,5,0,31,31,0,5,5,0,31,5,0,31,31,0,5,5,0,31,31,0,31,5,0,31,5,0,31,31]
  | 16 => [16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16]
  | 17 => [17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17]
  | 18 => [0,32,32,0,32,32,0,19,32,0,19,32,0,19,19,0,19,19,0,19,32,0,32,32,0,32,32,0,19,32,0,19,32,0,19,19,0,19,19]
  | 19 => [19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19,19]
  | 20 => [20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20]
  | 21 => [0,20,20,0,20,20,0,7,20,0,7,20,0,7,7,0,7,7,0,7,20,0,20,20,0,20,20,0,7,20,0,7,20,0,7,7,0,7,7]
  | 22 => [22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22]
  | 23 => [23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23]
  | 24 => [0,8,8,0,34,8,0,34,8,0,8,8,0,34,34,0,8,8,0,34,8,0,34,34,0,8,8,0,34,34,0,34,8,0,34,8,0,34,34]
  | 25 => [25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25]
  | 26 => [0,20,2,14,2,5,2,23,8,29,5,11,17,0,14,5,8,17,32,29,20,20,11,23,8,32,0,35,14,29,23,35,32,11,17,35,38,38,38]
  | 27 => [0,22,35,0,22,22,0,35,22,0,22,35,0,22,35,0,22,35,0,35,22,0,22,35,0,22,35,0,22,35,0,35,22,0,35,35,0,22,35]
  | 28 => [28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28]
  | 29 => [29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29]
  | 30 => [0,10,10,0,10,23,0,23,23,0,10,10,0,10,23,0,10,23,0,23,10,0,10,23,0,10,23,0,23,23,0,10,10,0,10,23,0,23,23]
  | 31 => [31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31]
  | 32 => [32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32]
  | 33 => [0,37,11,0,11,11,0,37,11,0,11,11,0,37,11,0,11,37,0,37,11,0,11,37,0,37,11,0,37,37,0,37,11,0,37,37,0,37,11]
  | 34 => [34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34]
  | 35 => [35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35]
  | 36 => [0,25,25,0,25,25,0,25,25,0,25,25,0,25,38,0,25,38,0,25,38,0,25,38,0,25,38,0,38,38,0,38,38,0,38,38,0,38,38]
  | 37 => [37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37]
  | 38 => [38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38]
  | _ => []

def isCoprime39 (t1 t2 : Nat) : Bool :=
  !((Nat.beq (t1 % 3) 0 && Nat.beq (t2 % 3) 0) ||
    (Nat.beq (t1 % 13) 0 && Nat.beq (t2 % 13) 0))

theorem isCoprime39_of_gcd_one (t1 t2 : Nat)
    (hg : Nat.gcd (Nat.gcd t1 t2) 39 = 1) : isCoprime39 t1 t2 = true := by
  unfold isCoprime39
  by_cases h3 : t1 % 3 = 0 ∧ t2 % 3 = 0
  · have hd : 3 ∣ Nat.gcd (Nat.gcd t1 t2) 39 :=
      Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3.1) (Nat.dvd_of_mod_eq_zero h3.2)) (by decide)
    rw [hg] at hd; omega
  · by_cases h13 : t1 % 13 = 0 ∧ t2 % 13 = 0
    · have hd : 13 ∣ Nat.gcd (Nat.gcd t1 t2) 39 :=
        Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h13.1) (Nat.dvd_of_mod_eq_zero h13.2)) (by decide)
      rw [hg] at hd; omega
    · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff]
      constructor
      · by_cases ha : t1 % 3 = 0
        · right; exact beq_false_of_ne (fun hb => h3 ⟨ha, hb⟩)
        · left; exact beq_false_of_ne ha
      · by_cases ha : t1 % 13 = 0
        · right; exact beq_false_of_ne (fun hb => h13 ⟨ha, hb⟩)
        · left; exact beq_false_of_ne ha

def isUnit39 (u : Nat) : Bool :=
  Nat.blt u 39 && !(Nat.beq (u % 3) 0) && !(Nat.beq (u % 13) 0)

def checkDirPair (t1 t2 : Nat) : Bool :=
  if isCoprime39 t1 t2 then
    let di := (dirIdxRow t1).getD t2 99
    let u := (unitRow t1).getD t2 0
    let d := canonDirs.getD di (0, 0)
    Nat.blt di 56 &&
    isUnit39 u &&
    Nat.beq ((u * d.1) % 39) t1 &&
    Nat.beq ((u * d.2) % 39) t2
  else
    true

def checkDirRow (t1 : Nat) : Bool :=
  (List.range 39).all (fun t2 => checkDirPair t1 t2)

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

theorem all_rows_covered (t1 : Nat) (h : t1 < 39) : checkDirRow t1 = true := by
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
  | n + 39 => omega

theorem list_all_mem {α : Type} (p : α → Bool) :
    ∀ l : List α, l.all p = true → ∀ x ∈ l, p x = true
  | [], _, _, hx => nomatch hx
  | a :: as, h, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact h.1
    · exact list_all_mem p as h.2 x hxs

theorem checkDirPair_true (t1 t2 : Nat) (h1 : t1 < 39) (h2 : t2 < 39) :
    checkDirPair t1 t2 = true := by
  have hr := all_rows_covered t1 h1
  unfold checkDirRow at hr
  have hm : t2 ∈ List.range 39 := List.mem_range.mpr h2
  exact list_all_mem (fun k => checkDirPair t1 k) (List.range 39) hr t2 hm

theorem getD_mem {α : Type} [Inhabited α] :
    ∀ (l : List α) (i : Nat), i < l.length → l.getD i default ∈ l
  | [], i, h => by simp at h
  | a :: as, 0, _ => by simp [List.getD]
  | a :: as, i + 1, h => by
    simp only [List.length_cons] at h
    have ih := getD_mem as i (by omega)
    simpa [List.getD] using List.mem_cons_of_mem a ih

theorem gcd3_mod_39_eq (t1 t2 : Nat) :
    Nat.gcd (Nat.gcd (t1 % 39) (t2 % 39)) 39 = Nat.gcd (Nat.gcd t1 t2) 39 := by
  have helper : ∀ (x y : Nat), Nat.gcd (Nat.gcd (x % 39) y) 39 = Nat.gcd (Nat.gcd x y) 39 := by
    intro x y
    let gL := Nat.gcd (Nat.gcd (x % 39) y) 39
    let gR := Nat.gcd (Nat.gcd x y) 39
    have hd : ∀ (k : Nat), (k ∣ x % 39 ∧ k ∣ y ∧ k ∣ 39) ↔ (k ∣ x ∧ k ∣ y ∧ k ∣ 39) := by
      intro k
      have hdiv : 39 * (x / 39) + x % 39 = x := Nat.div_add_mod x 39
      constructor
      · rintro ⟨hx, hy, h39⟩
        refine ⟨?_, hy, h39⟩
        rw [← hdiv]
        exact Nat.dvd_add (Nat.dvd_trans h39 (Nat.dvd_mul_right 39 (x / 39))) hx
      · rintro ⟨hx, hy, h39⟩
        refine ⟨?_, hy, h39⟩
        rw [← hdiv] at hx
        exact (Nat.dvd_add_right (Nat.dvd_trans h39 (Nat.dvd_mul_right 39 (x / 39)))).mp hx
    apply Nat.dvd_antisymm
    · have h1 : gL ∣ x % 39 := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have h2 : gL ∣ y := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h3 : gL ∣ 39 := Nat.gcd_dvd_right _ _
      rcases (hd gL).mp ⟨h1, h2, h3⟩ with ⟨hx, hy, h39⟩
      exact Nat.dvd_gcd (Nat.dvd_gcd hx hy) h39
    · have h1 : gR ∣ x := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have h2 : gR ∣ y := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h3 : gR ∣ 39 := Nat.gcd_dvd_right _ _
      rcases (hd gR).mpr ⟨h1, h2, h3⟩ with ⟨hx, hy, h39⟩
      exact Nat.dvd_gcd (Nat.dvd_gcd hx hy) h39
  rw [helper t1 (t2 % 39), Nat.gcd_comm t1 (t2 % 39), helper t2 t1, Nat.gcd_comm t2 t1]

theorem canonDirs_length : canonDirs.length = 56 := rfl

theorem canonDirs_exhaustive (t1 t2 : Nat)
    (hg : Nat.gcd (Nat.gcd t1 t2) 39 = 1) :
    ∃ d ∈ canonDirs, ∃ u : Nat, u < 39 ∧
      (u * d.1) % 39 = t1 % 39 ∧ (u * d.2) % 39 = t2 % 39 := by
  have hm1 : t1 % 39 < 39 := Nat.mod_lt _ (by omega)
  have hm2 : t2 % 39 < 39 := Nat.mod_lt _ (by omega)
  have hgm : Nat.gcd (Nat.gcd (t1 % 39) (t2 % 39)) 39 = 1 := by
    rw [gcd3_mod_39_eq, hg]
  have hcp : isCoprime39 (t1 % 39) (t2 % 39) = true := isCoprime39_of_gcd_one _ _ hgm
  have hc := checkDirPair_true (t1 % 39) (t2 % 39) hm1 hm2
  unfold checkDirPair at hc
  simp only [hcp, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, isUnit39] at hc
  rcases hc with ⟨⟨⟨hdi, ⟨⟨hu_lt, _⟩, _⟩⟩, hd1⟩, hd2⟩
  refine ⟨canonDirs.getD ((dirIdxRow (t1 % 39)).getD (t2 % 39) 99) (0, 0), ?_, ?_⟩
  · exact getD_mem canonDirs ((dirIdxRow (t1 % 39)).getD (t2 % 39) 99) (by rw [canonDirs_length]; exact hdi)
  · exact ⟨(unitRow (t1 % 39)).getD (t2 % 39) 0, hu_lt, hd1, hd2⟩

theorem onTorusLine39_of_unit_mul (a b t1 t2 d1 d2 u : Nat)
    (hu1 : (u * d1) % 39 = t1 % 39) (hu2 : (u * d2) % 39 = t2 % 39)
    (p : Nat × Nat) (hp : onTorusLine39 a b t1 t2 p) :
    onTorusLine39 a b d1 d2 p := by
  rcases hp with ⟨w, hx, hy⟩
  refine ⟨w * u, ?_, ?_⟩
  · rw [hx, Nat.add_mod, Nat.mul_mod w t1, ← hu1, ← Nat.mul_mod w (u * d1), ← Nat.add_mod, Nat.mul_assoc]
  · rw [hy, Nat.add_mod, Nat.mul_mod w t2, ← hu2, ← Nat.mul_mod w (u * d2), ← Nat.add_mod, Nat.mul_assoc]

theorem int_key_eq_of_onTorusLine39 (a b t1 t2 : Nat) (p : Nat × Nat)
    (hp : onTorusLine39 a b t1 t2 p) :
    ((p.1 : Int) * (t2 : Int) - (p.2 : Int) * (t1 : Int)) % (39 : Int) =
    ((a : Int) * (t2 : Int) - (b : Int) * (t1 : Int)) % (39 : Int) := by
  rcases hp with ⟨w, hx, hy⟩
  have h1 : (((p.1 : Int) * (t2 : Int) - (p.2 : Int) * (t1 : Int)) % (39 : Int)) =
            ((((a + w * t1 : Nat) : Int) * (t2 : Int) - ((b + w * t2 : Nat) : Int) * (t1 : Int)) % (39 : Int)) := by
    rw [hx, hy]
    simp only [Int.natCast_emod]
    have h39 : ((39 : Nat) : Int) = (39 : Int) := rfl
    rw [h39]
    rw [Int.sub_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [Int.mul_emod (((b + w * t2 : Nat) : Int) % (39 : Int)), Int.emod_emod, ← Int.mul_emod, ← Int.sub_emod]
  have h2 : (((a + w * t1 : Nat) : Int) * (t2 : Int) - ((b + w * t2 : Nat) : Int) * (t1 : Int)) =
            ((a : Int) * (t2 : Int) - (b : Int) * (t1 : Int)) := by
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm (t1 : Int) (t2 : Int)]
    omega
  rw [h1, h2]

theorem lineKey_eq_of_onTorusLine39 (a b t1 t2 : Nat) (p : Nat × Nat)
    (hp : onTorusLine39 a b t1 t2 p) :
    lineKey t1 t2 p = lineKey t1 t2 (a, b) := by
  have hint := int_key_eq_of_onTorusLine39 a b t1 t2 p hp
  unfold lineKey
  have hmod : ∀ (x y : Nat),
      (((x * t2 + (39 - y % 39) * t1) % 39 : Nat) : Int) =
      ((x : Int) * (t2 : Int) - (y : Int) * (t1 : Int)) % (39 : Int) := by
    intro x y
    have hy : (y : Int) = ((y / 39 : Nat) : Int) * 39 + ((y % 39 : Nat) : Int) := by omega
    have hr : (y % 39 : Nat) < 39 := Nat.mod_lt _ (by omega)
    have h39 : ((39 - y % 39 : Nat) : Int) = 39 - ((y % 39 : Nat) : Int) := by omega
    have hrew : ((x * t2 + (39 - y % 39) * t1 : Nat) : Int) =
        ((x : Int) * (t2 : Int) - (y : Int) * (t1 : Int)) +
        39 * (((y / 39 : Nat) : Int) + 1) * (t1 : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, h39]
      rw [hy]
      rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_one, Int.add_mul]
      have hcomm : (39 : Int) * ((y / 39 : Nat) : Int) * (t1 : Int) =
                   ((y / 39 : Nat) : Int) * 39 * (t1 : Int) := by
        rw [Int.mul_comm (39 : Int)]
      omega
    have hstep : (((x * t2 + (39 - y % 39) * t1) % 39 : Nat) : Int) =
        ((x * t2 + (39 - y % 39) * t1 : Nat) : Int) % (39 : Int) :=
      Int.natCast_emod _ _
    rw [hstep, hrew]
    rw [Int.mul_assoc (39 : Int), Int.add_mul_emod_self_left]
  have hl := hmod p.1 p.2
  have hr := hmod a b
  have heq : (((p.1 * t2 + (39 - p.2 % 39) * t1) % 39 : Nat) : Int) =
             (((a * t2 + (39 - b % 39) * t1) % 39 : Nat) : Int) := by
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

theorem pts_length : pts.length = 27 := rfl
-- Historical numerical comparison to the OEIS-listed baseline, not a priority claim.
theorem pts_beats_published_by_1 : 26 + 1 = pts.length := rfl
theorem pts_in_bounds : pts.all (fun p => Nat.blt p.1 39 && Nat.blt p.2 39) = true := rfl
theorem pts_encoded_strictly_inc : isStrictlyInc ptsEncoded = true := rfl
theorem allDirsNoThree_true : allDirsNoThree = true := rfl

theorem pts_nodup : pts.Nodup := by
  have h1 : (pts.map (fun p : Nat × Nat => p.1 * 39 + p.2)).Nodup :=
    (pairwise_lt_of_isStrictlyInc ptsEncoded pts_encoded_strictly_inc).imp (fun hab => Nat.ne_of_lt hab)
  exact nodup_of_map (fun p : Nat × Nat => p.1 * 39 + p.2) pts h1

/-- END-TO-END PROP THEOREM for OEIS A400437 (n = 39, 27 points):
    For EVERY torus line with gcd(t1, t2, 39) = 1, no 3 distinct points of `pts` lie on it. -/
theorem a400437_n39_27_no_three_in_line :
    ∀ (a b t1 t2 : Nat), Nat.gcd (Nat.gcd t1 t2) 39 = 1 →
    ∀ p1 ∈ pts, ∀ p2 ∈ pts, ∀ p3 ∈ pts,
      p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      ¬ (onTorusLine39 a b t1 t2 p1 ∧ onTorusLine39 a b t1 t2 p2 ∧ onTorusLine39 a b t1 t2 p3) := by
  intro a b t1 t2 hg p1 hp1 p2 hp2 p3 hp3 h12 h13 h23 ⟨hl1, hl2, hl3⟩
  rcases canonDirs_exhaustive t1 t2 hg with ⟨d, hd_mem, u, _, hu1, hu2⟩
  have hc1 := onTorusLine39_of_unit_mul a b t1 t2 d.1 d.2 u hu1 hu2 p1 hl1
  have hc2 := onTorusLine39_of_unit_mul a b t1 t2 d.1 d.2 u hu1 hu2 p2 hl2
  have hc3 := onTorusLine39_of_unit_mul a b t1 t2 d.1 d.2 u hu1 hu2 p3 hl3
  have hk1 := lineKey_eq_of_onTorusLine39 a b d.1 d.2 p1 hc1
  have hk2 := lineKey_eq_of_onTorusLine39 a b d.1 d.2 p2 hc2
  have hk3 := lineKey_eq_of_onTorusLine39 a b d.1 d.2 p3 hc3
  have hdir : dirNoThree d.1 d.2 pts = true := by
    have hall := allDirsNoThree_true
    unfold allDirsNoThree at hall
    exact List.all_eq_true.mp hall d hd_mem
  unfold dirNoThree at hdir
  exact no_three_same_key_of_noTripleList (lineKey d.1 d.2) hdir
    p1 hp1 p2 hp2 p3 hp3 h12 h13 h23 ⟨hk1.trans hk2.symm, hk1.trans hk3.symm⟩

theorem a400437_n39_27_main :
    pts.length = 27 ∧
    pts.Nodup ∧
    pts.all (fun p => Nat.blt p.1 39 && Nat.blt p.2 39) = true ∧
    (∀ (a b t1 t2 : Nat), Nat.gcd (Nat.gcd t1 t2) 39 = 1 →
      ∀ p1 ∈ pts, ∀ p2 ∈ pts, ∀ p3 ∈ pts,
        p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
        ¬ (onTorusLine39 a b t1 t2 p1 ∧ onTorusLine39 a b t1 t2 p2 ∧ onTorusLine39 a b t1 t2 p3)) :=
  ⟨pts_length, pts_nodup, pts_in_bounds, a400437_n39_27_no_three_in_line⟩

end OEIS_A400437_N39
