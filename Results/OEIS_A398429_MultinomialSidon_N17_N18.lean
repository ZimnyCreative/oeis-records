/-
  OEIS A398429 (Multinomial Sidon Subset of B(17)):
  Constructive lower bound a(17) >= 96; OEIS listed a(17) >= 89 when checked on 2027-01-02.
  Lean 4 proof source; see README for reproduction and verification status.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace ZimnyCreative.Combinatorics.OEISA398429.N17

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Explicit 96 (value, partition) witness pairs in B(17). -/
def witness : List (Nat × List Nat) := [
  (1, [17]),
  (17, [16, 1]),
  (136, [15, 2]),
  (272, [15, 1, 1]),
  (680, [14, 3]),
  (2040, [14, 2, 1]),
  (4080, [14, 1, 1, 1]),
  (6188, [12, 5]),
  (9520, [13, 3, 1]),
  (14280, [13, 2, 2]),
  (19448, [10, 7]),
  (24310, [9, 8]),
  (28560, [13, 2, 1, 1]),
  (30940, [12, 4, 1]),
  (57120, [13, 1, 1, 1, 1]),
  (74256, [11, 5, 1]),
  (123760, [12, 3, 1, 1]),
  (136136, [10, 6, 1]),
  (218790, [8, 8, 1]),
  (247520, [11, 3, 3]),
  (742560, [12, 1, 1, 1, 1, 1]),
  (816816, [10, 5, 1, 1]),
  (875160, [8, 7, 2]),
  (1113840, [11, 2, 2, 2]),
  (1701700, [9, 4, 4]),
  (1750320, [8, 7, 1, 1]),
  (2227680, [11, 2, 2, 1, 1]),
  (2333760, [7, 7, 3]),
  (3063060, [8, 5, 4]),
  (4455360, [11, 2, 1, 1, 1, 1]),
  (4900896, [7, 5, 5]),
  (5717712, [6, 6, 5]),
  (7001280, [7, 7, 2, 1]),
  (8910720, [11, 1, 1, 1, 1, 1, 1]),
  (14002560, [7, 7, 1, 1, 1]),
  (18378360, [8, 5, 2, 2]),
  (20420400, [9, 4, 2, 1, 1]),
  (27227200, [9, 3, 3, 1, 1]),
  (34306272, [6, 5, 5, 1]),
  (36756720, [8, 5, 2, 1, 1]),
  (57177120, [6, 6, 3, 2]),
  (81681600, [9, 3, 2, 1, 1, 1]),
  (91891800, [8, 4, 2, 2, 1]),
  (102918816, [5, 5, 5, 2]),
  (114354240, [6, 6, 3, 1, 1]),
  (205837632, [5, 5, 5, 1, 1]),
  (245044800, [9, 2, 2, 1, 1, 1, 1]),
  (326726400, [7, 3, 3, 3, 1]),
  (367567200, [8, 4, 1, 1, 1, 1, 1]),
  (686125440, [6, 6, 1, 1, 1, 1, 1]),
  (735134400, [8, 3, 2, 1, 1, 1, 1]),
  (1072071000, [4, 4, 4, 4, 1]),
  (1286485200, [5, 4, 4, 2, 2]),
  (1960358400, [7, 3, 3, 1, 1, 1, 1]),
  (2144142000, [4, 4, 4, 3, 2]),
  (3087564480, [5, 5, 2, 2, 2, 1]),
  (4116752640, [6, 5, 1, 1, 1, 1, 1, 1]),
  (4410806400, [8, 2, 1, 1, 1, 1, 1, 1, 1]),
  (6175128960, [5, 5, 2, 2, 1, 1, 1]),
  (6432426000, [4, 4, 4, 2, 2, 1]),
  (8821612800, [8, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (11435424000, [4, 3, 3, 3, 3, 1]),
  (12350257920, [5, 5, 2, 1, 1, 1, 1, 1]),
  (13722508800, [6, 3, 3, 1, 1, 1, 1, 1]),
  (17643225600, [7, 2, 2, 1, 1, 1, 1, 1, 1]),
  (22870848000, [3, 3, 3, 3, 3, 2]),
  (24700515840, [5, 5, 1, 1, 1, 1, 1, 1, 1]),
  (35286451200, [7, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  (38594556000, [4, 4, 2, 2, 2, 2, 1]),
  (41167526400, [6, 3, 2, 1, 1, 1, 1, 1, 1]),
  (45741696000, [3, 3, 3, 3, 3, 1, 1]),
  (51459408000, [4, 4, 3, 2, 1, 1, 1, 1]),
  (70572902400, [7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (77189112000, [4, 4, 2, 2, 2, 1, 1, 1]),
  (92626934400, [5, 2, 2, 2, 2, 2, 1, 1]),
  (137225088000, [3, 3, 3, 3, 2, 1, 1, 1]),
  (185253868800, [5, 2, 2, 2, 2, 1, 1, 1, 1]),
  (231567336000, [4, 2, 2, 2, 2, 2, 2, 1]),
  (274450176000, [3, 3, 3, 3, 1, 1, 1, 1, 1]),
  (494010316800, [6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (823350528000, [3, 3, 3, 2, 1, 1, 1, 1, 1, 1]),
  (926269344000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1]),
  (1482030950400, [5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (1646701056000, [3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]),
  (1852538688000, [4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  (2964061900800, [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (4940103168000, [3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (5557616064000, [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]),
  (9880206336000, [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (11115232128000, [2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  (22230464256000, [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (44460928512000, [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (59281238016000, [3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (88921857024000, [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (177843714048000, [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (355687428096000, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
]

def vals : List Nat := witness.map Prod.fst

/-- Check every partition is a valid positive integer partition of 17 yielding its multinomial value. -/
def validMultinomial (entry : Nat × List Nat) : Bool :=
  let v := entry.1
  let p := entry.2
  let denom := listProd (p.map fact)
  let fn := fact 17
  Nat.beq (listSum p) 17 && p.all (fun k => Nat.ble 1 k) && Nat.blt 0 denom && Nat.beq (fn % denom) 0 && Nat.beq (fn / denom) v

def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictlyInc (b :: rest)

def pairSumsFrom (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => (x + y) :: pairSumsFrom x ys

def allPairSums : List Nat → List Nat
  | [] => []
  | x :: xs => pairSumsFrom x (x :: xs) ++ allPairSums xs

def mergeGo (x : Nat) (xs : List Nat) (recXs : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: xs
  | y :: ys =>
    match Nat.ble x y with
    | true => x :: recXs (y :: ys)
    | false => y :: mergeGo x xs recXs ys

def mergeNat : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeGo x xs (mergeNat xs) ys

def mergePairs : List (List Nat) → List (List Nat)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeNat a b :: mergePairs rest

def mergeAll (fuel : Nat) (ls : List (List Nat)) : List Nat :=
  match fuel, ls with
  | _, [] => []
  | _, [a] => a
  | 0, a :: rest => a ++ rest.flatten
  | f + 1, a :: b :: rest => mergeAll f (mergePairs (a :: b :: rest))

def bsort (l : List Nat) : List Nat :=
  mergeAll 14 (l.map (fun x => [x]))

theorem mergeGo_perm (x : Nat) (xs : List Nat) (recXs : List Nat → List Nat)
    (hrec : ∀ ys, List.Perm (xs ++ ys) (recXs ys)) :
    ∀ ys, List.Perm ((x :: xs) ++ ys) (mergeGo x xs recXs ys)
  | [] => by simp [mergeGo]
  | y :: ys => by
    unfold mergeGo
    cases Nat.ble x y
    · have ih := mergeGo_perm x xs recXs hrec ys
      have hmid : List.Perm ((x :: xs) ++ y :: ys) (y :: ((x :: xs) ++ ys)) := List.perm_middle
      exact hmid.trans (List.Perm.cons y ih)
    · exact List.Perm.cons x (hrec (y :: ys))

theorem mergeNat_perm : ∀ xs ys, List.Perm (xs ++ ys) (mergeNat xs ys)
  | [], ys => by simp [mergeNat]
  | x :: xs, ys => mergeGo_perm x xs (mergeNat xs) (mergeNat_perm xs) ys

theorem mergePairs_perm : ∀ ls, List.Perm ls.flatten (mergePairs ls).flatten
  | [] => by simp [mergePairs]
  | [a] => by simp [mergePairs]
  | a :: b :: rest => by
    simp only [mergePairs, List.flatten_cons]
    rw [← List.append_assoc]
    exact (mergeNat_perm a b).append (mergePairs_perm rest)

theorem mergeAll_perm : ∀ fuel ls, List.Perm ls.flatten (mergeAll fuel ls)
  | _, [] => by simp [mergeAll]
  | _, [a] => by simp [mergeAll]
  | 0, a :: b :: rest => by simp [mergeAll]
  | f + 1, a :: b :: rest => by
    simp only [mergeAll]
    exact (mergePairs_perm (a :: b :: rest)).trans (mergeAll_perm f (mergePairs (a :: b :: rest)))

theorem flatten_map_singleton : ∀ l : List Nat, (l.map (fun x => [x])).flatten = l
  | [] => rfl
  | x :: xs => by simp [flatten_map_singleton xs]

theorem bsort_perm (l : List Nat) : List.Perm l (bsort l) := by
  unfold bsort
  have h := mergeAll_perm 14 (l.map (fun x => [x]))
  rwa [flatten_map_singleton] at h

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

theorem nodup_of_isStrictlyInc (l : List Nat) (h : isStrictlyInc l = true) : l.Nodup := by
  exact (pairwise_lt_of_isStrictlyInc l h).imp (fun hab => Nat.ne_of_lt hab)

theorem witness_length : vals.length = 96 := rfl

-- Historical numerical comparison to the OEIS-listed baseline, not a priority claim.
theorem witness_beats_published : 89 < vals.length := by decide

theorem witness_all_in_Bn : witness.all validMultinomial = true := rfl

theorem vals_strictly_inc : isStrictlyInc vals = true := rfl

theorem vals_nodup : vals.Nodup := nodup_of_isStrictlyInc vals vals_strictly_inc

theorem sorted_pairSums_strictly_inc : isStrictlyInc (bsort (allPairSums vals)) = true := rfl

/-- Main Sidon Theorem: all pairwise sums x + y (x <= y) of `vals` are pairwise distinct. -/
theorem vals_is_sidon : (allPairSums vals).Nodup := by
  have hnodup := nodup_of_isStrictlyInc (bsort (allPairSums vals)) sorted_pairSums_strictly_inc
  exact (bsort_perm (allPairSums vals)).nodup_iff.mpr hnodup

end ZimnyCreative.Combinatorics.OEISA398429.N17

-- ============================================================================

/-
  OEIS A398429 (Multinomial Sidon Subset of B(18)):
  Constructive lower bound a(18) >= 119; the OEIS-listed a(17) >= 89 and
  unit-step lower-bound inequality imply a(18) >= 90 (checked 2027-01-02).
  Lean 4 proof source; see README for reproduction and verification status.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace ZimnyCreative.Combinatorics.OEISA398429.N18

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

/-- Explicit 119 (value, partition) witness pairs in B(18). -/
def witness : List (Nat × List Nat) := [
  (1, [18]),
  (18, [17, 1]),
  (153, [16, 2]),
  (306, [16, 1, 1]),
  (816, [15, 3]),
  (2448, [15, 2, 1]),
  (3060, [14, 4]),
  (4896, [15, 1, 1, 1]),
  (8568, [13, 5]),
  (18360, [14, 2, 2]),
  (18564, [12, 6]),
  (36720, [14, 2, 1, 1]),
  (43758, [10, 8]),
  (48620, [9, 9]),
  (73440, [14, 1, 1, 1, 1]),
  (85680, [13, 3, 2]),
  (171360, [13, 3, 1, 1]),
  (278460, [12, 4, 2]),
  (350064, [10, 7, 1]),
  (371280, [12, 3, 3]),
  (437580, [9, 8, 1]),
  (514080, [13, 2, 1, 1, 1]),
  (668304, [11, 5, 2]),
  (1028160, [13, 1, 1, 1, 1, 1]),
  (1225224, [10, 6, 2]),
  (1336608, [11, 5, 1, 1]),
  (1670760, [12, 2, 2, 2]),
  (1969110, [8, 8, 2]),
  (2450448, [10, 6, 1, 1]),
  (3938220, [8, 8, 1, 1]),
  (4084080, [9, 6, 3]),
  (4455360, [11, 3, 3, 1]),
  (5250960, [8, 7, 3]),
  (9189180, [8, 6, 4]),
  (11027016, [8, 5, 5]),
  (15752880, [8, 7, 2, 1]),
  (18378360, [10, 4, 2, 2]),
  (20049120, [11, 2, 2, 2, 1]),
  (26732160, [11, 3, 1, 1, 1, 1]),
  (30630600, [9, 4, 4, 1]),
  (40098240, [11, 2, 2, 1, 1, 1]),
  (42007680, [7, 7, 3, 1]),
  (63011520, [7, 7, 2, 2]),
  (80196480, [11, 2, 1, 1, 1, 1, 1]),
  (81681600, [9, 3, 3, 3]),
  (88216128, [7, 5, 5, 1]),
  (102918816, [6, 6, 5, 1]),
  (126023040, [7, 7, 2, 1, 1]),
  (160392960, [11, 1, 1, 1, 1, 1, 1, 1]),
  (245044800, [9, 3, 3, 2, 1]),
  (252046080, [7, 7, 1, 1, 1, 1]),
  (308756448, [6, 5, 5, 2]),
  (343062720, [6, 6, 3, 3]),
  (490089600, [9, 3, 3, 1, 1, 1]),
  (617512896, [6, 5, 5, 1, 1]),
  (643242600, [6, 4, 4, 4]),
  (771891120, [5, 5, 4, 4]),
  (827026200, [8, 4, 2, 2, 2]),
  (1029188160, [6, 6, 3, 2, 1]),
  (1764322560, [10, 1, 1, 1, 1, 1, 1, 1, 1]),
  (1852538688, [5, 5, 5, 2, 1]),
  (2646483840, [7, 5, 2, 2, 1, 1]),
  (2940537600, [9, 3, 1, 1, 1, 1, 1, 1]),
  (3705077376, [5, 5, 5, 1, 1, 1]),
  (4962157200, [8, 2, 2, 2, 2, 2]),
  (5292967680, [7, 5, 2, 1, 1, 1, 1]),
  (5881075200, [7, 3, 3, 3, 1, 1]),
  (6861254400, [6, 3, 3, 3, 3]),
  (7718911200, [6, 4, 4, 2, 1, 1]),
  (9648639000, [4, 4, 4, 4, 2]),
  (9924314400, [8, 2, 2, 2, 2, 1, 1]),
  (17643225600, [9, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (19297278000, [4, 4, 4, 4, 1, 1]),
  (23156733600, [6, 4, 2, 2, 2, 2]),
  (35286451200, [7, 3, 3, 1, 1, 1, 1, 1]),
  (51459408000, [4, 4, 3, 3, 3, 1]),
  (57891834000, [4, 4, 4, 2, 2, 2]),
  (74101547520, [6, 5, 1, 1, 1, 1, 1, 1, 1]),
  (79394515200, [8, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  (102918816000, [4, 3, 3, 3, 3, 2]),
  (111152321280, [5, 5, 2, 2, 1, 1, 1, 1]),
  (137225088000, [3, 3, 3, 3, 3, 3]),
  (138940401600, [6, 2, 2, 2, 2, 2, 2]),
  (158789030400, [8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (205837632000, [4, 3, 3, 3, 3, 1, 1]),
  (222304642560, [5, 5, 2, 1, 1, 1, 1, 1, 1]),
  (247005158400, [6, 3, 3, 1, 1, 1, 1, 1, 1]),
  (317578060800, [7, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
  (347351004000, [4, 4, 2, 2, 2, 2, 2]),
  (411675264000, [3, 3, 3, 3, 3, 2, 1]),
  (444609285120, [5, 5, 1, 1, 1, 1, 1, 1, 1, 1]),
  (694702008000, [4, 4, 2, 2, 2, 2, 1, 1]),
  (741015475200, [6, 3, 2, 1, 1, 1, 1, 1, 1, 1]),
  (926269344000, [4, 4, 3, 2, 1, 1, 1, 1, 1]),
  (1270312243200, [7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (1667284819200, [5, 2, 2, 2, 2, 2, 1, 1, 1]),
  (2084106024000, [4, 2, 2, 2, 2, 2, 2, 2]),
  (2470051584000, [3, 3, 3, 3, 2, 1, 1, 1, 1]),
  (3334569638400, [5, 2, 2, 2, 2, 1, 1, 1, 1, 1]),
  (4168212048000, [4, 2, 2, 2, 2, 2, 2, 1, 1]),
  (4940103168000, [3, 3, 3, 3, 1, 1, 1, 1, 1, 1]),
  (8892185702400, [6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (12504636144000, [2, 2, 2, 2, 2, 2, 2, 2, 2]),
  (14820309504000, [3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]),
  (16672848192000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]),
  (26676557107200, [5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (29640619008000, [3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (33345696384000, [4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  (53353114214400, [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (88921857024000, [3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (100037089152000, [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]),
  (177843714048000, [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (200074178304000, [2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]),
  (400148356608000, [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (533531142144000, [3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (800296713216000, [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (1600593426432000, [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (3201186852864000, [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (6402373705728000, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
]

def vals : List Nat := witness.map Prod.fst

/-- Check every partition is a valid positive integer partition of 18 yielding its multinomial value. -/
def validMultinomial (entry : Nat × List Nat) : Bool :=
  let v := entry.1
  let p := entry.2
  let denom := listProd (p.map fact)
  let fn := fact 18
  Nat.beq (listSum p) 18 && p.all (fun k => Nat.ble 1 k) && Nat.blt 0 denom && Nat.beq (fn % denom) 0 && Nat.beq (fn / denom) v

def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictlyInc (b :: rest)

def pairSumsFrom (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => (x + y) :: pairSumsFrom x ys

def allPairSums : List Nat → List Nat
  | [] => []
  | x :: xs => pairSumsFrom x (x :: xs) ++ allPairSums xs

def mergeGo (x : Nat) (xs : List Nat) (recXs : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: xs
  | y :: ys =>
    match Nat.ble x y with
    | true => x :: recXs (y :: ys)
    | false => y :: mergeGo x xs recXs ys

def mergeNat : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeGo x xs (mergeNat xs) ys

def mergePairs : List (List Nat) → List (List Nat)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeNat a b :: mergePairs rest

def mergeAll (fuel : Nat) (ls : List (List Nat)) : List Nat :=
  match fuel, ls with
  | _, [] => []
  | _, [a] => a
  | 0, a :: rest => a ++ rest.flatten
  | f + 1, a :: b :: rest => mergeAll f (mergePairs (a :: b :: rest))

def bsort (l : List Nat) : List Nat :=
  mergeAll 14 (l.map (fun x => [x]))

theorem mergeGo_perm (x : Nat) (xs : List Nat) (recXs : List Nat → List Nat)
    (hrec : ∀ ys, List.Perm (xs ++ ys) (recXs ys)) :
    ∀ ys, List.Perm ((x :: xs) ++ ys) (mergeGo x xs recXs ys)
  | [] => by simp [mergeGo]
  | y :: ys => by
    unfold mergeGo
    cases Nat.ble x y
    · have ih := mergeGo_perm x xs recXs hrec ys
      have hmid : List.Perm ((x :: xs) ++ y :: ys) (y :: ((x :: xs) ++ ys)) := List.perm_middle
      exact hmid.trans (List.Perm.cons y ih)
    · exact List.Perm.cons x (hrec (y :: ys))

theorem mergeNat_perm : ∀ xs ys, List.Perm (xs ++ ys) (mergeNat xs ys)
  | [], ys => by simp [mergeNat]
  | x :: xs, ys => mergeGo_perm x xs (mergeNat xs) (mergeNat_perm xs) ys

theorem mergePairs_perm : ∀ ls, List.Perm ls.flatten (mergePairs ls).flatten
  | [] => by simp [mergePairs]
  | [a] => by simp [mergePairs]
  | a :: b :: rest => by
    simp only [mergePairs, List.flatten_cons]
    rw [← List.append_assoc]
    exact (mergeNat_perm a b).append (mergePairs_perm rest)

theorem mergeAll_perm : ∀ fuel ls, List.Perm ls.flatten (mergeAll fuel ls)
  | _, [] => by simp [mergeAll]
  | _, [a] => by simp [mergeAll]
  | 0, a :: b :: rest => by simp [mergeAll]
  | f + 1, a :: b :: rest => by
    simp only [mergeAll]
    exact (mergePairs_perm (a :: b :: rest)).trans (mergeAll_perm f (mergePairs (a :: b :: rest)))

theorem flatten_map_singleton : ∀ l : List Nat, (l.map (fun x => [x])).flatten = l
  | [] => rfl
  | x :: xs => by simp [flatten_map_singleton xs]

theorem bsort_perm (l : List Nat) : List.Perm l (bsort l) := by
  unfold bsort
  have h := mergeAll_perm 14 (l.map (fun x => [x]))
  rwa [flatten_map_singleton] at h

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

theorem nodup_of_isStrictlyInc (l : List Nat) (h : isStrictlyInc l = true) : l.Nodup := by
  exact (pairwise_lt_of_isStrictlyInc l h).imp (fun hab => Nat.ne_of_lt hab)

theorem witness_length : vals.length = 119 := rfl

-- Historical numerical comparison to 85 retained for compatibility.
-- The OEIS-implied baseline checked on 2027-01-02 is at least 90. This lemma establishes
-- only its displayed inequality, not publication priority.
theorem witness_beats_published : 85 < vals.length := by decide

theorem witness_all_in_Bn : witness.all validMultinomial = true := rfl

theorem vals_strictly_inc : isStrictlyInc vals = true := rfl

theorem vals_nodup : vals.Nodup := nodup_of_isStrictlyInc vals vals_strictly_inc

theorem sorted_pairSums_strictly_inc : isStrictlyInc (bsort (allPairSums vals)) = true := rfl

/-- Main Sidon Theorem: all pairwise sums x + y (x <= y) of `vals` are pairwise distinct. -/
theorem vals_is_sidon : (allPairSums vals).Nodup := by
  have hnodup := nodup_of_isStrictlyInc (bsort (allPairSums vals)) sorted_pairSums_strictly_inc
  exact (bsort_perm (allPairSums vals)).nodup_iff.mpr hnodup

end ZimnyCreative.Combinatorics.OEISA398429.N18
