import Init

/-!
# Eventual periodicity in two-heap MINNIE

The two coordinates are labelled. A zero heap is discarded, leaving ordinary
one-heap Nim. With both coordinates positive, each move subtracts between one
and the smaller heap size from exactly one coordinate.
-/

namespace Minnie

private def gap (k : Nat) (xs : List Nat) : Nat :=
  if h : k ∈ xs then gap (k + 1) (xs.erase k) else k
termination_by xs.length
decreasing_by
  have := List.length_erase_of_mem h
  have := List.length_pos_of_mem h
  omega

private theorem gap_spec (k : Nat) (xs : List Nat) :
    k ≤ gap k xs ∧ gap k xs ≤ k + xs.length ∧ gap k xs ∉ xs ∧
    ∀ t, k ≤ t → t < gap k xs → t ∈ xs := by
  rw [gap]
  split
  next h =>
    obtain ⟨lo, hi, absent, below⟩ := gap_spec (k + 1) (xs.erase k)
    have := List.length_erase_of_mem h
    have := List.length_pos_of_mem h
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hx
      exact absent ((List.mem_erase_of_ne (by omega)).2 hx)
    · intro t ht hlt
      by_cases he : t = k
      · simpa [he] using h
      · exact List.mem_of_mem_erase (below t (by omega) hlt)
  next h => exact ⟨Nat.le_refl _, by omega, h, by omega⟩
termination_by xs.length
decreasing_by
  have hk : k ∈ xs := by assumption
  have := List.length_erase_of_mem hk
  have := List.length_pos_of_mem hk
  omega

/-- The least nonnegative integer missing from a list of option values. -/
def mex (xs : List Nat) : Nat := gap 0 xs

theorem mex_le (xs : List Nat) : mex xs ≤ xs.length := by
  simpa [mex] using (gap_spec 0 xs).2.1

theorem mex_absent (xs : List Nat) : mex xs ∉ xs :=
  (gap_spec 0 xs).2.2.1

private theorem below_mex {x : Nat} {xs : List Nat} (h : x < mex xs) : x ∈ xs :=
  (gap_spec 0 xs).2.2.2 x (Nat.zero_le _) h

/-- A proposed mex can be checked without evaluating the recursive definition. -/
theorem mex_of_spec {v : Nat} {xs : List Nat} (absent : v ∉ xs)
    (present : ∀ t, t < v → t ∈ xs) : mex xs = v := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun h => absent (below_mex h))
  · exact Nat.le_of_not_gt (fun h => mex_absent xs (present _ h))

private theorem mex_ext {xs ys : List Nat} (h : ∀ t, t ∈ xs ↔ t ∈ ys) :
    mex xs = mex ys := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro hh
    exact mex_absent ys ((h _).1 (below_mex hh))
  · apply Nat.le_of_not_gt
    intro hh
    exact mex_absent xs ((h _).2 (below_mex hh))

private theorem mex_cons_large {x : Nat} {xs : List Nat} (hx : xs.length < x) :
    mex (x :: xs) = mex xs := by
  have hlt : mex xs < x := Nat.lt_of_le_of_lt (mex_le xs) hx
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have hm := below_mex h
    simp only [List.mem_cons] at hm
    rcases hm with he | hm
    · omega
    · exact mex_absent xs hm
  · apply Nat.le_of_not_gt
    intro h
    exact mex_absent _ (List.mem_cons_of_mem _ (below_mex h))

/-- The Sprague–Grundy function, by recursion on the total number of tokens.
The index enumerates the sizes *left* in the chosen heap. -/
def grundy (r n : Nat) : Nat :=
  if r = 0 then n else if n = 0 then r else
    let m := min r n
    mex ((List.ofFn fun i : Fin m => grundy (r - m + i.val) n) ++
         (List.ofFn fun i : Fin m => grundy r (n - m + i.val)))
termination_by r + n
decreasing_by all_goals have := i.isLt; omega

@[simp] theorem zero_row (n : Nat) : grundy 0 n = n := by rw [grundy]; simp
@[simp] theorem zero_column (r : Nat) : grundy r 0 = r := by
  rw [grundy]; split <;> simp_all

/-- The numeric boundary is exactly the mex over all legal one-heap moves. -/
theorem one_heap_rule (n : Nat) :
    grundy 0 n = mex ((List.range n).map (grundy 0)) := by
  have he : grundy 0 = id := funext zero_row
  rw [zero_row, he, List.map_id_fun]
  symm
  exact mex_of_spec (by simp) (fun _ h => List.mem_range.mpr h)

theorem positive_rule {r n : Nat} (hr : 0 < r) (hn : 0 < n) :
    grundy r n =
      mex ((List.ofFn fun i : Fin (min r n) => grundy (r - min r n + i.val) n) ++
           (List.ofFn fun i : Fin (min r n) => grundy r (n - min r n + i.val))) := by
  rw [grundy]; simp [Nat.ne_of_gt hr, Nat.ne_of_gt hn]

theorem symmetry (r n : Nat) : grundy r n = grundy n r := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases hn : n = 0
  · simp [hn]
  rw [positive_rule (by omega : 0 < r) (by omega : 0 < n),
      positive_rule (by omega : 0 < n) (by omega : 0 < r), Nat.min_comm n r]
  apply mex_ext
  intro t
  simp only [List.mem_append, List.mem_ofFn]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · right; exact ⟨i, (symmetry (r - min r n + i.val) n).symm.trans hi⟩
    · left; exact ⟨i, (symmetry r (n - min r n + i.val)).symm.trans hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · right; exact ⟨i, (symmetry r (n - min r n + i.val)).trans hi⟩
    · left; exact ⟨i, (symmetry (r - min r n + i.val) n).trans hi⟩
termination_by r + n
decreasing_by all_goals have := i.isLt; omega

/-- Past the threshold, the option that empties the first heap is too
large to affect the mex. No zero-indexed row occurs on the right. -/
theorem tail_rule (s n : Nat) (hn : 2 * (s + 1) ≤ n) :
    grundy (s + 1) n =
      mex ((List.ofFn fun i : Fin s => grundy (i.val + 1) n) ++
           (List.ofFn fun i : Fin (s + 1) => grundy (s + 1) (n - (s + 1) + i.val))) := by
  rw [positive_rule (by omega) (by omega), Nat.min_eq_left (by omega : s + 1 ≤ n)]
  simp only [Nat.sub_self, Nat.zero_add]
  rw [List.ofFn_succ (f := fun i : Fin (s + 1) => grundy i.val n)]
  simp only [Fin.val_zero, Fin.val_succ, zero_row, List.cons_append]
  apply mex_cons_large
  simp only [List.length_append, List.length_ofFn]
  omega

theorem tail_bound (s n : Nat) (hn : 2 * (s + 1) ≤ n) :
    grundy (s + 1) n < 2 * (s + 1) := by
  rw [tail_rule s n hn]
  refine Nat.lt_of_le_of_lt (mex_le _) ?_
  simp only [List.length_append, List.length_ofFn]
  omega

/-- A row remembers only its last r entries, both windows ending at the
specified columns. The rows start at 1, since row 0 is unbounded. -/
def Agree (w n m : Nat) : Prop :=
  ∀ r, 0 < r → r ≤ w → ∀ d, d < r → grundy r (n - d) = grundy r (m - d)

private theorem next_values {w n m : Nat} (hn : 2*w ≤ n) (hm : 2*w ≤ m)
    (h : Agree w n m) (r : Nat) (hr : 0 < r) (hw : r ≤ w) :
    grundy r (n+1) = grundy r (m+1) := by
  cases r with
  | zero => omega
  | succ s =>
    rw [tail_rule s (n+1) (by omega), tail_rule s (m+1) (by omega)]
    congr 2
    · apply congrArg List.ofFn
      funext i
      exact next_values hn hm h (i.val+1) (by omega) (by have := i.isLt; omega)
    · apply congrArg List.ofFn
      funext i
      have hi := i.isLt
      have he := h (s+1) (by omega) hw (s-i.val) (by omega)
      rwa [show n+1-(s+1)+i.val = n-(s-i.val) by omega,
           show m+1-(s+1)+i.val = m-(s-i.val) by omega]
termination_by r
decreasing_by have := i.isLt; omega

theorem advance {w n m : Nat} (hn : 2*w ≤ n) (hm : 2*w ≤ m)
    (h : Agree w n m) : Agree w (n+1) (m+1) := by
  intro r hr hw d hd
  cases d with
  | zero => simpa using next_values hn hm h r hr hw
  | succ e => simpa using h r hr hw e (by omega)

theorem propagate {w n m : Nat} (hn : 2*w ≤ n) (hm : 2*w ≤ m)
    (h : Agree w n m) (k : Nat) : Agree w (n+k) (m+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    exact advance (Nat.le_trans hn (Nat.le_add_right n k))
      (Nat.le_trans hm (Nat.le_add_right m k)) ih

private def rowWindow (r n : Nat) : List Nat :=
  List.ofFn fun d : Fin r => grundy r (n-d.val)

private def window : Nat → Nat → List (List Nat)
  | 0, _ => []
  | w+1, n => rowWindow (w+1) n :: window w n

private theorem agree_of_window {w n m : Nat} (he : window w n = window w m) :
    Agree w n m := by
  intro r hr hw
  induction w with
  | zero => omega
  | succ w ih =>
    have hh := List.cons.inj he
    by_cases eq : r = w+1
    · subst r
      intro d hd
      have helem := congrArg (fun l : List Nat => l[d]?) hh.1
      simpa only [rowWindow, List.getElem?_ofFn, dif_pos hd, Option.some.injEq] using helem
    · exact ih hh.2 (by omega)

private def words (a : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range a).flatMap fun v => (words a k).map (v :: ·)

private theorem mem_words {a : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x < a) :
    xs ∈ words a xs.length := by
  induction xs with
  | nil => simp [words]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    refine ⟨x, List.mem_range.mpr (h x (by simp)), List.mem_map.mpr ?_⟩
    exact ⟨xs, ih (fun y hy => h y (by simp [hy])), rfl⟩

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β)
    (b : Nat) (h : ∀ x, (f x).length = b) :
    (xs.flatMap f).length = xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, h, Nat.succ_mul, Nat.add_comm]

private theorem words_length (a k : Nat) : (words a k).length = a^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    simp only [words]
    rw [flat_length _ _ (a^k) (by intro v; simpa using ih)]
    simp [Nat.pow_succ, Nat.mul_comm]

private def inventory : Nat → List (List (List Nat))
  | 0 => [[]]
  | w+1 => (words (2*(w+1)) (w+1)).flatMap fun row =>
      (inventory w).map (row :: ·)

/-- An explicit upper bound for the number of tail states in a strip. -/
def stateBound : Nat → Nat
  | 0 => 1
  | w+1 => (2*(w+1))^(w+1) * stateBound w

private theorem inventory_length (w : Nat) : (inventory w).length = stateBound w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [inventory, stateBound]
    rw [flat_length _ _ (stateBound w) (by intro row; simpa using ih), words_length]

private theorem window_mem (w n : Nat) (hn : 3*w ≤ n) : window w n ∈ inventory w := by
  induction w with
  | zero => simp [window, inventory]
  | succ w ih =>
    apply List.mem_flatMap.mpr
    refine ⟨rowWindow (w+1) n, ?_, List.mem_map.mpr ⟨window w n, ih (by omega), rfl⟩⟩
    have allSmall : ∀ x ∈ rowWindow (w+1) n, x < 2*(w+1) := by
      intro x hx
      obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hx
      exact tail_bound w _ (by have := d.isLt; omega)
    simpa [rowWindow] using mem_words _ allSmall

private theorem collision {α : Type} [DecidableEq α] (xs : List α) (f : Nat → α)
    (h : ∀ i, i ≤ xs.length → f i ∈ xs) :
    ∃ i j, i < j ∧ j ≤ xs.length ∧ f i = f j := by
  classical
  by_cases hit : ∃ j, j < xs.length ∧ f (j+1) = f 0
  · obtain ⟨j, hj, he⟩ := hit
    exact ⟨0, j+1, by omega, by omega, he.symm⟩
  · have hz := h 0 (Nat.zero_le _)
    have hl := List.length_erase_of_mem hz
    have hpos := List.length_pos_of_mem hz
    have rest : ∀ i, i ≤ (xs.erase (f 0)).length → f (i+1) ∈ xs.erase (f 0) := by
      intro i hi
      have hne : f (i+1) ≠ f 0 := fun he => hit ⟨i, by omega, he⟩
      exact (List.mem_erase_of_ne hne).2 (h _ (by omega))
    obtain ⟨i, j, hij, hj, he⟩ := collision (xs.erase (f 0)) (fun i => f (i+1)) rest
    exact ⟨i+1, j+1, by omega, by omega, he⟩
termination_by xs.length
decreasing_by
  have hz := h 0 (Nat.zero_le _)
  have := List.length_erase_of_mem hz
  have := List.length_pos_of_mem hz
  omega

/-- One onset and one positive period work for every positive row of the strip.
The second occurrence of the state lies within the displayed explicit bound. -/
theorem strip_periodicity (w : Nat) :
    ∃ N p : Nat, 0 < p ∧ N+p ≤ 3*w + stateBound w ∧
      ∀ r, 0 < r → r ≤ w → ∀ n, N ≤ n → grundy r (n+p) = grundy r n := by
  obtain ⟨i, j, hij, hj, eq⟩ :=
    collision (inventory w) (fun k => window w (3*w+k))
      (fun k _ => window_mem w _ (by omega))
  rw [inventory_length] at hj
  refine ⟨3*w+i, j-i, by omega, by omega, ?_⟩
  intro r hr hw n hn
  have a := propagate (w := w) (n := 3*w+i) (m := 3*w+j) (by omega) (by omega)
    (agree_of_window eq) (n-(3*w+i)) r hr hw 0 hr
  simp only [Nat.sub_zero] at a
  rw [show 3*w+i+(n-(3*w+i)) = n by omega,
      show 3*w+j+(n-(3*w+i)) = n+(j-i) by omega] at a
  exact a.symm

def EventuallyPeriodic (f : Nat → Nat) : Prop :=
  ∃ N p : Nat, 0 < p ∧ ∀ n, N ≤ n → f (n+p) = f n

theorem rows_and_columns (r : Nat) :
    (EventuallyPeriodic (grundy r) ↔ 0 < r) ∧
    (EventuallyPeriodic (fun n => grundy n r) ↔ 0 < r) := by
  have row : EventuallyPeriodic (grundy r) ↔ 0 < r := by
    constructor
    · intro ⟨N, p, hp, h⟩
      by_cases he : r = 0
      · have hh := h N (Nat.le_refl N)
        simp [he] at hh
        omega
      · omega
    · intro hr
      obtain ⟨N, p, hp, _, h⟩ := strip_periodicity r
      exact ⟨N, p, hp, h r hr (Nat.le_refl r)⟩
  refine ⟨row, ?_⟩
  have he : (fun n => grundy n r) = grundy r := funext fun n => symmetry n r
  rw [he]
  exact row

/-- Positions in the same row at distance at most r cannot share a tail
value. Hence the least possible period grows without bound with the row. -/
theorem period_exceeds_row {r N p : Nat} (hr : 0 < r) (hp : 0 < p)
    (per : ∀ n, N ≤ n → grundy r (n+p) = grundy r n) : r < p := by
  apply Nat.lt_of_not_ge
  intro hpr
  let n := N+r
  have he := per n (by dsimp [n]; omega)
  rw [positive_rule hr (by omega), Nat.min_eq_left (by dsimp [n]; omega : r ≤ n+p)] at he
  apply mex_absent _
  rw [he]
  apply List.mem_append_right
  apply List.mem_ofFn.mpr
  refine ⟨⟨r-p, by omega⟩, ?_⟩
  congr 1
  dsimp [n]
  omega

end Minnie
