import Minnie

/-! Exact prefixes and primitive cycles of the first six positive rows.
The arrays are proposed certificates, not assumptions. The kernel checks the
mex specification on a finite rectangle; the window theorem covers its tail.
-/

namespace Minnie.Cycles

set_option maxRecDepth 8192

structure Pattern where
  head : Array Nat
  cycle : Array Nat

def pattern : Nat → Pattern
  | 1 => ⟨#[],
        #[1, 0]⟩
  | 2 => ⟨#[2],
        #[1, 0, 2, 3]⟩
  | 3 => ⟨#[3, 0, 2, 1, 5],
        #[3, 2, 1, 0]⟩
  | 4 => ⟨#[4, 1, 3, 5, 0],
        #[2, 4, 3, 5, 6, 7, 4, 2, 5, 3, 6, 4, 2, 5, 3, 6, 4, 7,
          5, 2, 6, 3, 4, 5, 2, 6, 3, 4, 5, 7, 6, 2, 4, 3, 5, 6]⟩
  | 5 => ⟨#[5, 0, 1],
        #[3, 2, 4, 5, 6, 7, 8, 3, 9, 4, 2, 5, 7, 6, 8, 3, 4, 2,
          5, 6, 7, 8, 4, 9, 3, 2, 5, 7, 4, 6, 8, 3, 5, 7, 2, 4,
          6, 8, 5, 3, 7, 2, 4, 6, 5, 8, 7, 9, 3, 2, 4, 6, 5, 7,
          8, 3, 4, 6, 2, 5, 7, 8, 4, 3, 6, 2, 7, 5, 4, 8, 6, 9]⟩
  | 6 => ⟨#[6, 1, 0, 2, 4, 5, 3, 8, 6, 7, 9, 10, 5, 4, 8, 3, 2, 6,
          7, 5, 4, 8, 3, 9, 6, 2, 5, 7, 4, 8, 3, 6, 2, 9, 5, 4,
          8, 7, 6, 3, 2, 9, 5, 4, 7, 8, 3, 6, 9, 2, 4, 5, 7, 8,
          3, 6, 2, 9],
        #[4, 7, 5, 8, 6, 3, 2, 9, 4, 5, 7, 6, 3, 8, 9, 2, 4, 7,
          5, 6, 3, 8, 2, 4, 9, 5, 6, 7, 8, 3, 2, 4, 9, 5, 7, 6,
          3, 8, 4, 2, 5, 7, 6, 9, 3, 8, 2, 4, 5, 7, 6, 9, 8, 3,
          2, 4, 5, 6, 7, 8, 3, 9, 4, 2, 5, 7, 6, 8, 3, 4, 2, 5,
          9, 6, 7, 8, 4, 3, 2, 5, 9, 7, 6, 4, 3, 8, 5, 2, 7, 6,
          4, 9, 3, 5, 2, 7, 6, 8, 9, 4, 10, 3, 2, 5, 6, 7, 4, 8,
          3, 9, 5, 2, 6, 7, 4, 8, 3, 5, 2, 6, 9, 4, 8, 7, 5, 3,
          2, 6, 9, 4, 7, 5, 3, 8, 6, 2, 4, 7, 5, 9, 3, 6, 2, 10]⟩
  | _ => ⟨#[], #[0]⟩

/-- Read a prefix followed by infinite repetitions of a word. -/
def Pattern.value (s : Pattern) (n : Nat) : Nat :=
  if n < s.head.size then s.head[n]?.getD 0
  else s.cycle[(n-s.head.size) % s.cycle.size]?.getD 0

def model (r n : Nat) : Nat :=
  if r = 0 then n else (pattern r).value n

/-- The numerical pairs printed in the paper, in increasing row order. -/
theorem parameter_table :
    (List.range 6).map (fun i =>
      ((pattern (i+1)).head.size, (pattern (i+1)).cycle.size)) =
      [(0,2), (1,4), (5,4), (5,36), (3,72), (58,144)] := by decide +kernel

def PeriodFrom (f : Nat → Nat) (A p : Nat) : Prop :=
  ∀ n, A ≤ n → f (n+p) = f n

theorem pattern_period (s : Pattern) : PeriodFrom s.value s.head.size s.cycle.size := by
  intro n hn
  have h' : ¬ n+s.cycle.size < s.head.size := by omega
  simp only [Pattern.value, if_neg (Nat.not_lt.mpr hn), if_neg h',
    show n+s.cycle.size-s.head.size = (n-s.head.size)+s.cycle.size by omega,
    Nat.add_mod_right]

private theorem multiples {f : Nat → Nat} {A p : Nat}
    (h : PeriodFrom f A p) (n : Nat) (hn : A ≤ n) (k : Nat) :
    f (n+k*p) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (Nat.le_trans hn (Nat.le_add_right _ _)), ih]

/-- Any eventual period works already on every periodic tail. -/
theorem shift_to_onset {f : Nat → Nat} {A p B q : Nat}
    (hp : 0 < p) (h : PeriodFrom f A p) (later : PeriodFrom f B q) :
    PeriodFrom f A q := by
  intro n hn
  have hm : B ≤ B*p := by
    calc
      B = B*1 := by simp
      _ ≤ B*p := Nat.mul_le_mul_left B hp
  have qeq := later (n+B*p) (by omega)
  have left := multiples h (n+q) (by omega) B
  have right := multiples h n hn B
  rwa [show n+B*p+q = n+q+B*p by omega, left, right] at qeq

private def options (g : Nat → Nat → Nat) (r n : Nat) : List Nat :=
  let m := min r n
  (List.ofFn fun i : Fin m => g (r-m+i.val) n) ++
  (List.ofFn fun i : Fin m => g r (n-m+i.val))

private def checkCell (r n : Nat) : Bool :=
  let v := model r n
  if r = 0 then v == n else if n = 0 then v == r else
    let xs := options model r n
    decide (v ∉ xs) && (List.range v).all (fun i => decide (i ∈ xs))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem rectangle_checked :
    (List.range 7).all (fun r => (List.range 209).all (checkCell r)) = true := by
  decide +kernel

private theorem certified_cell {r n : Nat} (hr : r ≤ 6) (hn : n ≤ 208) :
    checkCell r n = true :=
  List.all_eq_true.mp (List.all_eq_true.mp rectangle_checked r
    (List.mem_range.mpr (by omega))) n (List.mem_range.mpr (by omega))

private theorem in_box (r n : Nat) (hr : r ≤ 6) (hn : n ≤ 208) :
    grundy r n = model r n := by
  have hc := certified_cell hr hn
  by_cases rz : r = 0
  · simp [rz, model]
  by_cases nz : n = 0
  · subst n
    have hz : model r 0 = r := by
      simpa only [checkCell, if_neg rz, ↓reduceIte, beq_iff_eq] using hc
    exact (zero_column r).trans hz.symm
  simp only [checkCell, if_neg rz, if_neg nz, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  rw [positive_rule (by omega) (by omega)]
  change mex (options grundy r n) = model r n
  have hop : options grundy r n = options model r n := by
    dsimp only [options]
    congr 1
    · apply congrArg List.ofFn
      funext i
      exact in_box _ _ (by have := i.isLt; omega) hn
    · apply congrArg List.ofFn
      funext i
      exact in_box _ _ hr (by have := i.isLt; omega)
  rw [hop]
  exact mex_of_spec hc.1 hc.2
termination_by r+n
decreasing_by all_goals have := i.isLt; omega

private theorem pattern_sizes : ∀ r : Fin 7, 0 < r.val →
    (pattern r.val).head.size ≤ 58 ∧ 0 < (pattern r.val).cycle.size ∧
    (144/(pattern r.val).cycle.size) * (pattern r.val).cycle.size = 144 := by decide +kernel

private theorem model_period {r : Nat} (hr : 0 < r) :
    PeriodFrom (model r) (pattern r).head.size (pattern r).cycle.size := by
  intro n hn
  simpa only [model, if_neg (Nat.ne_of_gt hr)] using pattern_period (pattern r) n hn

private theorem model_common {r : Nat} (hr : 0 < r) (hw : r ≤ 6) :
    PeriodFrom (model r) 58 144 := by
  intro n hn
  obtain ⟨hs, _, hm⟩ := pattern_sizes ⟨r, by omega⟩ hr
  have he := multiples (model_period hr) n (Nat.le_trans hs hn) (144/(pattern r).cycle.size)
  rw [hm] at he
  exact he

private theorem common_tail {r : Nat} (hr : 0 < r) (hw : r ≤ 6) :
    PeriodFrom (grundy r) 64 144 := by
  have ends : Agree 6 64 208 := by
    intro s hs hsw d hd
    rw [in_box _ _ hsw (by omega), in_box _ _ hsw (by omega)]
    have he := model_common hs hsw (64-d) (by omega)
    rw [show 64-d+144 = 208-d by omega] at he
    exact he.symm
  intro n hn
  have he := propagate (by decide : 2*6 ≤ 64) (by decide : 2*6 ≤ 208) ends
    (n-64) r hr hw 0 hr
  simp only [Nat.sub_zero] at he
  rwa [show 64+(n-64) = n by omega, show 208+(n-64) = n+144 by omega, eq_comm] at he

/-- Closed prefix-and-cycle formulas for the six rows, for every column. -/
theorem six_row_formula (r n : Nat) (hr : 0 < r) (hw : r ≤ 6) :
    grundy r n = model r n := by
  by_cases hn : n ≤ 208
  · exact in_box r n hw hn
  · have pre : 64 ≤ n-144 := by omega
    have he := common_tail hr hw (n-144) pre
    have hm := model_common hr hw (n-144) (by omega)
    have idx : n-144+144 = n := by omega
    rw [idx] at he hm
    exact he.trans ((six_row_formula r (n-144) hr hw).trans hm.symm)
termination_by n
decreasing_by omega

theorem trillion_example : grundy 4 (10^12) = 5 := by
  rw [six_row_formula 4 _ (by decide) (by decide)]
  decide +kernel

private def mismatch (r : Nat) (q : Nat) : Bool :=
  let s := pattern r
  (List.range s.cycle.size).any fun i =>
    model r (s.head.size+i+q) != model r (s.head.size+i)

private def minimalCheck (r : Nat) : Bool :=
  let s := pattern r
  ((s.head.size == 0) || (model r (s.head.size-1+s.cycle.size) != model r (s.head.size-1))) &&
    (List.range s.cycle.size).all (fun q => q == 0 || mismatch r q)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem primitive_checked : (List.range 6).all (fun i => minimalCheck (i+1)) = true := by
  decide +kernel

/-- Both coordinates are minima, even if a different period or onset is used
by a competing description. -/
def ExactCycle (f : Nat → Nat) (A p : Nat) : Prop :=
  0 < p ∧ PeriodFrom f A p ∧
    ∀ B q, 0 < q → PeriodFrom f B q → A ≤ B ∧ p ≤ q

theorem six_exact_cycles (r : Nat) (hr : 0 < r) (hw : r ≤ 6) :
    ExactCycle (grundy r) (pattern r).head.size (pattern r).cycle.size := by
  have same : grundy r = model r := funext fun n => six_row_formula r n hr hw
  rw [same]
  obtain ⟨_, hp, _⟩ := pattern_sizes ⟨r, by omega⟩ hr
  have per := model_period hr
  have hc := List.all_eq_true.mp primitive_checked (r-1) (List.mem_range.mpr (by omega))
  rw [show r-1+1 = r by omega] at hc
  simp only [minimalCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, List.all_eq_true, List.mem_range] at hc
  refine ⟨hp, per, ?_⟩
  intro B q hq other
  constructor
  · rcases hc.1 with hz | mismatchStart
    · omega
    · apply Nat.le_of_not_gt
      intro hbad
      exact mismatchStart (shift_to_onset hq other per _ (by omega))
  · apply Nat.le_of_not_gt
    intro hbad
    rcases hc.2 q hbad with hz | miss
    · omega
    · obtain ⟨i, _, hne⟩ := List.any_eq_true.mp miss
      have hne' : model r ((pattern r).head.size+i+q) ≠ model r ((pattern r).head.size+i) := by
        simpa using hne
      exact hne' (shift_to_onset hp per other _ (Nat.le_add_right _ _))

end Minnie.Cycles

