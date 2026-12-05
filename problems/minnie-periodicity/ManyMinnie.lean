import Init

/-!
# Eventual periodicity in many-heap MINNIE

Coordinates are labelled. Zero heaps are discarded. The moving coordinate
is the last heap; the other heaps range over a fixed finite box.

The proof uses the finite-window argument from Chen and ChatGPT,
"Eventual periods in two-heap MINNIE", with a uniform (not optimized) bound.
-/
namespace ManyMinnie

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

def mex (xs : List Nat) : Nat := gap 0 xs

theorem mex_le (xs : List Nat) : mex xs ≤ xs.length := by
  simpa [mex] using (gap_spec 0 xs).2.1

theorem mex_absent (xs : List Nat) : mex xs ∉ xs :=
  (gap_spec 0 xs).2.2.1

private theorem below_mex {x : Nat} {xs : List Nat} (h : x < mex xs) : x ∈ xs :=
  (gap_spec 0 xs).2.2.2 x (Nat.zero_le _) h

private theorem mex_congr_small {xs ys : List Nat} {B : Nat}
    (hx : xs.length ≤ B) (hy : ys.length ≤ B)
    (h : ∀ x ≤ B, x ∈ xs ↔ x ∈ ys) : mex xs = mex ys := by
  have bx := Nat.le_trans (mex_le xs) hx
  have by' := Nat.le_trans (mex_le ys) hy
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun hlt => mex_absent ys ((h _ by').1 (below_mex hlt)))
  · exact Nat.le_of_not_gt (fun hlt => mex_absent xs ((h _ bx).2 (below_mex hlt)))

/-- Smallest positive entry, or zero if all entries are zero. -/
def firstPositiveMin : List Nat → Nat
  | [] => 0
  | a :: as =>
    if a = 0 then firstPositiveMin as
    else if firstPositiveMin as = 0 then a
    else min a (firstPositiveMin as)

private theorem min_le_box {a : List Nat} {W : Nat} (h : ∀ x ∈ a, x ≤ W) :
    firstPositiveMin a ≤ W := by
  induction a with
  | nil => simp [firstPositiveMin]
  | cons x a ih =>
    have hx := h x (by simp)
    have ha := ih (fun y hy => h y (by simp [hy]))
    by_cases hz : x = 0
    · simpa [firstPositiveMin, hz] using ha
    · by_cases hh : firstPositiveMin a = 0
      · simpa [firstPositiveMin, hz, hh] using hx
      · simpa [firstPositiveMin, hz, hh] using Nat.le_trans (Nat.min_le_left x (firstPositiveMin a)) hx

/-- All ways to reduce one labelled fixed heap by 1 through m, never below zero. -/
def fixedMoves (m : Nat) : List Nat → List (List Nat)
  | [] => []
  | x :: xs =>
    ((List.range (min m x)).map fun d => (x - (d+1)) :: xs) ++
    (fixedMoves m xs).map (x :: ·)

private theorem fixedMoves_spec {m : Nat} {a b : List Nat} {W : Nat}
    (h : b ∈ fixedMoves m a) (hw : ∀ x ∈ a, x ≤ W) :
    b.sum < a.sum ∧ b.length = a.length ∧ ∀ x ∈ b, x ≤ W := by
  induction a generalizing b with
  | nil => simp [fixedMoves] at h
  | cons x a ih =>
    have hx := hw x (by simp)
    have ha : ∀ y ∈ a, y ≤ W := fun y hy => hw y (by simp [hy])
    simp only [fixedMoves, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with ⟨d, hd, rfl⟩ | ⟨b, hb, rfl⟩
    · have hd' := Nat.lt_of_lt_of_le hd (Nat.min_le_right m x)
      refine ⟨by simp only [List.sum_cons]; omega, rfl, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_trans (Nat.sub_le _ _) hx
      · exact ha y hy
    · obtain ⟨hs, hl, hh⟩ := ih hb ha
      refine ⟨by simp only [List.sum_cons]; omega, by simp [hl], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hh y hy

private theorem le_sum_of_mem {a : List Nat} {x : Nat} (h : x ∈ a) : x ≤ a.sum := by
  induction a with
  | nil => simp at h
  | cons y a ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

private theorem fixedMoves_sum {m : Nat} {a b : List Nat} (h : b ∈ fixedMoves m a) :
    b.sum < a.sum := (fixedMoves_spec h (W := a.sum) fun _ hx => le_sum_of_mem hx).1

private theorem fixedMoves_length (m : Nat) (a : List Nat) :
    (fixedMoves m a).length ≤ a.length * m := by
  induction a with
  | nil => simp [fixedMoves]
  | cons x a ih =>
    simp only [fixedMoves, List.length_append, List.length_map, List.length_range, List.length_cons]
    rw [Nat.add_mul]
    have := Nat.min_le_left m x
    omega

def limit (a : List Nat) (n : Nat) : Nat :=
  if n = 0 then firstPositiveMin a else min (firstPositiveMin a) n

/-- The Sprague–Grundy value of the fixed heaps and the last heap n.
The empty-fixed-strip boundary is the ordinary one-heap game. -/
def grundy (a : List Nat) (n : Nat) : Nat :=
  if a.sum = 0 then n else
    mex (((fixedMoves (limit a n) a).attach.map fun b => grundy b.val n) ++
      (List.ofFn fun i : Fin (min (firstPositiveMin a) n) => grundy a (n-(i.val+1))))
termination_by a.sum + n
decreasing_by
  · have := fixedMoves_sum b.property
    omega
  · have hh := Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right (firstPositiveMin a) n)
    omega

@[simp] theorem zero_strip (a : List Nat) (n : Nat) (h : a.sum = 0) :
    grundy a n = n := by rw [grundy]; simp [h]

private def horizontal (a : List Nat) (n m : Nat) : List Nat :=
  List.ofFn fun i : Fin m => grundy a (n-(i.val+1))

/-- In a tail column, replace every access to the unbounded boundary with
a fixed marker above all possible mex values. -/
def stableOptions (a : List Nat) (n marker : Nat) : List Nat :=
  (fixedMoves (firstPositiveMin a) a |>.map fun b =>
    if b.sum = 0 then marker else grundy b n) ++
  horizontal a n (firstPositiveMin a)

theorem tail_rule (a : List Nat) (n W B : Nat) (ha : a.sum ≠ 0)
    (hw : ∀ x ∈ a, x ≤ W) (hn : W ≤ n) (hp : 0 < n)
    (hb : (a.length+1)*W ≤ B) (hbig : B < n) :
    grundy a n = mex (stableOptions a n (B+1)) := by
  have hmin := min_le_box hw
  have he : min (firstPositiveMin a) n = firstPositiveMin a :=
    Nat.min_eq_left (Nat.le_trans hmin hn)
  have hlimit : limit a n = firstPositiveMin a := by unfold limit; rw [if_neg (Nat.ne_of_gt hp), he]
  rw [grundy, if_neg ha, List.attach_map_val (f := fun b => grundy b n), hlimit]
  change mex (((fixedMoves (firstPositiveMin a) a).map fun b => grundy b n) ++
    horizontal a n (min (firstPositiveMin a) n)) = _
  rw [he]
  unfold stableOptions
  have hl := fixedMoves_length (firstPositiveMin a) a
  have hb' := Nat.le_trans (Nat.mul_le_mul_left (a.length+1) hmin) hb
  rw [Nat.add_mul] at hb'
  have hlen : (fixedMoves (firstPositiveMin a) a).length + firstPositiveMin a ≤ B := by omega
  apply mex_congr_small (B := B)
  · simpa [horizontal] using hlen
  · simpa [horizontal] using hlen
  · intro x hx
    simp only [List.mem_append, List.mem_map]
    refine or_congr_left ?_
    constructor
    · rintro ⟨b, hmove, heq⟩
      refine ⟨b,hmove,?_⟩
      by_cases hz : b.sum = 0
      · rw [zero_strip _ _ hz] at heq
        omega
      · simpa [hz] using heq
    · rintro ⟨b, hmove, heq⟩
      by_cases hz : b.sum = 0
      · simp [hz] at heq
        omega
      · exact ⟨b,hmove,by simpa [hz] using heq⟩

/-- The uniform maximum for the number of listed options in a tail row. -/
def bound (k W : Nat) : Nat := (k+1)*W

private theorem value_le_bound {k W n : Nat} {a : List Nat}
    (ha : a.sum ≠ 0) (hk : a.length = k) (hw : ∀ x ∈ a, x ≤ W)
    (hn : bound k W < n) : grundy a n ≤ bound k W := by
  have hW : W ≤ bound k W := by
    unfold bound
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [tail_rule a n W (bound k W) ha hw (by omega) (by omega)
    (by simp [bound, hk]) hn]
  apply Nat.le_trans (mex_le _)
  simp only [stableOptions, horizontal, List.length_append, List.length_map, List.length_ofFn]
  have hm := min_le_box hw
  have hl := fixedMoves_length (firstPositiveMin a) a
  have hh := Nat.mul_le_mul_left (a.length+1) hm
  rw [Nat.add_mul, Nat.one_mul] at hh
  rw [bound, ← hk]
  omega

/-- Equality of complete trailing windows, one per nonzero fixed vector. -/
def Agree (k W n n' : Nat) : Prop :=
  ∀ a : List Nat, a.length = k → (∀ x ∈ a, x ≤ W) → a.sum ≠ 0 →
    ∀ d, d < firstPositiveMin a → grundy a (n-d) = grundy a (n'-d)

private theorem next_value {k W t u : Nat} (ht : bound k W < t+1)
    (hu : bound k W < u+1) (h : Agree k W t u)
    (a : List Nat) (hk : a.length = k) (hw : ∀ x ∈ a, x ≤ W) (ha : a.sum ≠ 0) :
    grundy a (t+1) = grundy a (u+1) := by
  have hW : W ≤ bound k W := by
    unfold bound
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hb : (a.length+1)*W ≤ bound k W := by simp [bound, hk]
  rw [tail_rule a (t+1) W (bound k W) ha hw (by omega) (by omega) hb ht,
      tail_rule a (u+1) W (bound k W) ha hw (by omega) (by omega) hb hu]
  unfold stableOptions horizontal
  congr 2
  · apply List.map_inj_left.mpr
    intro b hmove
    obtain ⟨hs, hl, hbox⟩ := fixedMoves_spec hmove hw
    by_cases hz : b.sum = 0
    · simp [hz]
    · simpa only [if_neg hz] using next_value ht hu h b (hl.trans hk) hbox hz
  · apply congrArg List.ofFn
    funext i
    have hi := h a hk hw ha i.val i.isLt
    rwa [show t+1-(i.val+1) = t-i.val by omega,
         show u+1-(i.val+1) = u-i.val by omega]
termination_by a.sum
decreasing_by assumption

theorem advance {k W t u : Nat} (ht : bound k W ≤ t)
    (hu : bound k W ≤ u) (h : Agree k W t u) : Agree k W (t+1) (u+1) := by
  intro a hk hw ha d hd
  cases d with
  | zero => simpa using next_value (by omega) (by omega) h a hk hw ha
  | succ d => simpa using h a hk hw ha d (by omega)

theorem propagate {k W t u : Nat} (ht : bound k W ≤ t)
    (hu : bound k W ≤ u) (h : Agree k W t u) (j : Nat) : Agree k W (t+j) (u+j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    exact advance (Nat.le_trans ht (Nat.le_add_right t j)) (Nat.le_trans hu (Nat.le_add_right u j)) ih

private def words (alphabet : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range alphabet).flatMap fun v => (words alphabet k).map (v :: ·)

private theorem mem_words {alphabet : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x < alphabet) :
    xs ∈ words alphabet xs.length := by
  induction xs with
  | nil => simp [words]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    refine ⟨x, List.mem_range.mpr (h x (by simp)), List.mem_map.mpr ?_⟩
    exact ⟨xs, ih (fun y hy => h y (by simp [hy])), rfl⟩

private theorem words_spec {alphabet k : Nat} {a : List Nat} (ha : a ∈ words alphabet k) :
    a.length = k ∧ ∀ x ∈ a, x < alphabet := by
  induction k generalizing a with
  | zero => simp [words] at ha; simp [ha]
  | succ k ih =>
    simp only [words, List.mem_flatMap, List.mem_map, List.mem_range] at ha
    obtain ⟨x,hx,b,hb,rfl⟩ := ha
    obtain ⟨hl, hv⟩ := ih hb
    refine ⟨by simp [hl], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hv y hy

private def coords (k W : Nat) : List (List Nat × Nat) :=
  (words (W+1) k).flatMap fun a => (List.range W).map fun d => (a,d)

private def readCoord (n : Nat) (q : List Nat × Nat) : Nat :=
  if q.1.sum = 0 ∨ firstPositiveMin q.1 ≤ q.2 then 0 else grundy q.1 (n-q.2)

def window (k W n : Nat) : List Nat := (coords k W).map (readCoord n)

theorem agree_of_window {k W t u : Nat} (h : window k W t = window k W u) :
    Agree k W t u := by
  intro a hk hw ha d hd
  have hmem : (a,d) ∈ coords k W := by
    apply List.mem_flatMap.mpr
    refine ⟨a, ?_, List.mem_map.mpr ⟨d, List.mem_range.mpr ?_, rfl⟩⟩
    · rw [← hk]
      exact mem_words a (fun x hx => Nat.lt_succ_of_le (hw x hx))
    · exact Nat.lt_of_lt_of_le hd (min_le_box hw)
  have he := List.map_inj_left.mp h (a,d) hmem
  simpa [readCoord, ha, Nat.not_le_of_gt hd] using he

private theorem window_mem (k W n : Nat) (hn : bound k W + W + 1 ≤ n) :
    window k W n ∈ words (bound k W+1) (coords k W).length := by
  have hlen : (window k W n).length = (coords k W).length := by simp [window]
  rw [← hlen]
  apply mem_words
  intro x hx
  obtain ⟨⟨a,d⟩, hq, rfl⟩ := List.mem_map.mp hx
  have hs : a ∈ words (W+1) k ∧ d < W := by
    obtain ⟨a',haf,hpair⟩ := List.mem_flatMap.mp hq
    obtain ⟨d',hdf,he⟩ := List.mem_map.mp hpair
    cases he
    exact ⟨haf,List.mem_range.mp hdf⟩
  obtain ⟨hk,hw⟩ := words_spec hs.1
  simp only [readCoord]
  split
  · omega
  next h =>
    have hv := value_le_bound (k := k) (W := W) (n := n-d)
      (fun hz => h (Or.inl hz)) hk (fun y hy => Nat.le_of_lt_succ (hw y hy))
      (by have := hs.2; omega)
    exact Nat.lt_succ_of_le hv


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

private theorem min_zero_iff (a : List Nat) : firstPositiveMin a = 0 ↔ a.sum = 0 := by
  induction a with
  | nil => simp [firstPositiveMin]
  | cons x a ih =>
    by_cases hx : x = 0
    · simpa [firstPositiveMin, hx] using ih
    · by_cases h : firstPositiveMin a = 0
      · simp [firstPositiveMin, hx, h]
      · simp [firstPositiveMin, hx, h, Nat.min_eq_zero_iff]

private theorem flat_length {α β : Type} (l : List α) (f : α → List β)
    (b : Nat) (h : ∀ x, (f x).length = b) :
    (l.flatMap f).length = l.length * b := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, h, Nat.succ_mul, Nat.add_comm]

private theorem words_length (alphabet k : Nat) : (words alphabet k).length = alphabet^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    simp only [words]
    rw [flat_length _ _ (alphabet^k) (by intro v; simpa using ih)]
    simp [Nat.pow_succ, Nat.mul_comm]

private theorem coords_length (k W : Nat) : (coords k W).length = (W+1)^k * W := by
  unfold coords
  rw [flat_length _ _ W (by intro a; simp), words_length]

/-- A uniform bound on the number of strip states. -/
def stateBound (k W : Nat) : Nat := (bound k W+1)^((W+1)^k*W)

/-- One common eventual period works for all nonzero labelled fixed vectors
of length k whose entries are at most W. Zero entries represent absent heaps. -/
theorem strip_periodicity (k W : Nat) :
    ∃ N p : Nat, 0 < p ∧
      N+p ≤ bound k W+W+1+stateBound k W ∧
      ∀ a : List Nat, a.length = k → (∀ x ∈ a, x ≤ W) → a.sum ≠ 0 →
        ∀ n ≥ N, grundy a (n+p) = grundy a n := by
  let start := bound k W + W + 1
  obtain ⟨i,j,hij,hj,he⟩ := collision (words (bound k W+1) (coords k W).length)
    (fun i => window k W (start+i)) (fun i _ => window_mem k W _ (by dsimp [start]; omega))
  rw [words_length, coords_length, ← stateBound] at hj
  refine ⟨start+i, j-i, by omega, by dsimp [start]; omega, ?_⟩
  intro a hk hw ha n hn
  have hd : 0 < firstPositiveMin a :=
    Nat.pos_of_ne_zero (fun hz => ha ((min_zero_iff a).mp hz))
  have hagree := propagate (k:=k) (W:=W) (t:=start+i) (u:=start+j)
    (by dsimp [start]; omega) (by dsimp [start]; omega) (agree_of_window he) (n-(start+i))
    a hk hw ha 0 hd
  simp only [Nat.sub_zero] at hagree
  rw [show start+i+(n-(start+i)) = n by omega,
      show start+j+(n-(start+i)) = n+(j-i) by omega] at hagree
  exact hagree.symm

/-- The Grundy sequence is eventually periodic whenever at least one fixed
heap is positive, regardless of the number of fixed heaps. -/
theorem eventual_periodicity (a : List Nat) (ha : a.sum ≠ 0) :
    ∃ N p : Nat, 0 < p ∧ ∀ n ≥ N, grundy a (n+p) = grundy a n := by
  obtain ⟨N,p,hp,_,h⟩ := strip_periodicity a.length a.sum
  exact ⟨N,p,hp,h a rfl (fun _ hx => le_sum_of_mem hx) ha⟩


/-- A nonrecursive presentation of one step, used for checking a finite table. -/
def step (f : List Nat → Nat → Nat) (a : List Nat) (n : Nat) : Nat :=
  if a.sum = 0 then n else
    mex (((fixedMoves (limit a n) a).map fun b => f b n) ++
      (List.ofFn fun i : Fin (min (firstPositiveMin a) n) => f a (n-(i.val+1))))

theorem grundy_step (a : List Nat) (n : Nat) : grundy a n = step grundy a n := by
  rw [grundy]
  unfold step
  by_cases hz : a.sum = 0
  · simp [hz]
  · simp only [if_neg hz]
    rw [List.attach_map_val (f := fun b => grundy b n)]

/-- Finite candidate table. Rows are n=0 through 13, and within a row
positions are ordered by 4*x+y. All of its entries are checked below. -/
private def rectangle : Array (Array Nat) := #[
  #[0, 1, 2, 3, 1, 0, 1, 0, 2, 1, 0, 2, 3, 0, 2, 1],
  #[1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 2],
  #[2, 1, 0, 2, 1, 0, 1, 0, 0, 1, 2, 3, 2, 0, 3, 4],
  #[3, 0, 2, 1, 0, 1, 0, 2, 2, 0, 3, 4, 1, 2, 4, 0],
  #[4, 1, 3, 5, 1, 0, 1, 0, 3, 1, 0, 2, 5, 0, 2, 1],
  #[5, 0, 1, 3, 0, 1, 0, 1, 1, 0, 2, 5, 3, 1, 5, 2],
  #[6, 1, 0, 2, 1, 0, 1, 0, 0, 1, 3, 4, 2, 0, 4, 3],
  #[7, 0, 2, 1, 0, 1, 0, 2, 2, 0, 1, 3, 1, 2, 3, 0],
  #[8, 1, 3, 0, 1, 0, 1, 3, 3, 1, 0, 2, 0, 3, 2, 1],
  #[9, 0, 1, 3, 0, 1, 0, 1, 1, 0, 2, 4, 3, 1, 4, 2],
  #[10, 1, 0, 2, 1, 0, 1, 0, 0, 1, 3, 5, 2, 0, 5, 3],
  #[11, 0, 2, 1, 0, 1, 0, 2, 2, 0, 1, 3, 1, 2, 3, 0],
  #[12, 1, 3, 0, 1, 0, 1, 3, 3, 1, 0, 2, 0, 3, 2, 1],
  #[13, 0, 1, 3, 0, 1, 0, 1, 1, 0, 2, 4, 3, 1, 4, 2]
]

private def tab (a : List Nat) (n : Nat) : Nat :=
  match a with
  | [x,y] => ((rectangle[n]?).getD #[])[4*x+y]?.getD 0
  | _ => 0

private theorem table_certificate :
    ((List.range 14).all fun n =>
      (List.range 4).all fun x =>
        (List.range 4).all fun y =>
          decide (step tab [x,y] n = tab [x,y] n)) = true := by decide +kernel

private theorem table_step (a : List Nat) (n : Nat) (hl : a.length = 2)
    (hb : ∀ x ∈ a, x ≤ 3) (hn : n < 14) : step tab a n = tab a n := by
  match a with
  | [x,y] =>
    have hx : x < 4 := Nat.lt_succ_of_le (hb x (by simp))
    have hy : y < 4 := Nat.lt_succ_of_le (hb y (by simp))
    have p := List.all_eq_true.mp table_certificate n (List.mem_range.mpr hn)
    have q := List.all_eq_true.mp p x (List.mem_range.mpr hx)
    exact of_decide_eq_true (List.all_eq_true.mp q y (List.mem_range.mpr hy))
  | [] => simp at hl
  | [_] => simp at hl
  | _ :: _ :: _ :: _ => simp at hl

private theorem tab_correct (a : List Nat) (n : Nat) (hl : a.length = 2)
    (hb : ∀ x ∈ a, x ≤ 3) (hn : n < 14) : grundy a n = tab a n := by
  calc
    grundy a n = step grundy a n := grundy_step _ _
    _ = step tab a n := by
      unfold step
      by_cases hz : a.sum = 0
      · simp [hz]
      · simp only [if_neg hz]
        congr 2
        · apply List.map_inj_left.mpr
          intro b hmove
          obtain ⟨hs, hbLen, hbBox⟩ := fixedMoves_spec hmove hb
          exact tab_correct b n (hbLen.trans hl) hbBox hn
        · apply congrArg List.ofFn
          funext i
          exact tab_correct a (n-(i.val+1)) hl hb (by omega)
    _ = tab a n := table_step a n hl hb hn
termination_by a.sum+n
decreasing_by
  · omega
  · have := Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right (firstPositiveMin a) n)
    omega

private def readTab (n : Nat) (q : List Nat × Nat) : Nat :=
  if q.1.sum = 0 ∨ firstPositiveMin q.1 ≤ q.2 then 0 else tab q.1 (n-q.2)

private theorem tab_window (n : Nat) (hn : n < 14) :
    window 2 3 n = (coords 2 3).map (readTab n) := by
  unfold window
  apply List.map_inj_left.mpr
  rintro ⟨a,d⟩ hq
  obtain ⟨b,hb,hpair⟩ := List.mem_flatMap.mp hq
  obtain ⟨d',_,he⟩ := List.mem_map.mp hpair
  cases he
  obtain ⟨hl,hbox⟩ := words_spec hb
  have hv := tab_correct a (n-d) hl (fun x hx => Nat.le_of_lt_succ (hbox x hx)) (by omega)
  simp [readCoord, readTab, hv]

private theorem repeat_certificate :
    (coords 2 3).map (readTab 9) = (coords 2 3).map (readTab 13) := by decide +kernel

theorem three_heap_window : window 2 3 9 = window 2 3 13 := by
  rw [tab_window 9 (by decide), tab_window 13 (by decide)]
  exact repeat_certificate


/-- All rows of the small three-heap strip have period 4 from column 9. -/
theorem three_heap_strip_period (a : List Nat) (hl : a.length = 2)
    (hb : ∀ x ∈ a, x ≤ 3) (ha : a.sum ≠ 0) (n : Nat) (hn : 9 ≤ n) :
    grundy a (n+4) = grundy a n := by
  have hd := Nat.pos_of_ne_zero (fun h => ha ((min_zero_iff a).mp h))
  have h := propagate (k:=2) (W:=3) (t:=9) (u:=13)
    (by decide) (by decide) (agree_of_window three_heap_window) (n-9)
    a hl hb ha 0 hd
  simp only [Nat.sub_zero] at h
  rw [show 9+(n-9) = n by omega, show 13+(n-9) = n+4 by omega] at h
  exact h.symm

private def g23 (n : Nat) : Nat := grundy [2,3] n

private theorem g23_table (n : Nat) (hn : n < 14) : g23 n = tab [2,3] n :=
  tab_correct _ _ (by decide) (by simp) hn

private theorem g23_prefix :
    g23 6 = 4 ∧ g23 7 = 3 ∧ g23 8 = 2 ∧ g23 9 = 4 ∧
    g23 10 = 5 ∧ g23 11 = 3 ∧ g23 12 = 2 := by
  rw [g23_table 6 (by decide), g23_table 7 (by decide), g23_table 8 (by decide),
      g23_table 9 (by decide), g23_table 10 (by decide), g23_table 11 (by decide),
      g23_table 12 (by decide)]
  decide +kernel

private theorem period23 (n : Nat) (hn : 7 ≤ n) : g23 (n+4) = g23 n := by
  by_cases h : 9 ≤ n
  · exact three_heap_strip_period [2,3] (by decide) (by simp) (by decide) n h
  · rcases (show n = 7 ∨ n = 8 by omega) with rfl | rfl
    · change g23 11 = g23 7
      simp [g23_prefix]
    · change g23 12 = g23 8
      simp [g23_prefix]

private theorem period_mul {f : Nat → Nat} {A p : Nat}
    (h : ∀ n ≥ A, f (n+p) = f n) (n : Nat) (hn : A ≤ n) (k : Nat) :
    f (n + k*p) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h (n+k*p) (Nat.le_trans hn (Nat.le_add_right _ _)), ih]

private theorem period_transfer {f : Nat → Nat} {A B p q : Nat}
    (hp : 0 < p) (h : ∀ n ≥ A, f (n+p) = f n) (hq : ∀ n ≥ B, f (n+q) = f n)
    (n : Nat) (hn : A ≤ n) : f (n+q) = f n := by
  have hnq := Nat.le_trans hn (Nat.le_add_right n q)
  have hb : B ≤ B*p := by
    simpa using Nat.mul_le_mul_left B (show 1 ≤ p by omega)
  calc
    f (n+q) = f (n+q+B*p) := (period_mul h (n+q) hnq B).symm
    _ = f (n+B*p+q) := by rw [Nat.add_right_comm]
    _ = f (n+B*p) := hq _ (Nat.le_trans hb (Nat.le_add_left _ _))
    _ = f n := period_mul h n hn B

/-- Exact earliest onset and least positive eventual period of (2,3,n). -/
theorem three_heap_exact :
    (∀ n ≥ 7, grundy [2,3] (n+4) = grundy [2,3] n) ∧
    (∀ A p : Nat, 0 < p → (∀ n ≥ A, grundy [2,3] (n+p) = grundy [2,3] n) →
      7 ≤ A ∧ 4 ≤ p) := by
  change (∀ n ≥ 7, g23 (n+4) = g23 n) ∧
    (∀ A p : Nat, 0 < p → (∀ n ≥ A, g23 (n+p) = g23 n) → 7 ≤ A ∧ 4 ≤ p)
  refine ⟨period23, ?_⟩
  intro A p hp h
  constructor
  · apply Nat.le_of_not_gt
    intro hn
    have bad := period_transfer hp h period23 6 (by omega)
    change g23 10 = g23 6 at bad
    simp [g23_prefix] at bad
  · apply Nat.le_of_not_gt
    intro hn
    have bad := period_transfer (by decide : 0 < 4) period23 h 7 (by decide)
    rcases (show p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl
    · change g23 8 = g23 7 at bad; simp [g23_prefix] at bad
    · change g23 9 = g23 7 at bad; simp [g23_prefix] at bad
    · change g23 10 = g23 7 at bad; simp [g23_prefix] at bad

theorem three_heap_word : [grundy [2,3] 7, grundy [2,3] 8, grundy [2,3] 9, grundy [2,3] 10] =
    [3,2,4,5] := by
  change [g23 7, g23 8, g23 9, g23 10] = [3,2,4,5]
  simp [g23_prefix]

theorem three_heap_trillion : grundy [2,3] (10^12) = 2 := by
  change g23 (10^12) = 2
  rw [show (10:Nat)^12 = 8 + 249999999998*4 by decide]
  rw [period_mul period23 8 (by decide)]
  exact g23_prefix.2.2.1

end ManyMinnie
