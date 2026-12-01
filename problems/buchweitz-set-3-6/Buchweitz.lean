import Init

/-! An infinite family of numerical semigroups with Buchweitz set {3,6}.
    The proofs use only Lean's standard library. -/

set_option autoImplicit false
namespace Buchweitz

/-- Membership in the sum of exactly n copies of a set of naturals. -/
def Sumset (A : Nat → Prop) : Nat → Nat → Prop
  | 0, x => x = 0
  | n + 1, x => ∃ a b, A a ∧ Sumset A n b ∧ x = a + b

/-- An enumeration with no repetitions certifies a finite cardinality. -/
def HasSize (P : Nat → Prop) (k : Nat) : Prop :=
  ∃ l : List Nat, l.Nodup ∧ (∀ x, x ∈ l ↔ P x) ∧ l.length = k

private theorem enumeration_le {l h : List Nat} (hl : l.Nodup)
    (sub : ∀ a ∈ l, a ∈ h) : l.length ≤ h.length := by
  induction l generalizing h with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp hl
    have hmem := sub x (by simp)
    have hrest : ∀ y ∈ xs, y ∈ h.erase x := by
      intro y hy
      have hne : y ≠ x := fun e => hx (e ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (sub y (by simp [hy]))
    have hlen := ih hs hrest
    have he := List.length_erase_of_mem hmem
    have hp : 0 < h.length := by
      cases h with
      | nil => simp at hmem
      | cons => simp
    simp only [List.length_cons]
    omega

theorem HasSize.unique {P : Nat → Prop} {k j : Nat}
    (hk : HasSize P k) (hj : HasSize P j) : k = j := by
  obtain ⟨l, hl, el, rfl⟩ := hk
  obtain ⟨h, hh, eh, rfl⟩ := hj
  exact Nat.le_antisymm
    (enumeration_le hl (fun a ha => (eh a).mpr ((el a).mp ha)))
    (enumeration_le hh (fun a ha => (el a).mpr ((eh a).mp ha)))

noncomputable def card (P : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ k, HasSize P k then Classical.choose h else 0

theorem HasSize.card_eq {P : Nat → Prop} {k : Nat} (h : HasSize P k) : card P = k := by
  classical
  have he : ∃ j, HasSize P j := ⟨k, h⟩
  unfold card
  rw [dif_pos he]
  exact (Classical.choose_spec he).unique h

/-- The signed excess used by Eliahou, García-García, Marín-Aragón and Vigneron-Tenorio. -/
noncomputable def beta (G : Nat → Prop) (n : Nat) : Int :=
  (card (Sumset G n) : Int) - (2 * (n : Int) - 1) * ((card G : Int) - 1)

def InBuch (G : Nat → Prop) (n : Nat) : Prop := 2 ≤ n ∧ 0 < beta G n

structure IsNumericalSemigroup (S : Nat → Prop) : Prop where
  zero_mem : S 0
  add_mem : ∀ a b, S a → S b → S (a+b)
  cofinite : ∃ c, ∀ x, c ≤ x → S x

/-- The scale is r+1. These linear forms keep natural subtraction out of the parameters. -/
def m (r : Nat) := 58*r+58
def top (r : Nat) := 116*r+114
def F (r : Nat) := 116*r+115
def Gap (r x : Nat) : Prop :=
  (0 < x ∧ x < m r) ∨ x = 73*r+72 ∨ x = 109*r+108 ∨
    x = 110*r+109 ∨ x = F r
def S (r x : Nat) : Prop := ¬ Gap r x

theorem actual_gaps (r : Nat) : (fun x => ¬ S r x) = Gap r := by
  classical
  funext x
  simp [S]

theorem semigroup (r : Nat) : IsNumericalSemigroup (S r) := by
  constructor
  · simp [S, Gap, m, F]
  · intro a b ha hb
    by_cases ea : a = 0
    · simpa [ea] using hb
    by_cases eb : b = 0
    · simpa [eb] using ha
    unfold S Gap m F at *
    omega
  · exact ⟨F r + 1, by intro x hx; unfold S Gap m F at *; omega⟩

theorem multiplicity (r : Nat) :
    0 < m r ∧ S r (m r) ∧ ∀ x, 0 < x → S r x → m r ≤ x := by
  unfold S Gap m F
  refine ⟨by omega, by omega, ?_⟩
  intro x hx h
  omega

theorem distinct_parameters {r s : Nat} (same : ∀ x, S r x ↔ S s x) : r = s := by
  obtain ⟨hr, mr, lr⟩ := multiplicity r
  obtain ⟨hs, ms, ls⟩ := multiplicity s
  have h1 := lr (m s) hs ((same _).mpr ms)
  have h2 := ls (m r) hr ((same _).mp mr)
  unfold m at h1 h2
  omega

theorem conductor (r : Nat) :
    (∀ x, 2*m r ≤ x → S r x) ∧ ¬ S r (2*m r-1) := by
  unfold S Gap m F
  constructor
  · intro x hx; omega
  · omega

private def Coin (a : Nat) : Prop := a = 0 ∨ a = 6 ∨ a = 7 ∨ a = 43
private def Low (r x : Nat) : Prop := ∃ a, Coin a ∧ x = (r+1)*a
private def A (r x : Nat) : Prop := Low r x ∨ (m r ≤ x ∧ x ≤ top r)

private theorem low_explicit (r x : Nat) :
    Low r x ↔ x=0 ∨ x=6*r+6 ∨ x=7*r+7 ∨ x=43*r+43 := by
  unfold Low Coin
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases ha with rfl | rfl | rfl | rfl <;> simp [Nat.add_mul, Nat.mul_comm]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨6, by simp, by simp [Nat.add_mul, Nat.mul_comm]⟩
    · exact ⟨7, by simp, by simp [Nat.add_mul, Nat.mul_comm]⟩
    · exact ⟨43, by simp, by simp [Nat.add_mul, Nat.mul_comm]⟩

private theorem reflected (r x y : Nat) (h : x+y=F r) : Gap r x ↔ A r y := by
  unfold Gap A
  rw [low_explicit]
  unfold m F top at *
  omega

private theorem reflect_sums {P Q : Nat → Prop} {f : Nat}
    (h : ∀ a, P a → ∃ b, Q b ∧ a+b=f) (n x : Nat) (hx : Sumset P n x) :
    ∃ y, Sumset Q n y ∧ x+y=n*f := by
  induction n generalizing x with
  | zero =>
    change x = 0 at hx
    exact ⟨0, rfl, by simp [hx]⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    obtain ⟨c,hc,ec⟩ := h a ha
    obtain ⟨d,hd,ed⟩ := ih b hb
    exact ⟨c+d, ⟨c,d,hc,hd,rfl⟩, by rw [Nat.succ_mul]; omega⟩

private theorem gap_to_A (r a : Nat) (ha : Gap r a) :
    ∃ b, A r b ∧ a+b=F r := by
  have h : a ≤ F r := by unfold Gap m F at *; omega
  have eq : a+(F r-a)=F r := by omega
  exact ⟨F r-a, (reflected _ _ _ eq).mp ha, eq⟩

private theorem A_to_gap (r a : Nat) (ha : A r a) :
    ∃ b, Gap r b ∧ a+b=F r := by
  have h : a ≤ F r := by
    unfold A at ha
    rw [low_explicit] at ha
    unfold F top m at *
    omega
  have eq : (F r-a)+a=F r := by omega
  exact ⟨F r-a, (reflected _ _ _ eq).mpr ha, by omega⟩

private theorem sum_bound {P : Nat → Prop} {d : Nat} (h : ∀ a, P a → a ≤ d)
    (n x : Nat) (hx : Sumset P n x) : x ≤ n*d := by
  induction n generalizing x with
  | zero => change x = 0 at hx; simp [hx]
  | succ n ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    have h1 := h a ha
    have h2 := ih b hb
    rw [Nat.succ_mul]
    omega

private theorem bound_A (r n x : Nat) (hx : Sumset (A r) n x) : x ≤ n*top r := by
  apply sum_bound (P := A r) _ n x hx
  intro a ha
  unfold A at ha
  rw [low_explicit] at ha
  unfold top m at *
  omega

/-- Every point of the long interval occurs, for every positive sum order. -/
private theorem long_interval (r k x : Nat) (lo : m r ≤ x) (hi : x ≤ (k+1)*top r) :
    Sumset (A r) (k+1) x := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.zero_add, Nat.one_mul] at hi
    exact ⟨x,0,Or.inr ⟨lo,hi⟩,rfl,by simp⟩
  | succ k ih =>
    have span : top r ≤ (k+1)*top r := by rw [Nat.succ_mul]; omega
    have md : m r ≤ top r := by unfold m top; omega
    rw [Nat.succ_mul] at hi
    by_cases tiny : x ≤ (k+1)*top r
    · exact ⟨0,x,Or.inl ((low_explicit r 0).mpr (Or.inl rfl)), ih x lo tiny,by simp⟩
    by_cases hole : x < 2*m r
    · let c := 6*r+6
      have ec : Low r c := (low_explicit _ _).mpr (Or.inr (Or.inl rfl))
      have bounds : m r ≤ x-c ∧ x-c ≤ (k+1)*top r := by
        dsimp [c]; unfold m top at *; omega
      exact ⟨c,x-c,Or.inl ec,ih _ bounds.1 bounds.2,by dsimp [c]; unfold m top at *; omega⟩
    by_cases near : x ≤ m r + top r
    · exact ⟨x-m r,m r,Or.inr ⟨by omega,by omega⟩,ih _ (Nat.le_refl _) (by omega),by omega⟩
    · exact ⟨top r,x-top r,Or.inr ⟨md,Nat.le_refl _⟩,ih _ (by omega) (by omega),by omega⟩

private theorem scale_sum (r n y : Nat) (hy : Sumset Coin n y) :
    Sumset (A r) n ((r+1)*y) := by
  induction n generalizing y with
  | zero =>
    change y = 0 at hy
    change (r+1)*y = 0
    simp [hy]
  | succ n ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hy
    exact ⟨(r+1)*a,(r+1)*b,Or.inl ⟨a,ha,rfl⟩,ih b hb,Nat.mul_add ..⟩

private theorem unscale_small (r n x : Nat) (hx : Sumset (A r) n x) (small : x < m r) :
    ∃ y, Sumset Coin n y ∧ x=(r+1)*y := by
  induction n generalizing x with
  | zero =>
    change x = 0 at hx
    exact ⟨0,rfl,by simp [hx]⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    have low : Low r a := ha.resolve_right (by omega)
    obtain ⟨u,hu,rfl⟩ := low
    obtain ⟨v,hv,ev⟩ := ih b hb (by omega)
    exact ⟨u+v,⟨u,v,hu,hv,rfl⟩,by rw [Nat.mul_add,ev]⟩

/-- Truncated sumset certificates, with the last row repeated after order eight. -/
private def row : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 6, 7, 43]
  | 2 => [0, 6, 7, 12, 13, 14, 43, 49, 50]
  | 3 => [0, 6, 7, 12, 13, 14, 18, 19, 20, 21, 43, 49, 50, 55, 56, 57]
  | 4 => [0, 6, 7, 12, 13, 14, 18, 19, 20, 21, 24, 25, 26, 27, 28, 43, 49, 50, 55, 56, 57]
  | 5 => [0, 6, 7, 12, 13, 14, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 43, 49, 50, 55, 56, 57]
  | 6 => [0, 6, 7, 12, 13, 14, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 49, 50, 55, 56, 57]
  | 7 => [0, 6, 7, 12, 13, 14, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 55, 56, 57]
  | _+8 => [0, 6, 7, 12, 13, 14, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57]

private noncomputable def grow (l : List Nat) : List Nat :=
  (List.range 58).filter fun x => decide
    (x ∈ l ∨ (6 ≤ x ∧ x-6 ∈ l) ∨ (7 ≤ x ∧ x-7 ∈ l) ∨ (43 ≤ x ∧ x-43 ∈ l))

private theorem grow_spec (l : List Nat) (x : Nat) :
    x ∈ grow l ↔ x < 58 ∧ ∃ a b, Coin a ∧ b ∈ l ∧ x = a+b := by
  simp only [grow, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    rcases h with h | ⟨le,h⟩ | ⟨le,h⟩ | ⟨le,h⟩
    · exact ⟨0,x,Or.inl rfl,h,by omega⟩
    · exact ⟨6,x-6,Or.inr (Or.inl rfl),h,by omega⟩
    · exact ⟨7,x-7,Or.inr (Or.inr (Or.inl rfl)),h,by omega⟩
    · exact ⟨43,x-43,Or.inr (Or.inr (Or.inr rfl)),h,by omega⟩
  · rintro ⟨hx,a,b,ha,hb,rfl⟩
    refine ⟨hx,?_⟩
    rcases ha with rfl | rfl | rfl | rfl <;> simp [hb]

private theorem row_step (n : Nat) : row (n+1) = grow (row n) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _+8 => change row 9 = grow (row 8); decide

private theorem row_nodup (n : Nat) : (row n).Nodup := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | _+8 => change (row 8).Nodup; decide

private theorem row_spec (n x : Nat) :
    x ∈ row n ↔ x < 58 ∧ Sumset Coin n x := by
  induction n generalizing x with
  | zero =>
    simp [row, Sumset]
    omega
  | succ n ih =>
    rw [row_step, grow_spec]
    constructor
    · rintro ⟨hx,a,b,ha,hb,e⟩
      exact ⟨hx,a,b,ha,((ih b).mp hb).2,e⟩
    · rintro ⟨hx,a,b,ha,hb,e⟩
      exact ⟨hx,a,b,ha,(ih b).mpr ⟨by omega,hb⟩,e⟩

private theorem nodup_image {l : List Nat} {f : Nat → Nat} (hl : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a=b) : (l.map f).Nodup :=
  List.pairwise_map.mpr (hl.imp_of_mem (fun ha hb ab eq => ab (inj _ ha _ hb eq)))

private theorem below_cut (r y : Nat) : (r+1)*y < m r ↔ y < 58 := by
  have e : m r = (r+1)*58 := by simp [m, Nat.add_mul, Nat.mul_comm]
  rw [e, Nat.mul_lt_mul_left (by omega : 0 < r+1)]

private theorem scaled_mem (r n x : Nat) :
    x ∈ (row n).map (fun y => (r+1)*y) ↔ x < m r ∧ Sumset (A r) n x := by
  rw [List.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨h1,h2⟩ := (row_spec n y).mp hy
    exact ⟨(below_cut r y).mpr h1,scale_sum r n y h2⟩
  · rintro ⟨small,h⟩
    obtain ⟨y,hy,rfl⟩ := unscale_small r n x h small
    exact ⟨y,(row_spec n y).mpr ⟨(below_cut r y).mp small,hy⟩,rfl⟩

private theorem size_A (r k : Nat) : HasSize (Sumset (A r) (k+1))
    ((row (k+1)).length + ((k+1)*top r + 1 - m r)) := by
  let u := (row (k+1)).map (fun y => (r+1)*y)
  let v := (List.range ((k+1)*top r + 1 - m r)).map (fun y => m r + y)
  have middle (x : Nat) : x ∈ v ↔ m r ≤ x ∧ x ≤ (k+1)*top r := by
    simp only [v, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨y,hy,rfl⟩; omega
    · rintro ⟨h1,h2⟩
      exact ⟨x - m r,by omega,by omega⟩
  have hu : u.Nodup := nodup_image (row_nodup _) (fun _ _ _ _ h =>
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < r+1) h)
  have hv : v.Nodup := nodup_image List.nodup_range (fun _ _ _ _ h => by omega)
  refine ⟨u ++ v, List.pairwise_append.mpr ⟨hu,hv,?_⟩,?_,?_⟩
  · intro a ha b hb
    have h1 := ((scaled_mem r (k+1) a).mp ha).1
    have h2 := ((middle b).mp hb).1
    omega
  · intro x
    rw [List.mem_append, middle]
    change (_ ∈ (row (k+1)).map _ ∨ _) ↔ _
    rw [scaled_mem]
    constructor
    · rintro (⟨_,h⟩ | ⟨h1,h2⟩)
      · exact h
      · exact long_interval r k x h1 h2
    · intro h
      by_cases small : x < m r
      · exact Or.inl ⟨small,h⟩
      · exact Or.inr ⟨by omega,bound_A r (k+1) x h⟩
  · simp [u,v]

private theorem size_gap_sums (r k : Nat) : HasSize (Sumset (Gap r) (k+1))
    ((row (k+1)).length + ((k+1)*top r + 1 - m r)) := by
  obtain ⟨l,hl,el,len⟩ := size_A r k
  let f := (k+1)*F r
  have bounded (a : Nat) (ha : a ∈ l) : a ≤ f := by
    obtain ⟨b,_,e⟩ := reflect_sums (A_to_gap r) (k+1) a ((el a).mp ha)
    dsimp [f]; omega
  refine ⟨l.map (fun y => f-y),nodup_image hl ?_,?_,by simpa using len⟩
  · intro a ha b hb e
    have ea := bounded a ha
    have eb := bounded b hb
    omega
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,hb,e⟩ := reflect_sums (A_to_gap r) (k+1) a ((el a).mp ha)
      have eq : f-a=b := by dsimp [f]; omega
      simpa [eq] using hb
    · intro h
      obtain ⟨a,ha,e⟩ := reflect_sums (gap_to_A r) (k+1) x h
      exact ⟨a,(el a).mpr ha,by dsimp [f]; omega⟩

private theorem size_gap (r : Nat) : HasSize (Gap r) (m r+3) := by
  obtain ⟨l,hl,el,hlen⟩ := size_gap_sums r 0
  refine ⟨l,hl,?_,?_⟩
  · intro x
    rw [el]
    simp [Sumset]
  · simp [row, m, top] at hlen ⊢
    omega

/-- Integer cancellation leaves only an unscaled, 58-position computation. -/
theorem beta_formula (r k : Nat) :
    beta (Gap r) (k+1) = ((row (k+1)).length : Int) - (6*(k : Int)+3) := by
  rw [beta, (size_gap_sums r k).card_eq, (size_gap r).card_eq]
  have enough : m r ≤ (k+1)*top r+1 := by
    rw [Nat.succ_mul]; unfold m top; omega
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.ofNat_sub enough]
  unfold top m
  simp only [Int.natCast_add, Int.natCast_mul]
  grind

/-- Exact membership in the Buchweitz set, uniformly over all scales and sum orders. -/
theorem buchweitz_exact (r n : Nat) : InBuch (Gap r) n ↔ n=3 ∨ n=6 := by
  cases n with
  | zero => simp [InBuch]
  | succ k =>
    unfold InBuch
    rw [beta_formula]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | j+8 =>
      change (2 ≤ j+8+1 ∧ (0 : Int) < 43 - (6 * ((j+8 : Nat) : Int) + 3)) ↔ _
      omega

def IsInterval (P : Nat → Prop) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → P i → P k → P j

/-- A peak-shaped (weakly increasing, then weakly decreasing) function has
    interval strict upper level sets. This formulation includes monotone sequences. -/
def HasNoValley (f : Nat → Int) : Prop :=
  ∀ i j k, 2 ≤ i → i ≤ j → j ≤ k → min (f i) (f k) ≤ f j

theorem noninterval (r : Nat) : ¬ IsInterval (InBuch (Gap r)) := by
  intro h
  have bad := h 3 4 6 (by decide) (by decide)
    ((buchweitz_exact r 3).mpr (Or.inl rfl)) ((buchweitz_exact r 6).mpr (Or.inr rfl))
  have := (buchweitz_exact r 4).mp bad
  omega

theorem nonunimodal (r : Nat) : ¬ HasNoValley (beta (Gap r)) := by
  intro h
  have valley := h 3 4 6 (by decide) (by decide) (by decide)
  rw [beta_formula r 2,beta_formula r 3,beta_formula r 5] at valley
  exact (by decide : ¬ min ((16:Int)-(6*2+3)) (34-(6*5+3)) ≤ 21-(6*3+3)) valley

theorem no_peak (r : Nat) : ¬ ∃ p : Nat,
    (∀ i j, 2 ≤ i → i ≤ j → j ≤ p → beta (Gap r) i ≤ beta (Gap r) j) ∧
    (∀ i j, 2 ≤ i → p ≤ i → i ≤ j → beta (Gap r) j ≤ beta (Gap r) i) := by
  rintro ⟨p,up,down⟩
  have b3 : beta (Gap r) 3 = 1 := beta_formula r 2
  have b4 : beta (Gap r) 4 = 0 := beta_formula r 3
  have b6 : beta (Gap r) 6 = 1 := beta_formula r 5
  by_cases h : 4 ≤ p
  · have := up 3 4 (by decide) (by decide) h
    omega
  · have := down 4 6 (by decide) (by omega) (by decide)
    omega

/-- The ordinary complement of the semigroup has the stated genus and Buchweitz set. -/
theorem family_theorem (r : Nat) : IsNumericalSemigroup (S r) ∧
    card (fun x => ¬ S r x) = m r + 3 ∧
    ∀ n, InBuch (fun x => ¬ S r x) n ↔ n=3 ∨ n=6 := by
  rw [actual_gaps]
  exact ⟨semigroup r,(size_gap r).card_eq,buchweitz_exact r⟩

end Buchweitz

#check Buchweitz.buchweitz_exact
#check Buchweitz.family_theorem
