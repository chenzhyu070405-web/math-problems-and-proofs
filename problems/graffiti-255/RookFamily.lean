import FiniteBounds

/-!
# A family of self-centered rook graphs

Two rows belong to each of `k` hubs.  The board has `k*k` columns.
The vertex `z` is adjacent to every hub.
-/

namespace Graffiti255.Rook

abbrev Row (k : Nat) := Fin k × Bool

inductive Vertex (k : Nat) where
  | cell (r : Row k) (c : Fin (k*k))
  | hub (g : Fin k)
  | z
  deriving DecidableEq

private theorem nodupMap {α β : Type} {l : List α} (h : l.Nodup) {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact h.imp (fun {a b} hab eq => hab (hf a b eq))

private theorem nodupAppend {α : Type} {a b : List α} (ha : a.Nodup) (hb : b.Nodup)
    (hd : ∀ x, x ∈ a → x ∉ b) : (a ++ b).Nodup := by
  exact List.pairwise_append.mpr ⟨ha, hb, fun x hx y hy he => hd x hx (he ▸ hy)⟩

private theorem nodupFibers {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ x, (f x).Nodup)
    (hd : ∀ a b y, y ∈ f a → y ∈ f b → a = b) : (l.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · exact fun x _ => hf x
  · apply hl.imp
    intro a b ne x hx y hy eq
    subst y
    exact ne (hd a b x hx hy)

private theorem lengthFibers {α β : Type} (l : List α) {f : α → List β} {m : Nat}
    (h : ∀ x, (f x).length = m) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, h, Nat.succ_mul, Nat.add_comm]

def rows (k : Nat) : List (Row k) :=
  (List.finRange k).flatMap fun g => [(g, false), (g, true)]

private theorem rows_nodup (k : Nat) : (rows k).Nodup := by
  apply nodupFibers (List.nodup_finRange k)
  · intro x
    simp
  · intro a b y ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with h | h <;> rcases hb with j | j <;> exact congrArg Prod.fst (h.symm.trans j)

@[simp] private theorem mem_rows {k : Nat} (r : Row k) : r ∈ rows k := by
  rcases r with ⟨g, b⟩
  cases b <;> simp [rows]

@[simp] private theorem length_rows (k : Nat) : (rows k).length = 2*k := by
  unfold rows
  rw [lengthFibers _ (m := 2) (by simp), List.length_finRange, Nat.mul_comm]

def row {k : Nat} (r : Row k) : List (Vertex k) :=
  (List.finRange (k*k)).map (Vertex.cell r)

private theorem mem_row {k : Nat} {v : Vertex k} {r : Row k} :
    v ∈ row r ↔ ∃ c, Vertex.cell r c = v := by simp [row]

@[simp] private theorem cell_mem_row {k : Nat} {r s : Row k} {c : Fin (k*k)} :
    Vertex.cell r c ∈ row s ↔ s = r := by simp [mem_row]

private theorem row_nodup {k : Nat} (r : Row k) : (row r).Nodup :=
  nodupMap (List.nodup_finRange _) (by intro a b eq; cases eq; rfl)

@[simp] private theorem length_row {k : Nat} (r : Row k) : (row r).length = k*k := by simp [row]

def board (k : Nat) : List (Vertex k) := (rows k).flatMap row
def hubs (k : Nat) : List (Vertex k) := (List.finRange k).map Vertex.hub
def vertices (k : Nat) : List (Vertex k) := board k ++ hubs k ++ [.z]

private theorem board_nodup (k : Nat) : (board k).Nodup := by
  apply nodupFibers (rows_nodup k) row_nodup
  intro a b y ha hb
  obtain ⟨c, rfl⟩ := mem_row.mp ha
  exact (cell_mem_row.mp hb).symm

private theorem hubs_nodup (k : Nat) : (hubs k).Nodup :=
  nodupMap (List.nodup_finRange _) (by intro a b eq; cases eq; rfl)

private theorem vertices_nodup (k : Nat) : (vertices k).Nodup := by
  apply nodupAppend
  · apply nodupAppend (board_nodup _) (hubs_nodup _)
    intro x hx
    obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hx
    obtain ⟨c, rfl⟩ := mem_row.mp hr
    simp [hubs]
  · simp
  · intro x hx hz
    simp only [List.mem_singleton] at hz
    subst x
    simp [board, mem_row, hubs] at hx

@[simp] private theorem mem_vertices {k : Nat} (v : Vertex k) : v ∈ vertices k := by
  cases v with
  | cell r c =>
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨r, mem_rows r, cell_mem_row.mpr rfl⟩
  | hub g => simp [vertices, hubs]
  | z => simp [vertices]

def order (k : Nat) : Nat := 2*k*(k*k)+k+1

@[simp] private theorem length_vertices (k : Nat) : (vertices k).length = order k := by
  simp [vertices, board, hubs, lengthFibers _ length_row, order, Nat.add_assoc]

def coords {k : Nat} (i : Fin (order k)) : Vertex k :=
  (vertices k)[i.val]'(by rw [length_vertices]; exact i.isLt)

def label {k : Nat} (v : Vertex k) : Fin (order k) :=
  ⟨(vertices k).idxOf v, by rw [← length_vertices]; exact List.idxOf_lt_length_iff.mpr (mem_vertices v)⟩

@[simp] theorem coords_label {k : Nat} (v : Vertex k) : coords (label v) = v :=
  List.getElem_idxOf _

@[simp] theorem label_coords {k : Nat} (i : Fin (order k)) : label (coords i) = i :=
  Fin.ext ((vertices_nodup k).idxOf_getElem i.val _)

def Adj {k : Nat} : Vertex k → Vertex k → Prop
  | .cell r c, .cell s d => (r = s ∧ c ≠ d) ∨ (r ≠ s ∧ c = d)
  | .cell r _, .hub g | .hub g, .cell r _ => r.1 = g
  | .hub _, .z | .z, .hub _ => True
  | _, _ => False

instance {k : Nat} (a b : Vertex k) : Decidable (Adj a b) := by
  cases a <;> cases b <;> unfold Adj <;> infer_instance

private theorem adj_swap {k : Nat} {a b : Vertex k} : Adj a b ↔ Adj b a := by
  cases a <;> cases b <;> simp [Adj, eq_comm]

private theorem adj_irrefl {k : Nat} (a : Vertex k) : ¬Adj a a := by
  cases a <;> simp [Adj]

def graph (k : Nat) : Graph (order k) where
  edge x y := decide (Adj (coords x) (coords y))
  symm x y := by
    by_cases h : Adj (coords x) (coords y)
    · simp [h, adj_swap.mp h]
    · simpa [h] using (fun h' : Adj (coords y) (coords x) => h (adj_swap.mpr h'))
  loopless x := by simp [adj_irrefl]

@[simp] theorem edge_true {k : Nat} {x y : Fin (order k)} :
    (graph k).edge x y = true ↔ Adj (coords x) (coords y) := by simp [graph]

private def Near {k : Nat} (a b : Vertex k) : Prop :=
  a = b ∨ Adj a b ∨ ∃ v, Adj a v ∧ Adj v b

private theorem near_swap {k : Nat} {a b : Vertex k} (h : Near a b) : Near b a := by
  rcases h with e | e | ⟨v, h, j⟩
  · exact Or.inl e.symm
  · exact Or.inr (Or.inl (adj_swap.mp e))
  · exact Or.inr (Or.inr ⟨v, adj_swap.mp j, adj_swap.mp h⟩)

private theorem cell_hub_near {k : Nat} (r : Row k) (c : Fin (k*k)) (g : Fin k) :
    Near (.cell r c) (.hub g) := by
  by_cases h : r.1 = g
  · exact Or.inr (Or.inl h)
  · have ne : r ≠ (g, false) := fun e => h (congrArg Prod.fst e)
    exact Or.inr (Or.inr ⟨.cell (g, false) c, Or.inr ⟨ne, rfl⟩, rfl⟩)

private theorem cell_z_near {k : Nat} (r : Row k) (c : Fin (k*k)) :
    Near (.cell r c) .z :=
  Or.inr (Or.inr ⟨.hub r.1, rfl, trivial⟩)

private theorem all_near {k : Nat} (a b : Vertex k) : Near a b := by
  cases a with
  | cell r c =>
    cases b with
    | cell s d =>
      by_cases hr : r = s <;> by_cases hc : c = d
      · exact Or.inl (by rw [hr, hc])
      · exact Or.inr (Or.inl (Or.inl ⟨hr, hc⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨hr, hc⟩))
      · exact Or.inr (Or.inr ⟨.cell r d, Or.inl ⟨rfl, hc⟩, Or.inr ⟨hr, rfl⟩⟩)
    | hub g => exact cell_hub_near r c g
    | z => exact cell_z_near r c
  | hub g =>
    cases b with
    | cell r c => exact near_swap (cell_hub_near r c g)
    | hub h => exact Or.inr (Or.inr ⟨.z, trivial, trivial⟩)
    | z => exact Or.inr (Or.inl trivial)
  | z =>
    cases b with
    | cell r c => exact near_swap (cell_z_near r c)
    | hub g => exact Or.inr (Or.inl trivial)
    | z => exact Or.inl rfl

theorem covers_two {k : Nat} (x : Fin (order k)) : (graph k).Covers x 2 := by
  intro y
  rcases all_near (coords x) (coords y) with eq | one | ⟨v, h, j⟩
  · exact Or.inl (by simpa only [label_coords] using congrArg label eq)
  · exact Or.inr ⟨y, edge_true.mpr one, Or.inl rfl⟩
  · exact Or.inr ⟨label v, edge_true.mpr (by simpa using h), Or.inr ⟨y, edge_true.mpr (by simpa using j), rfl⟩⟩

theorem connected (k : Nat) : (graph k).Connected := fun x y => ⟨2, covers_two x y⟩

private theorem has_non_neighbor {k : Nat} (hk : 2 ≤ k) (v : Vertex k) :
    ∃ w, v ≠ w ∧ ¬Adj v w := by
  let g₀ : Fin k := ⟨0, by omega⟩
  let g₁ : Fin k := ⟨1, by omega⟩
  let c₀ : Fin (k*k) := ⟨0, Nat.mul_pos (by omega) (by omega)⟩
  cases v with
  | cell r c => exact ⟨.z, by simp, by simp [Adj]⟩
  | hub g =>
    by_cases h : g = g₀
    · exact ⟨.hub g₁, by subst g; simp [g₀, g₁], by simp [Adj]⟩
    · exact ⟨.hub g₀, by simpa using h, by simp [Adj]⟩
  | z => exact ⟨.cell (g₀, false) c₀, by simp, by simp [Adj]⟩

theorem no_radius_one {k : Nat} (hk : 2 ≤ k) (x : Fin (order k)) : ¬(graph k).Covers x 1 := by
  intro cover
  obtain ⟨w, different, nonedge⟩ := has_non_neighbor hk (coords x)
  rcases cover (label w) with eq | ⟨j, e, eq⟩
  · apply different
    simpa only [coords_label] using congrArg coords eq
  · change j = label w at eq
    subst j
    exact nonedge (by simpa using edge_true.mp e)

theorem all_centers {k : Nat} (hk : 2 ≤ k) (x : Fin (order k)) : (graph k).IsCenter x := by
  intro y d cover w
  by_cases h : 2 ≤ d
  · exact (graph k).within_mono (covers_two x w) h
  · exact False.elim (no_radius_one hk y (fun u => (graph k).within_mono (cover u) (by omega)))

theorem center_count {k : Nat} (hk : 2 ≤ k) : (graph k).centerCount = order k := by
  classical
  unfold Graph.centerCount
  rw [List.filter_eq_self.mpr (fun x _ => decide_eq_true (all_centers hk x)), List.length_finRange]

private theorem label_inj {k : Nat} (v w : Vertex k) (e : label v = label w) : v = w := by
  simpa only [coords_label] using congrArg coords e

def dominatingList (k : Nat) : List (Fin (order k)) :=
  (Vertex.z :: hubs k).map label

private theorem dominatingList_spec {k : Nat} (hk : 1 ≤ k) :
    (dominatingList k).Nodup ∧ (dominatingList k).length = k + 1 ∧
    (graph k).TotallyDominates (dominatingList k) := by
  constructor
  · apply nodupMap _ label_inj
    exact List.nodup_cons.mpr ⟨by simp [hubs], hubs_nodup _⟩
  constructor
  · simp [dominatingList, hubs]
  · intro w
    have h (v : Vertex k) : ∃ u, u ∈ Vertex.z :: hubs k ∧ Adj v u := by
      cases v with
      | cell r c => exact ⟨.hub r.1, by simp [hubs], rfl⟩
      | hub g => exact ⟨.z, by simp, trivial⟩
      | z => exact ⟨.hub ⟨0, by omega⟩, by simp [hubs], trivial⟩
    obtain ⟨u, hu, adj⟩ := h (coords w)
    exact ⟨label u, List.mem_map.mpr ⟨u, hu, rfl⟩, edge_true.mpr (by simpa using adj)⟩

private def neighborhood {k : Nat} (a b : Vertex k) : List (Fin (order k)) :=
  (List.finRange (order k)).filter (fun x => (graph k).edge (label a) x || (graph k).edge (label b) x)

private theorem neighborhood_mem {k : Nat} {a b : Vertex k} {x : Fin (order k)} :
    x ∈ neighborhood a b ↔ Adj a (coords x) ∨ Adj b (coords x) := by
  simp [neighborhood]

private theorem neighborhood_le {k : Nat} {a b : Vertex k} (L : List (Vertex k))
    (h : ∀ v, Adj a v ∨ Adj b v → v ∈ L) : (neighborhood a b).length ≤ L.length := by
  have nd : (neighborhood a b).Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_finRange _)
  have bound := nd.length_le_of_subset (l₂ := L.map label) (by
    intro x hx
    exact List.mem_map.mpr ⟨coords x, h _ (neighborhood_mem.mp hx), label_coords x⟩)
  simpa using bound

private theorem neighborhood_eq {k : Nat} {a b : Vertex k} (L : List (Vertex k))
    (hn : L.Nodup) (h : ∀ v, v ∈ L ↔ Adj a v ∨ Adj b v) :
    (neighborhood a b).length = L.length := by
  apply Nat.le_antisymm (neighborhood_le L fun v => (h v).mpr)
  have bound := (nodupMap hn label_inj).length_le_of_subset (l₂ := neighborhood a b) (by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact neighborhood_mem.mpr (by simpa only [coords_label] using (h v).mp hv))
  simpa using bound

private theorem neighborhood_comm {k : Nat} (a b : Vertex k) : neighborhood a b = neighborhood b a := by
  simp only [neighborhood, Bool.or_comm]

private def omitRow {k : Nat} (r : Row k) := (rows k).erase r
private def omitTwo {k : Nat} (r s : Row k) := (omitRow r).erase s

@[simp] private theorem mem_omit {k : Nat} {r t : Row k} : t ∈ omitRow r ↔ t ≠ r := by
  simp [omitRow, (rows_nodup k).mem_erase_iff]

@[simp] private theorem mem_omitTwo {k : Nat} {r s t : Row k} : t ∈ omitTwo r s ↔ t ≠ s ∧ t ≠ r := by
  have nd : (omitRow r).Nodup := List.Nodup.erase r (rows_nodup k)
  simp [omitTwo, nd.mem_erase_iff]

@[simp] private theorem length_omit {k : Nat} (r : Row k) : (omitRow r).length = 2*k-1 := by
  simp [omitRow, List.length_erase_of_mem (mem_rows r)]

private theorem length_omitTwo {k : Nat} {r s : Row k} (h : r ≠ s) :
    (omitTwo r s).length = 2*k - 2 := by
  rw [omitTwo, List.length_erase_of_mem (mem_omit.mpr (Ne.symm h)), length_omit]
  omega

private def colOn {k : Nat} (rs : List (Row k)) (c : Fin (k*k)) : List (Vertex k) :=
  rs.map (fun r => .cell r c)

@[simp] private theorem length_colOn {k : Nat} (rs : List (Row k)) (c : Fin (k*k)) :
    (colOn rs c).length = rs.length := by simp [colOn]

@[simp] private theorem cell_mem_colOn {k : Nat} {rs : List (Row k)} {r : Row k} {c d : Fin (k*k)} :
    Vertex.cell r c ∈ colOn rs d ↔ r ∈ rs ∧ d = c := by
  constructor
  · intro h
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨hs, rfl⟩
  · rintro ⟨hr, rfl⟩
    exact List.mem_map.mpr ⟨r, hr, rfl⟩

@[simp] private theorem hub_not_mem_row {k : Nat} (r : Row k) (g : Fin k) :
    Vertex.hub g ∉ row r := by simp [mem_row]

@[simp] private theorem z_not_mem_row {k : Nat} (r : Row k) : Vertex.z ∉ row r := by simp [mem_row]

@[simp] private theorem hub_not_mem_colOn {k : Nat} (rs : List (Row k)) (c : Fin (k*k)) (g : Fin k) :
    Vertex.hub g ∉ colOn rs c := by simp [colOn]

@[simp] private theorem z_not_mem_colOn {k : Nat} (rs : List (Row k)) (c : Fin (k*k)) :
    Vertex.z ∉ colOn rs c := by simp [colOn]

private def horizontal {k : Nat} (r : Row k) (c d : Fin (k*k)) :=
  row r ++ colOn (omitRow r) c ++ colOn (omitRow r) d ++ [.hub r.1]

private def endHubs {k : Nat} (r s : Row k) : List (Vertex k) :=
  if r.1 = s.1 then [.hub r.1] else [.hub r.1, .hub s.1]

@[simp] private theorem mem_endHubs {k : Nat} {r s : Row k} {v : Vertex k} :
    v ∈ endHubs r s ↔ v = .hub r.1 ∨ v = .hub s.1 := by
  by_cases h : r.1 = s.1 <;> simp [endHubs, h]

private theorem endHubs_nodup {k : Nat} (r s : Row k) : (endHubs r s).Nodup := by
  by_cases h : r.1 = s.1 <;> simp [endHubs, h]

private def vertical {k : Nat} (r s : Row k) (c : Fin (k*k)) :=
  row r ++ row s ++ colOn (omitTwo r s) c ++ endHubs r s

private theorem horizontal_mem {k : Nat} (r : Row k) {c d : Fin (k*k)} (ne : c ≠ d) (v : Vertex k) :
    v ∈ horizontal r c d ↔ Adj (.cell r c) v ∨ Adj (.cell r d) v := by
  cases v with
  | cell t e =>
    by_cases h : r = t
    · subst t
      by_cases hc : c = e
      · subst e
        simp [horizontal, Adj, Ne.symm ne]
      · simp [horizontal, Adj, hc]
    · simp [horizontal, Adj, h, Ne.symm h]
  | hub g => simp [horizontal, Adj, eq_comm]
  | z => simp [horizontal, Adj]

private theorem vertical_mem {k : Nat} {r s : Row k} (ne : r ≠ s) (c : Fin (k*k)) (v : Vertex k) :
    v ∈ vertical r s c ↔ Adj (.cell r c) v ∨ Adj (.cell s c) v := by
  cases v with
  | cell t e =>
    by_cases h : r = t
    · subst t
      by_cases hc : c = e <;> simp [vertical, Adj, Ne.symm ne, hc]
    · by_cases j : s = t
      · subst t
        by_cases hc : c = e <;> simp [vertical, Adj, ne, hc]
      · simp [vertical, Adj, h, Ne.symm h, j, Ne.symm j]
  | hub g => simp [vertical, Adj, eq_comm]
  | z => simp [vertical, Adj]

private theorem colOn_nodup {k : Nat} {rs : List (Row k)} (nd : rs.Nodup) (c : Fin (k*k)) :
    (colOn rs c).Nodup :=
  nodupMap nd (by intro a b eq; cases eq; rfl)

private theorem horizontal_nodup {k : Nat} (r : Row k) {c d : Fin (k*k)} (ne : c ≠ d) :
    (horizontal r c d).Nodup := by
  have nd : (omitRow r).Nodup := List.Nodup.erase _ (rows_nodup k)
  apply nodupAppend
  · apply nodupAppend
    · apply nodupAppend (row_nodup _) (colOn_nodup nd _)
      intro x hx hy
      obtain ⟨e, rfl⟩ := mem_row.mp hx
      exact mem_omit.mp (cell_mem_colOn.mp hy).1 rfl
    · exact colOn_nodup nd _
    · intro x hx hy
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      simp [Ne.symm (mem_omit.mp hs), ne] at hx
  · simp
  · intro x hx hy
    have eq : x = Vertex.hub r.1 := List.mem_singleton.mp hy
    subst x
    simp at hx

private theorem vertical_nodup {k : Nat} {r s : Row k} (ne : r ≠ s) (c : Fin (k*k)) :
    (vertical r s c).Nodup := by
  apply nodupAppend
  · apply nodupAppend
    · apply nodupAppend (row_nodup _) (row_nodup _)
      intro x hx hy
      obtain ⟨d, rfl⟩ := mem_row.mp hx
      exact ne (cell_mem_row.mp hy).symm
    · exact colOn_nodup (List.Nodup.erase _ (List.Nodup.erase _ (rows_nodup k))) _
    · intro x hx hy
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
      have p := mem_omitTwo.mp ht
      simp [Ne.symm p.1, Ne.symm p.2] at hx
  · exact endHubs_nodup _ _
  · intro x hx hy
    rcases mem_endHubs.mp hy with rfl | rfl <;> simp at hx

private theorem horizontal_size {k : Nat} (r : Row k) {c d : Fin (k*k)} (ne : c ≠ d) :
    (neighborhood (.cell r c) (.cell r d)).length = k*k+4*k-1 := by
  rw [neighborhood_eq _ (horizontal_nodup r ne) (horizontal_mem r ne)]
  have pos := r.1.isLt
  simp [horizontal]
  omega

private theorem vertical_size {k : Nat} {r s : Row k} (ne : r ≠ s) (c : Fin (k*k)) :
    (neighborhood (.cell r c) (.cell s c)).length =
      if r.1 = s.1 then 2*(k*k)+2*k-1 else 2*(k*k)+2*k := by
  rw [neighborhood_eq _ (vertical_nodup ne c) (vertical_mem ne c)]
  have pos := r.1.isLt
  by_cases same : r.1 = s.1 <;> simp [vertical, endHubs, same, length_omitTwo ne] <;> omega

private def block {k : Nat} (g : Fin k) : List (Vertex k) :=
  row (g, false) ++ row (g, true)

@[simp] private theorem length_block {k : Nat} (g : Fin k) : (block g).length = 2*(k*k) := by
  simp [block, Nat.two_mul]

@[simp] private theorem cell_mem_block {k : Nat} {g : Fin k} {r : Row k} {c : Fin (k*k)} :
    Vertex.cell r c ∈ block g ↔ r.1 = g := by
  rcases r with ⟨h, b⟩
  cases b <;> simp [block, eq_comm]

private def cellHub {k : Nat} (g : Fin k) (c : Fin (k*k)) :=
  block g ++ colOn (omitTwo (g, false) (g, true)) c ++ [.hub g, .z]

@[simp] private theorem mem_other_rows {k : Nat} {g : Fin k} {r : Row k} :
    r ∈ omitTwo (g, false) (g, true) ↔ r.1 ≠ g := by
  rcases r with ⟨h, b⟩
  cases b <;> simp

private theorem cellHub_mem {k : Nat} (r : Row k) (c : Fin (k*k)) (v : Vertex k) :
    v ∈ cellHub r.1 c ↔ Adj (.hub r.1) v ∨ Adj (.cell r c) v := by
  cases v with
  | cell s d =>
    by_cases h : s.1 = r.1
    · simp [cellHub, Adj, h]
    · have ne : r ≠ s := fun e => h (congrArg Prod.fst e.symm)
      have t : s ≠ (r.1, true) := fun e => h (by rw [e])
      have f : s ≠ (r.1, false) := fun e => h (by rw [e])
      simp [cellHub, Adj, h, ne, t, f]
  | hub g => simp [cellHub, block, Adj, eq_comm]
  | z => simp [cellHub, block, Adj]

private theorem block_nodup {k : Nat} (g : Fin k) : (block g).Nodup := by
  apply nodupAppend (row_nodup _) (row_nodup _)
  intro x hx
  obtain ⟨c, rfl⟩ := mem_row.mp hx
  simp

private theorem cellHub_nodup {k : Nat} (g : Fin k) (c : Fin (k*k)) : (cellHub g c).Nodup := by
  apply nodupAppend
  · apply nodupAppend (block_nodup _)
    · exact colOn_nodup (List.Nodup.erase _ (List.Nodup.erase _ (rows_nodup k))) _
    · intro x inBlock inCol
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp inCol
      exact mem_other_rows.mp hr (cell_mem_block.mp inBlock)
  · simp
  · intro x hx h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [block] at hx

private theorem cellHub_size {k : Nat} (r : Row k) (c : Fin (k*k)) :
    (neighborhood (.hub r.1) (.cell r c)).length = 2*(k*k)+2*k := by
  rw [neighborhood_eq _ (cellHub_nodup r.1 c) (cellHub_mem r c)]
  have pos := r.1.isLt
  have diff : (r.1, false) ≠ (r.1, true) := by simp
  simp [cellHub, length_omitTwo diff]
  omega

private def hubZ {k : Nat} (g : Fin k) := block g ++ hubs k ++ [.z]

private theorem hubZ_mem {k : Nat} (g : Fin k) (v : Vertex k) :
    v ∈ hubZ g ↔ Adj (.hub g) v ∨ Adj .z v := by
  cases v <;> simp [Adj, hubZ, hubs]

private theorem hubZ_nodup {k : Nat} (g : Fin k) : (hubZ g).Nodup := by
  apply nodupAppend
  · apply nodupAppend (block_nodup _) (hubs_nodup _)
    intro x hx hh
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hh
    simp [block] at hx
  · simp
  · intro x hx hz
    have eq : x = Vertex.z := List.mem_singleton.mp hz
    subst x
    simp [block, hubs] at hx

private theorem hubZ_size {k : Nat} (g : Fin k) :
    (neighborhood (.hub g) .z).length = 2*(k*k)+k+1 := by
  rw [neighborhood_eq _ (hubZ_nodup g) (hubZ_mem g)]
  simp [hubZ, hubs]
  omega

/-- Size of the union of the open neighborhoods for each edge type.
The two column cases distinguish endpoints attached to the same or different hubs. -/
def edgeSizeFormula {k : Nat} : Vertex k → Vertex k → Nat
  | .cell r _, .cell s _ =>
    if r = s then k*k+4*k-1 else if r.1 = s.1 then 2*(k*k)+2*k-1 else 2*(k*k)+2*k
  | .cell _ _, .hub _ | .hub _, .cell _ _ => 2*(k*k)+2*k
  | .hub _, .z | .z, .hub _ => 2*(k*k)+k+1
  | _, _ => 0

theorem edge_neighborhood_size_labels {k : Nat} (a b : Vertex k) (e : Adj a b) :
    (graph k).edgeNeighborhoodSize (label a) (label b) = edgeSizeFormula a b := by
  change (neighborhood a b).length = _
  cases a with
  | cell r c =>
    cases b with
    | cell s d =>
      rcases e with ⟨rfl, different⟩ | ⟨different, rfl⟩
      · simpa [edgeSizeFormula] using horizontal_size r different
      · simpa [edgeSizeFormula, different] using vertical_size different c
    | hub g =>
      change r.1 = g at e
      subst g
      rw [neighborhood_comm]
      exact cellHub_size r c
    | z => contradiction
  | hub g =>
    cases b with
    | cell r c =>
      change r.1 = g at e
      subst g
      exact cellHub_size r c
    | hub h => contradiction
    | z => exact hubZ_size g
  | z =>
    cases b with
    | cell r c => contradiction
    | hub g => rw [neighborhood_comm]; exact hubZ_size g
    | z => contradiction

theorem edge_neighborhood_size {k : Nat} {x y : Fin (order k)} (e : (graph k).edge x y = true) :
    (graph k).edgeNeighborhoodSize x y = edgeSizeFormula (coords x) (coords y) := by
  simpa only [label_coords] using edge_neighborhood_size_labels (coords x) (coords y) (edge_true.mp e)

private theorem edge_formula_bound {k : Nat} (hk : 2 ≤ k) (a b : Vertex k) :
    edgeSizeFormula a b ≤ 2*(k*k)+2*k := by
  have square : 2*k ≤ k*k := Nat.mul_le_mul_right k hk
  cases a <;> cases b
  case cell.cell r c s d =>
    simp only [edgeSizeFormula]
    split
    · omega
    · split <;> omega
  all_goals simp [edgeSizeFormula] <;> omega

theorem max_edge_neighborhood {k : Nat} (hk : 2 ≤ k) :
    (graph k).IsMaxEdgeNeighborhood (2*(k*k)+2*k) := by
  constructor
  · let g : Fin k := ⟨0, by omega⟩
    let r : Row k := (g, false)
    let c : Fin (k*k) := ⟨0, Nat.mul_pos (by omega) (by omega)⟩
    refine ⟨label (.hub r.1), label (.cell r c), ?_, cellHub_size r c⟩
    exact edge_true.mpr (by simp [Adj])
  · intro x y e
    rw [edge_neighborhood_size e]
    exact edge_formula_bound hk _ _

private def cellNeighbors {k : Nat} (r : Row k) (c : Fin (k*k)) : List (Vertex k) :=
  (row r).erase (.cell r c) ++ colOn (omitRow r) c ++ [.hub r.1]

private theorem cellNeighbors_mem {k : Nat} (r : Row k) (c : Fin (k*k)) (v : Vertex k) :
    v ∈ cellNeighbors r c ↔ Adj (.cell r c) v := by
  cases v with
  | cell s d =>
    by_cases hr : r = s
    · subst s
      simp [cellNeighbors, (row_nodup r).mem_erase_iff, Adj, eq_comm]
    · simp [cellNeighbors, (row_nodup r).mem_erase_iff, Adj, hr, Ne.symm hr]
  | hub g => simp [cellNeighbors, (row_nodup r).mem_erase_iff, Adj, eq_comm]
  | z => simp [cellNeighbors, (row_nodup r).mem_erase_iff, Adj]

private theorem cellNeighbors_nodup {k : Nat} (r : Row k) (c : Fin (k*k)) :
    (cellNeighbors r c).Nodup := by
  apply nodupAppend
  · apply nodupAppend (List.Nodup.erase _ (row_nodup r))
      (colOn_nodup (List.Nodup.erase _ (rows_nodup k)) _)
    intro x hx hy
    obtain ⟨d, rfl⟩ := mem_row.mp (List.mem_of_mem_erase hx)
    exact mem_omit.mp (cell_mem_colOn.mp hy).1 rfl
  · simp
  · intro x hx hy
    have eq : x = Vertex.hub r.1 := List.mem_singleton.mp hy
    subst x
    simp [(row_nodup r).mem_erase_iff] at hx

private theorem degree_of_list {k : Nat} (a : Vertex k) (L : List (Vertex k))
    (nd : L.Nodup) (h : ∀ v, v ∈ L ↔ Adj a v) : (graph k).degree (label a) = L.length := by
  calc
    _ = (neighborhood a a).length := by simp [Graph.degree, neighborhood]
    _ = _ := neighborhood_eq L nd (fun v => by simpa only [or_self] using h v)

/-- Degrees of a board cell, a block hub and the vertex adjacent to all hubs. -/
def degreeFormula {k : Nat} : Vertex k → Nat
  | .cell _ _ => k*k+2*k-1
  | .hub _ => 2*(k*k)+1
  | .z => k

theorem vertex_degree_labels {k : Nat} (a : Vertex k) :
    (graph k).degree (label a) = degreeFormula a := by
  cases a with
  | cell r c =>
    rw [degree_of_list _ _ (cellNeighbors_nodup r c) (cellNeighbors_mem r c)]
    have hr : Vertex.cell r c ∈ row r := cell_mem_row.mpr rfl
    have h₁ := r.1.isLt
    have h₂ := c.isLt
    simp [cellNeighbors, List.length_erase_of_mem hr, degreeFormula]
    omega
  | hub g =>
    have nd : (block g ++ [Vertex.z]).Nodup := by
      apply nodupAppend (block_nodup _) (by simp)
      intro x hx hz
      have e : x = Vertex.z := List.mem_singleton.mp hz
      subst x
      simp [block] at hx
    rw [degree_of_list (.hub g) _ nd (by
      intro v
      cases v with
      | cell r c => simp [Adj]
      | hub i => simp [Adj, block]
      | z => simp [Adj])]
    simp [degreeFormula]
  | z =>
    rw [degree_of_list .z _ (hubs_nodup k) (by intro v; cases v <;> simp [Adj, hubs])]
    simp [hubs, degreeFormula]

theorem vertex_degree {k : Nat} (x : Fin (order k)) :
    (graph k).degree x = degreeFormula (coords x) := by
  simpa only [label_coords] using vertex_degree_labels (coords x)

theorem degree_bound {k : Nat} (hk : 2 ≤ k) (x : Fin (order k)) :
    (graph k).degree x ≤ 2*(k*k)+1 := by
  have square : 2*k ≤ k*k := Nat.mul_le_mul_right k hk
  rw [vertex_degree]
  cases coords x <;> simp [degreeFormula] <;> omega

theorem total_domination_number {k : Nat} (hk : 2 ≤ k) :
    (graph k).IsTotalDominationNumber (k+1) := by
  refine ⟨⟨dominatingList k, dominatingList_spec (by omega)⟩, ?_⟩
  intro D _ hD
  have bound := (graph k).order_le_cover_mul_degreeBound hD (degree_bound hk)
  have equality : order k = k*(2*(k*k)+1)+1 := by
    simp [order, Nat.mul_add, Nat.mul_left_comm, Nat.mul_assoc]
  apply Nat.le_of_not_lt
  intro h
  have wrong := Nat.mul_le_mul_right (2*(k*k)+1) (show D.length ≤ k by omega)
  omega

end Graffiti255.Rook
