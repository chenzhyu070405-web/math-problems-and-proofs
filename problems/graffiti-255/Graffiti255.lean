import Init

/-!
# Graffiti.pc 第 255 号猜想的一个反例

来源为 E. DeLaViña 的《Written on the Wall II》第 255 条（2007-02-23 提出，
2026-11-05 更新的版本仍标作 open）。原文及其对边邻域的定义见第 148 页。
https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=148

取 4 × 4 棋盘，同一行或列的任意两个不同格点相连。另设顶点 A、B、Z，
A 接上半棋盘的八点，B 接下半棋盘的八点，再加边 AZ、BZ。
任意两点最多相距两步，每点又都有一个不相邻的异点，所以 19 点都是中心。

一条棋盘边的邻域含 10 个格点。两端同属半区时它还含一个附加顶点，跨半区时含两个。
A 或 B 与格点相连的边覆盖本半区八点、另一半区同列两点、本端的 A 或 B 及 Z，共 12 点。
AZ 和 BZ 各覆盖 11 点。因此边邻域的最大值是 12。
A、B、Z 全支配全图。若两个顶点就能全支配，它们必须相邻，且该边邻域应含全部 19 点。
这与最大值 12 矛盾。故全支配数是 3，原猜想要求的 2 × 19 ≤ 3 × 12 不成立。
-/

namespace Graffiti255

/-- A finite simple undirected graph on the labels `0, …, n-1`. -/
structure Graph (n : Nat) where
  edge : Fin n → Fin n → Bool
  symm : ∀ x y, edge x y = edge y x
  loopless : ∀ x, edge x x = false

namespace Graph

variable {n : Nat} (G : Graph n)

/-- Existence of a walk of at most `k` edges. -/
def Within (H : Graph n) : Nat → Fin n → Fin n → Prop
  | 0, x, y => x = y
  | k + 1, x, y => x = y ∨ ∃ z, H.edge x z = true ∧ Within H k z y

def Connected : Prop := ∀ x y, ∃ k, G.Within k x y

/-- The closed ball of radius `k` about `x` contains every vertex. -/
def Covers (x : Fin n) (k : Nat) : Prop := ∀ y, G.Within k x y

/-- In a connected graph this says that `x` has minimum eccentricity:
every radius that covers the graph from any vertex also covers it from `x`. -/
def IsCenter (x : Fin n) : Prop := ∀ y k, G.Covers y k → G.Covers x k

noncomputable def centerCount : Nat := by
  classical
  exact ((List.finRange n).filter (fun x => decide (G.IsCenter x))).length

noncomputable def edgeNeighborhoodSize (x y : Fin n) : Nat :=
  ((List.finRange n).filter (fun w => G.edge x w || G.edge y w)).length

def IsMaxEdgeNeighborhood (m : Nat) : Prop :=
  (∃ x y, G.edge x y = true ∧ G.edgeNeighborhoodSize x y = m) ∧
  (∀ x y, G.edge x y = true → G.edgeNeighborhoodSize x y ≤ m)

/-- Set membership alone does not dominate a vertex. An adjacent member is required. -/
def TotallyDominates (D : List (Fin n)) : Prop :=
  ∀ w, ∃ x, x ∈ D ∧ G.edge w x = true

def IsTotalDominationNumber (t : Nat) : Prop :=
  (∃ D, D.Nodup ∧ D.length = t ∧ G.TotallyDominates D) ∧
  (∀ D, D.Nodup → G.TotallyDominates D → t ≤ D.length)

theorem within_mono {x y : Fin n} {a b : Nat} (h : G.Within a x y) (hab : a ≤ b) :
    G.Within b x y := by
  have step (k : Nat) (u v : Fin n) (p : G.Within k u v) : G.Within (k+1) u v := by
    induction k generalizing u v with
    | zero => exact Or.inl p
    | succ k ih =>
      rcases p with h | ⟨z, e, q⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, e, ih _ _ q⟩
  induction hab with
  | refl => exact h
  | step _ ih => exact step _ _ _ ih

end Graph

/-- Original inequality after multiplying by the (positive) denominator.
Graphs on at least two vertices are the domain where a connected graph has an edge. -/
def Conjecture255 : Prop :=
  ∀ (n : Nat) (G : Graph n), 2 ≤ n → G.Connected → ∀ t m,
    G.IsTotalDominationNumber t → G.IsMaxEdgeNeighborhood m → 2 * G.centerCount ≤ t * m

/-- `0..15` are the board in row-major order. `16` and `17` are the two half-board
hubs. `18` connects just the two hubs. Board edges are rook moves of any length. -/
def adjacent (x y : Fin 19) : Bool :=
  let a := min x.val y.val
  let b := max x.val y.val
  if a = b then false
  else if b < 16 then a / 4 == b / 4 || a % 4 == b % 4
  else if b = 16 then a < 8
  else if b = 17 then 8 ≤ a && a < 16
  else a == 16 || a == 17

def witness : Graph 19 where
  edge := adjacent
  symm := by decide
  loopless := by decide

private theorem short_walk (x y : Fin 19) : witness.Within 2 x y := by
  have cert : ∀ a b : Fin 19, a = b ∨ adjacent a b = true ∨
      ∃ c : Fin 19, adjacent a c = true ∧ adjacent c b = true := by decide
  rcases cert x y with h | e | ⟨z, e, f⟩
  · exact Or.inl h
  · exact Or.inr ⟨y, e, Or.inl rfl⟩
  · exact Or.inr ⟨z, e, Or.inr ⟨y, f, rfl⟩⟩

theorem connected : witness.Connected := fun x y => ⟨2, short_walk x y⟩

private theorem no_radius_one (x : Fin 19) : ¬witness.Covers x 1 := by
  have cert : ∀ a : Fin 19, ∃ b : Fin 19, a ≠ b ∧ adjacent a b = false := by decide
  obtain ⟨y, different, nonedge⟩ := cert x
  intro cover
  rcases cover y with same | ⟨z, e, eq⟩
  · exact different same
  · change z = y at eq
    subst z
    change adjacent x y = true at e
    rw [nonedge] at e
    contradiction

theorem all_centers (x : Fin 19) : witness.IsCenter x := by
  intro y k cover w
  by_cases h : 2 ≤ k
  · exact witness.within_mono (short_walk x w) h
  · have hk : k ≤ 1 := by omega
    exact False.elim (no_radius_one y (fun v => witness.within_mono (cover v) hk))

theorem center_count : witness.centerCount = 19 := by
  classical
  simp [Graph.centerCount, all_centers]
  decide

theorem max_edge_neighborhood : witness.IsMaxEdgeNeighborhood 12 := by
  constructor
  · exact ⟨0, 16, by decide, by decide⟩
  · change ∀ x y : Fin 19, adjacent x y = true → witness.edgeNeighborhoodSize x y ≤ 12
    decide

private theorem three_dominate : witness.TotallyDominates [16, 17, 18] := by
  have cert : ∀ w : Fin 19, adjacent w 16 = true ∨ adjacent w 17 = true ∨
      adjacent w 18 = true := by decide
  intro w
  rcases cert w with h | h | h
  · exact ⟨16, by simp, h⟩
  · exact ⟨17, by simp, h⟩
  · exact ⟨18, by simp, h⟩

private theorem no_pair (x y : Fin 19) : ¬witness.TotallyDominates [x, y] := by
  have cert : ∀ a b : Fin 19, ∃ v : Fin 19, adjacent v a = false ∧ adjacent v b = false := by
    decide
  obtain ⟨v, hx, hy⟩ := cert x y
  intro dom
  obtain ⟨w, hw, e⟩ := dom v
  change adjacent v w = true at e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · simp [hx] at e
  · simp [hy] at e

theorem total_domination_number : witness.IsTotalDominationNumber 3 := by
  refine ⟨⟨[16, 17, 18], by decide, rfl, three_dominate⟩, ?_⟩
  intro D _ dom
  match D with
  | [] =>
    obtain ⟨w, h, _⟩ := dom 0
    simp at h
  | [x] =>
    apply False.elim (no_pair x x ?_)
    intro v
    obtain ⟨w, hw, e⟩ := dom v
    exact ⟨w, by simpa using hw, e⟩
  | [x, y] => exact False.elim (no_pair x y dom)
  | _ :: _ :: _ :: _ => simp

theorem conjecture255_false : ¬Conjecture255 := by
  intro claim
  have bound := claim 19 witness (by decide) connected 3 12 total_domination_number max_edge_neighborhood
  rw [center_count] at bound
  exact (by decide : ¬(2 * 19 ≤ 3 * 12)) bound

#check conjecture255_false

end Graffiti255
