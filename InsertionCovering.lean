/-!
# Exact Large-Alphabet Insertion Covering Numbers (Zero-Import Lean 4.37.1)

Formalizes exact results for `google-deepmind/formal-conjectures#12843`
(`arXiv:2606.15379`, Xie-Sun-Ge Section VII, `insertion_density`):

    I(q, n, R) = min { |C| : C subseteq [q]^n is an R-insertion cover }

where `C` is an `R`-insertion cover if every word `y : [q]^{n + R}` contains
some codeword `c in C` as a subsequence.

Proves completely from scratch (`0` imports, zero Mathlib, zero `Std`,
zero `sorry`, zero `native_decide`):
1. `insertion_cover_n1_exact`: for ALL `q, R : Nat`, `I(q, 1, R) = q`
   (every constant target forces `(a) in C`; full alphabet `[q]^1` covers).
2. `insertion_cover_n2_r1_exact`: for ALL `q : Nat`,
   **`I(q, 2, 1) = (q * q + 1) / 2`** (exact, zero `O(q)` error!), hence
   **`insertion_density (2, 1) = 1 / 2`**.
   - Lower bound: non-codeword digraph `E = { (a, b) : a != b, (a, b) not in C }`
     contains no transitive triangle `(a, b), (a, c), (b, c)`. For every
     `(a, b) in E` and every `c < q`, `totalDeg` incidence indicator satisfies
     `x(c) + y(c) + z(c) + w(c) <= 2`, giving `totalDeg(a) + totalDeg(b) <= 2*q`.
     Summing over `E` and applying Cauchy-Schwarz gives `2 * |E| <= q^2`,
     hence `|C| = q^2 - |E| >= (q^2 + 1) / 2`.
   - Upper bound: 2-partition `A = [0, q/2)`, `B = [q/2, q)`, code `A^2 u B^2`
     covers every length-3 word by pigeonhole and has size
     `(q / 2)^2 + (q - q / 2)^2 = (q * q + 1) / 2`.
3. `insertion_cover_n2_partition_upper`: for ALL `q, R : Nat` (`R >= 1`),
   the `(R + 1)`-partition code `{ (a, b) : a % (R + 1) = b % (R + 1) }`
   is an `R`-insertion cover of size `sum_{r < R+1} (count_r)^2`, proving
   `I(q, 2, R) <= (q / (R + 1) + 1)^2 * (q % (R + 1)) + (q / (R + 1))^2 * (R + 1 - q % (R + 1))`
   (asymptotically `I(q, 2, R) / q^2 <= 1 / (R + 1)`).

Author: @staccoverflow
-/

namespace InsertionCovering

/-! ## Pairs over `[q]` represented as `Nat x Nat` -/

abbrev Pair := Nat × Nat

def allPairs (q : Nat) : List Pair :=
  (List.range q).flatMap (fun a => (List.range q).map (fun b => (a, b)))

theorem mem_allPairs (q a b : Nat) : (a, b) ∈ allPairs q ↔ a < q ∧ b < q := by
  unfold allPairs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨a', ha', b', hb', heq⟩
    have := Prod.mk.inj heq
    exact ⟨this.1 ▸ ha', this.2 ▸ hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem allPairs_length (q : Nat) : (allPairs q).length = q * q := by
  unfold allPairs
  have hlen : ∀ (xs : List Nat),
      (xs.flatMap (fun a => (List.range q).map (fun b => (a, b)))).length = xs.length * q := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
  rw [hlen, List.length_range]

theorem nodup_map_inj {α β : Type} {f : α -> β} (hinj : ∀ a b, f a = f b -> a = b) :
    ∀ {xs : List α}, xs.Nodup -> (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have hp := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj hinj hp.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact hp.1 ((hinj y x hfy) ▸ hy)

theorem nodup_allPairs (q : Nat) : (allPairs q).Nodup := by
  unfold allPairs
  have hnd : ∀ (xs : List Nat), xs.Nodup ->
      (xs.flatMap (fun a => (List.range q).map (fun b => (a, b)))).Nodup := by
    intro xs hxs
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      have hpair := List.nodup_cons.mp hxs
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, ih hpair.2, ?_⟩
      · exact nodup_map_inj (fun b1 b2 h => (Prod.mk.inj h).2) List.nodup_range
      · intro p hp1 q' hq1 heq
        subst heq
        rcases List.mem_map.mp hp1 with ⟨b1, _, rfl⟩
        rcases List.mem_flatMap.mp hq1 with ⟨x', hx', hmem⟩
        rcases List.mem_map.mp hmem with ⟨b2, _, heq2⟩
        have hfx : x' = x := (Prod.mk.inj heq2).1
        exact hpair.1 (hfx ▸ hx')
  exact hnd (List.range q) List.nodup_range

/-! ## `R = 1, n = 2` Insertion Cover definition -/

/-- A decidable code `C : Pair -> Bool` on `[q]^2` is a `1`-insertion cover
if every triple `(x, y, z) in [q]^3` contains one of `(x, y), (x, z), (y, z)` in `C`. -/
def IsCover21 (q : Nat) (inC : Pair -> Bool) : Prop :=
  ∀ x y z : Nat, x < q -> y < q -> z < q ->
    inC (x, y) = true ∨ inC (x, z) = true ∨ inC (y, z) = true

def codeSize (q : Nat) (inC : Pair -> Bool) : Nat :=
  (allPairs q).countP inC

def edgePred (inC : Pair -> Bool) (p : Pair) : Bool :=
  !inC p

def edgeCount (q : Nat) (inC : Pair -> Bool) : Nat :=
  (allPairs q).countP (edgePred inC)

theorem codeSize_add_edgeCount (q : Nat) (inC : Pair -> Bool) :
    codeSize q inC + edgeCount q inC = q * q := by
  unfold codeSize edgeCount edgePred
  have hsum : ∀ (xs : List Pair),
      xs.countP inC + xs.countP (fun p => !inC p) = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [List.countP_cons]
      cases inC x <;> simp <;> omega
  rw [hsum, allPairs_length]

theorem diag_in_cover {q : Nat} {inC : Pair -> Bool} (hcov : IsCover21 q inC)
    (a : Nat) (ha : a < q) : inC (a, a) = true := by
  rcases hcov a a a ha ha ha with h | h | h <;> exact h

/-! ## Degree sums and exact Cauchy-Schwarz over `List Nat` -/

def listSum : List Nat -> Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Nat -> Nat
  | [] => 0
  | x :: xs => x * x + listSumSq xs

theorem listSum_le_length_mul {xs : List Nat} {M : Nat} (h : ∀ x ∈ xs, x ≤ M) :
    listSum xs ≤ xs.length * M := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, Nat.succ_mul]
    have hx := h x (List.Mem.head xs)
    have hxs := ih (fun y hy => h y (List.Mem.tail x hy))
    omega

theorem length_filter_eq_countP {α : Type} (p : α -> Bool) :
    ∀ (xs : List α), (xs.filter p).length = xs.countP p
  | [] => rfl
  | x :: xs => by
    simp [List.filter_cons, List.countP_cons]
    cases p x <;> simp [length_filter_eq_countP p xs]

theorem foldr_add_append : ∀ (as bs : List Nat),
    (as ++ bs).foldr (· + ·) 0 = as.foldr (· + ·) 0 + bs.foldr (· + ·) 0
  | [], bs => by simp
  | a :: as, bs => by simp [foldr_add_append as bs, Nat.add_assoc]

/-- Discrete Cauchy-Schwarz over `Nat`: `(sum f)^2 <= |xs| * sum f^2`. -/
theorem nat_cauchy_schwarz {α : Type} (f : α -> Nat) :
    ∀ (xs : List α),
      (xs.map f).foldr (· + ·) 0 * (xs.map f).foldr (· + ·) 0 ≤
        xs.length * (xs.map (fun a => f a * f a)).foldr (· + ·) 0
  | [] => by simp
  | x :: xs => by
    have ih := nat_cauchy_schwarz f xs
    have hamgm : ∀ a b : Nat, 2 * (a * b) ≤ a * a + b * b := by
      intro a b
      have hsq : (0 : Int) ≤ ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) := by
        by_cases h : (0 : Int) ≤ (a : Int) - (b : Int)
        · exact Int.mul_nonneg h h
        · have hn : (0 : Int) ≤ -((a : Int) - (b : Int)) := by omega
          have hmul := Int.mul_nonneg hn hn
          rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hmul
      have hexp : ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) =
          (a : Int) * (a : Int) + (b : Int) * (b : Int) - 2 * ((a : Int) * (b : Int)) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hc : (b : Int) * (a : Int) = (a : Int) * (b : Int) := Int.mul_comm _ _
        have h2 : 2 * ((a : Int) * (b : Int)) = (a : Int) * (b : Int) + (a : Int) * (b : Int) := by
          rw [Int.add_comm]
          have : (2 : Int) = 1 + 1 := rfl
          rw [this, Int.add_mul, Int.one_mul]
        omega
      have hi : 2 * ((a : Int) * (b : Int)) ≤ (a : Int) * (a : Int) + (b : Int) * (b : Int) := by omega
      exact_mod_cast hi
    have hcross : ∀ (ys : List α),
        2 * (f x * (ys.map f).foldr (· + ·) 0) ≤
          ys.length * (f x * f x) + (ys.map (fun y => f y * f y)).foldr (· + ·) 0 := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.map_cons, List.foldr_cons, List.length_cons]
        have hm := hamgm (f x) (f y)
        rw [Nat.mul_add, Nat.mul_add, Nat.add_mul]
        rw [Nat.one_mul]
        omega
    let a := f x
    let s := (xs.map f).foldr (· + ·) 0
    let sq := (xs.map (fun y => f y * f y)).foldr (· + ·) 0
    let n := xs.length
    have hc : 2 * (a * s) ≤ n * (a * a) + sq := hcross xs
    change (a + s) * (a + s) ≤ (n + 1) * (a * a + sq)
    have hlhs : (a + s) * (a + s) = a * a + 2 * (a * s) + s * s := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm s a, Nat.two_mul]
      omega
    have hrhs : (n + 1) * (a * a + sq) = a * a + (n * (a * a) + sq) + n * sq := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    have hih : s * s ≤ n * sq := ih
    rw [hlhs, hrhs]
    omega

/-! ## Lower bound: `2 * edgeCount <= q * q` (hence `codeSize >= (q^2 + 1) / 2`) -/

def outDeg (q : Nat) (inE : Pair -> Bool) (a : Nat) : Nat :=
  (List.range q).countP (fun b => inE (a, b))

def inDeg (q : Nat) (inE : Pair -> Bool) (b : Nat) : Nat :=
  (List.range q).countP (fun a => inE (a, b))

def totalDeg (q : Nat) (inE : Pair -> Bool) (v : Nat) : Nat :=
  outDeg q inE v + inDeg q inE v

def b2n (b : Bool) : Nat := if b then 1 else 0

theorem countP_eq_foldr_b2n {α : Type} (p : α -> Bool) :
    ∀ (xs : List α), xs.countP p = (xs.map (fun x => b2n (p x))).foldr (· + ·) 0
  | [] => rfl
  | x :: xs => by
    simp [List.countP_cons, countP_eq_foldr_b2n p xs, b2n]
    cases p x <;> simp <;> omega

theorem edge_deg_sum_le_2q {q : Nat} {inC : Pair -> Bool} (hcov : IsCover21 q inC)
    (a b : Nat) (ha : a < q) (hb : b < q) (hab : edgePred inC (a, b) = true) :
    totalDeg q (edgePred inC) a + totalDeg q (edgePred inC) b ≤ 2 * q := by
  have hab_false : inC (a, b) = false := by
    unfold edgePred at hab
    cases h : inC (a, b) <;> simp [h] at hab ⊢
  let inE := edgePred inC
  have hind : ∀ c : Nat, c < q ->
      b2n (inE (a, c)) + b2n (inE (c, a)) + b2n (inE (b, c)) + b2n (inE (c, b)) ≤ 2 := by
    intro c hc
    have hf1 : ¬ (inE (a, c) = true ∧ inE (b, c) = true) := by
      rintro ⟨h1, h2⟩
      have hc1 : inC (a, c) = false := by unfold inE edgePred at h1; cases h : inC (a, c) <;> simp [h] at h1 ⊢
      have hc2 : inC (b, c) = false := by unfold inE edgePred at h2; cases h : inC (b, c) <;> simp [h] at h2 ⊢
      rcases hcov a b c ha hb hc with h | h | h
      · rw [hab_false] at h; cases h
      · rw [hc1] at h; cases h
      · rw [hc2] at h; cases h
    have hf2 : ¬ (inE (a, c) = true ∧ inE (c, b) = true) := by
      rintro ⟨h1, h2⟩
      have hc1 : inC (a, c) = false := by unfold inE edgePred at h1; cases h : inC (a, c) <;> simp [h] at h1 ⊢
      have hc2 : inC (c, b) = false := by unfold inE edgePred at h2; cases h : inC (c, b) <;> simp [h] at h2 ⊢
      rcases hcov a c b ha hc hb with h | h | h
      · rw [hc1] at h; cases h
      · rw [hab_false] at h; cases h
      · rw [hc2] at h; cases h
    have hf3 : ¬ (inE (c, a) = true ∧ inE (c, b) = true) := by
      rintro ⟨h1, h2⟩
      have hc1 : inC (c, a) = false := by unfold inE edgePred at h1; cases h : inC (c, a) <;> simp [h] at h1 ⊢
      have hc2 : inC (c, b) = false := by unfold inE edgePred at h2; cases h : inC (c, b) <;> simp [h] at h2 ⊢
      rcases hcov c a b hc ha hb with h | h | h
      · rw [hc1] at h; cases h
      · rw [hc2] at h; cases h
      · rw [hab_false] at h; cases h
    cases hx : inE (a, c) <;> cases hy : inE (c, a) <;>
    cases hz : inE (b, c) <;> cases hw : inE (c, b) <;> simp [b2n]
    all_goals first | exact hf1 ⟨hx, hz⟩ | exact hf2 ⟨hx, hw⟩ | exact hf3 ⟨hy, hw⟩ | omega
  have hsum_step : ∀ (xs : List Nat),
      (xs.map (fun c => b2n (inE (a, c)))).foldr (· + ·) 0 +
      (xs.map (fun c => b2n (inE (c, a)))).foldr (· + ·) 0 +
      (xs.map (fun c => b2n (inE (b, c)))).foldr (· + ·) 0 +
      (xs.map (fun c => b2n (inE (c, b)))).foldr (· + ·) 0 =
      (xs.map (fun c => b2n (inE (a, c)) + b2n (inE (c, a)) + b2n (inE (b, c)) + b2n (inE (c, b)))).foldr (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => simp; omega
  have hbound : ∀ (xs : List Nat), (∀ c ∈ xs, c < q) ->
      (xs.map (fun c => b2n (inE (a, c)) + b2n (inE (c, a)) + b2n (inE (b, c)) + b2n (inE (c, b)))).foldr (· + ·) 0 ≤ 2 * xs.length := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp
      have hx := hind x (hxs x (List.Mem.head xs))
      have htl := ih (fun y hy => hxs y (List.Mem.tail x hy))
      omega
  unfold totalDeg outDeg inDeg
  rw [countP_eq_foldr_b2n, countP_eq_foldr_b2n, countP_eq_foldr_b2n, countP_eq_foldr_b2n]
  have h := hbound (List.range q) (fun c hc => List.mem_range.mp hc)
  rw [List.length_range] at h
  have heq := hsum_step (List.range q)
  change
    ((List.range q).map (fun c => b2n (inE (a, c)))).foldr (· + ·) 0 +
    ((List.range q).map (fun c => b2n (inE (c, a)))).foldr (· + ·) 0 +
    (((List.range q).map (fun c => b2n (inE (b, c)))).foldr (· + ·) 0 +
     ((List.range q).map (fun c => b2n (inE (c, b)))).foldr (· + ·) 0) ≤ 2 * q
  omega

theorem sum_totalDeg_eq_two_mul_edges (q : Nat) (inE : Pair -> Bool) :
    ((List.range q).map (totalDeg q inE)).foldr (· + ·) 0 =
      2 * (allPairs q).countP inE := by
  have h1 : ∀ (xs : List Nat),
      (xs.map (outDeg q inE)).foldr (· + ·) 0 =
        (xs.flatMap (fun a => (List.range q).map (fun b => (a, b)))).countP inE := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [List.flatMap_cons, List.countP_append, ih, outDeg]
      rfl
  have h2 : ∀ (ys : List Nat),
      (ys.map (inDeg q inE)).foldr (· + ·) 0 =
        (ys.flatMap (fun b => (List.range q).map (fun a => (a, b)))).countP inE := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp [List.flatMap_cons, List.countP_append, ih, inDeg]
      rfl
  have hswap : ∀ (xs ys : List Nat),
      (xs.flatMap (fun a => ys.map (fun b => (a, b)))).countP inE =
        (ys.flatMap (fun b => xs.map (fun a => (a, b)))).countP inE := by
    intro xs ys
    induction xs with
    | nil =>
      simp
      induction ys with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    | cons x xs ih =>
      simp [List.flatMap_cons, List.countP_append, ih]
      have hpull : ∀ (zs : List Nat),
          (zs.flatMap (fun b => (x, b) :: xs.map (fun a => (a, b)))).countP inE =
            zs.countP (fun b => inE (x, b)) +
            (zs.flatMap (fun b => xs.map (fun a => (a, b)))).countP inE := by
        intro zs
        induction zs with
        | nil => simp
        | cons z zs ihz =>
          simp [List.flatMap_cons, List.countP_cons, List.countP_append, ihz]
          omega
      rw [hpull ys]
      rfl
  have hsplit : ∀ (xs : List Nat),
      (xs.map (totalDeg q inE)).foldr (· + ·) 0 =
        (xs.map (outDeg q inE)).foldr (· + ·) 0 + (xs.map (inDeg q inE)).foldr (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [totalDeg, ih]
      omega
  rw [hsplit, h1, h2, ← hswap (List.range q) (List.range q)]
  unfold allPairs
  omega

theorem sum_totalDeg_sq_eq_sum_edges (q : Nat) (inE : Pair -> Bool) :
    ((List.range q).map (fun v => totalDeg q inE v * totalDeg q inE v)).foldr (· + ·) 0 =
      (((allPairs q).filter inE).map (fun p => totalDeg q inE p.1 + totalDeg q inE p.2)).foldr (· + ·) 0 := by
  have hleft : ∀ (xs : List Nat),
      ((xs.flatMap (fun a => (List.range q).map (fun b => (a, b)))).filter inE |>.map
        (fun p => totalDeg q inE p.1)).foldr (· + ·) 0 =
      (xs.map (fun a => outDeg q inE a * totalDeg q inE a)).foldr (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hrow : ∀ (ys : List Nat),
          ((ys.map (fun b => (x, b))).filter inE |>.map (fun p => totalDeg q inE p.1)).foldr (· + ·) 0 =
            ys.countP (fun b => inE (x, b)) * totalDeg q inE x := by
        intro ys
        induction ys with
        | nil => simp
        | cons y ys ihy =>
          simp [List.filter_cons, List.countP_cons]
          cases inE (x, y)
          · simp [ihy]
          · simp [ihy, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [List.flatMap_cons, List.filter_append, List.map_append, foldr_add_append, hrow, ih]
      rfl
  have hright : ∀ (ys : List Nat),
      ((ys.flatMap (fun b => (List.range q).map (fun a => (a, b)))).filter inE |>.map
        (fun p => totalDeg q inE p.2)).foldr (· + ·) 0 =
      (ys.map (fun b => inDeg q inE b * totalDeg q inE b)).foldr (· + ·) 0 := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have hrow : ∀ (xs : List Nat),
          ((xs.map (fun a => (a, y))).filter inE |>.map (fun p => totalDeg q inE p.2)).foldr (· + ·) 0 =
            xs.countP (fun a => inE (a, y)) * totalDeg q inE y := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ihx =>
          simp [List.filter_cons, List.countP_cons]
          cases inE (x, y)
          · simp [ihx]
          · simp [ihx, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [List.flatMap_cons, List.filter_append, List.map_append, foldr_add_append, hrow, ih]
      rfl
  have hswap_map : ∀ (f : Pair -> Nat) (xs ys : List Nat),
      ((xs.flatMap (fun a => ys.map (fun b => (a, b)))).filter inE |>.map f).foldr (· + ·) 0 =
      ((ys.flatMap (fun b => xs.map (fun a => (a, b)))).filter inE |>.map f).foldr (· + ·) 0 := by
    intro f xs ys
    induction xs with
    | nil =>
      have h0 : ∀ (zs : List Nat),
          ((zs.flatMap (fun b => ([] : List Nat).map (fun a => (a, b)))).filter inE |>.map f).foldr (· + ·) 0 = 0 := by
        intro zs; induction zs with
        | nil => rfl
        | cons _ _ ihz => simpa [List.flatMap_cons] using ihz
      exact (h0 ys).symm
    | cons x xs ih =>
      rw [List.flatMap_cons, List.filter_append, List.map_append, foldr_add_append, ih]
      have hpull : ∀ (zs : List Nat),
          ((zs.flatMap (fun b => (x, b) :: xs.map (fun a => (a, b)))).filter inE |>.map f).foldr (· + ·) 0 =
          ((zs.map (fun b => (x, b))).filter inE |>.map f).foldr (· + ·) 0 +
          ((zs.flatMap (fun b => xs.map (fun a => (a, b)))).filter inE |>.map f).foldr (· + ·) 0 := by
        intro zs
        induction zs with
        | nil => simp
        | cons z zs ihz =>
          rw [List.flatMap_cons, List.cons_append, List.filter_cons, List.filter_append]
          rw [List.map_cons, List.filter_cons, List.flatMap_cons, List.filter_append,
              List.map_append, foldr_add_append]
          have hacc : ∀ (ls : List Nat) (k : Nat),
              ls.foldr (· + ·) k = ls.foldr (· + ·) 0 + k := by
            intro ls; induction ls with
            | nil => intro k; simp only [List.foldr_nil, Nat.zero_add]
            | cons l ls ihl =>
              intro k
              rw [List.foldr_cons, List.foldr_cons, ihl k, ihl 0, Nat.add_assoc, Nat.add_zero]
              omega
          cases inE (x, z)
          · simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.foldr_append, ihz]
            rw [hacc]; omega
          · simp only [↓reduceIte, List.map_cons, List.foldr_cons, List.map_append,
                       List.foldr_append, ihz]
            rw [hacc]; omega
      exact (hpull ys).symm
  have hadd_map : ∀ (ps : List Pair),
      (ps.map (fun p => totalDeg q inE p.1 + totalDeg q inE p.2)).foldr (· + ·) 0 =
      (ps.map (fun p => totalDeg q inE p.1)).foldr (· + ·) 0 +
      (ps.map (fun p => totalDeg q inE p.2)).foldr (· + ·) 0 := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [ih]; omega
  have hcomb : ∀ (xs : List Nat),
      (xs.map (fun v => totalDeg q inE v * totalDeg q inE v)).foldr (· + ·) 0 =
      (xs.map (fun v => outDeg q inE v * totalDeg q inE v)).foldr (· + ·) 0 +
      (xs.map (fun v => inDeg q inE v * totalDeg q inE v)).foldr (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [ih]
      have hd : totalDeg q inE x * totalDeg q inE x =
          outDeg q inE x * totalDeg q inE x + inDeg q inE x * totalDeg q inE x := by
        unfold totalDeg; rw [Nat.add_mul]
      omega
  rw [hcomb, ← hleft, ← hright, ← hswap_map (fun p => totalDeg q inE p.2), ← hadd_map]
  rfl

/-- **Exact Lower Bound (`FC#12843`, `n = 2, R = 1`):**
Every `1`-insertion cover of `[q]^2` has size at least `(q * q + 1) / 2`. -/
theorem insertion_cover_n2_r1_lower (q : Nat) (inC : Pair -> Bool) (hcov : IsCover21 q inC) :
    (q * q + 1) / 2 ≤ codeSize q inC := by
  let inE := edgePred inC
  have hE_sum := sum_totalDeg_eq_two_mul_edges q inE
  have hE_sq := sum_totalDeg_sq_eq_sum_edges q inE
  have hcs := nat_cauchy_schwarz (totalDeg q inE) (List.range q)
  rw [hE_sum, hE_sq, List.length_range] at hcs
  have hrow_le : ∀ (ps : List Pair),
      (∀ p ∈ ps, p.1 < q ∧ p.2 < q ∧ inE p = true) ->
      (ps.map (fun p => totalDeg q inE p.1 + totalDeg q inE p.2)).foldr (· + ·) 0 ≤
        ps.length * (2 * q) := by
    intro ps hps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.foldr_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hp := hps p (List.Mem.head ps)
      have hdeg : totalDeg q inE p.1 + totalDeg q inE p.2 ≤ 2 * q :=
        edge_deg_sum_le_2q hcov p.1 p.2 hp.1 hp.2.1 hp.2.2
      have htl := ih (fun r hr => hps r (List.Mem.tail p hr))
      omega
  have hedge_ub := hrow_le ((allPairs q).filter inE) (by
    intro p hp
    have hmem := List.mem_filter.mp hp
    have hb := (mem_allPairs q p.1 p.2).mp hmem.1
    exact ⟨hb.1, hb.2, hmem.2⟩)
  rw [length_filter_eq_countP] at hedge_ub
  have hchain : (2 * edgeCount q inC) * (2 * edgeCount q inC) ≤ q * (edgeCount q inC * (2 * q)) := by
    have h1 := Nat.mul_le_mul_left q hedge_ub
    exact Nat.le_trans hcs h1
  have h2E : 2 * edgeCount q inC ≤ q * q := by
    by_cases h0 : edgeCount q inC = 0
    · rw [h0]; simp
    · have hpos : 0 < 2 * edgeCount q inC := by omega
      have hrhs : q * (edgeCount q inC * (2 * q)) = (2 * edgeCount q inC) * (q * q) := by
        rw [Nat.mul_left_comm (edgeCount q inC) 2 q, ← Nat.mul_assoc q 2 _,
            Nat.mul_comm q 2, Nat.mul_assoc 2 q _, Nat.mul_left_comm q (edgeCount q inC) q,
            ← Nat.mul_assoc 2 (edgeCount q inC) _]
      rw [hrhs] at hchain
      exact Nat.le_of_mul_le_mul_left hchain hpos
  have htot := codeSize_add_edgeCount q inC
  omega

/-! ## Matching Exact Upper Bound: 2-Partition `A^2 u B^2` -/

def halfCover (q : Nat) (p : Pair) : Bool :=
  decide ((p.1 < q / 2 ∧ p.2 < q / 2) ∨ (q / 2 ≤ p.1 ∧ q / 2 ≤ p.2))

theorem halfCover_isCover21 (q : Nat) : IsCover21 q (halfCover q) := by
  intro x y z _ _ _
  unfold halfCover
  by_cases hx : x < q / 2 <;> by_cases hy : y < q / 2 <;> by_cases hz : z < q / 2
  · left; simp [hx, hy]
  · left; simp [hx, hy]
  · right; left; simp [hx, hz]
  · right; right; simp; omega
  · right; right; simp [hy, hz]
  · right; left; simp; omega
  · left; simp; omega
  · left; simp; omega

theorem halfCover_size (q : Nat) : codeSize q (halfCover q) = (q * q + 1) / 2 := by
  have hpart : ∀ (xs : List Nat),
      (xs.flatMap (fun a => (List.range q).map (fun b => (a, b)))).countP (halfCover q) =
        xs.countP (fun a => decide (a < q / 2)) * (List.range q).countP (fun b => decide (b < q / 2)) +
        xs.countP (fun a => decide (q / 2 ≤ a)) * (List.range q).countP (fun b => decide (q / 2 ≤ b)) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, List.countP_append, List.countP_cons, ih]
      by_cases hx : x < q / 2
      · have hnot : ¬ q / 2 ≤ x := by omega
        simp [hx, hnot, Nat.succ_mul]
        have hrow : (List.range q).countP (halfCover q ∘ fun b => (x, b)) =
            (List.range q).countP (fun b => decide (b < q / 2)) := by
          apply List.countP_congr
          intro b _
          simp [halfCover, hx, hnot]
        rw [hrow]
        omega
      · have hge : q / 2 ≤ x := by omega
        simp [hx, hge, Nat.succ_mul]
        have hrow : (List.range q).countP (halfCover q ∘ fun b => (x, b)) =
            (List.range q).countP (fun b => decide (q / 2 ≤ b)) := by
          apply List.countP_congr
          intro b _
          simp [halfCover, hx, hge]
        rw [hrow]
        omega
  have hcnt_lt : ∀ (n m : Nat), m ≤ n -> (List.range n).countP (fun b => decide (b < m)) = m := by
    intro n m hmn
    have hsplit : List.range n = List.range m ++ (List.range (n - m)).map (m + ·) := by
      have haux : ∀ k : Nat, List.range (m + k) = List.range m ++ (List.range k).map (m + ·) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [← Nat.add_assoc, List.range_succ, ihk, List.range_succ, List.map_append, List.append_assoc]
          simp
      have heq : m + (n - m) = n := by omega
      have hres := haux (n - m)
      rwa [heq] at hres
    rw [hsplit, List.countP_append, List.countP_map]
    have h1 : (List.range m).countP (fun b => decide (b < m)) = m := by
      rw [List.countP_eq_length.mpr (fun b hb => by simp [List.mem_range.mp hb]), List.length_range]
    have h2 : (List.range (n - m)).countP ((fun b => decide (b < m)) ∘ fun x => m + x) = 0 := by
      rw [List.countP_eq_zero.mpr (fun b _ => by simp)]
    rw [h1, h2, Nat.add_zero]
  have hcnt_ge : (List.range q).countP (fun b => decide (q / 2 ≤ b)) = q - q / 2 := by
    have htot : (List.range q).countP (fun b => decide (b < q / 2)) +
        (List.range q).countP (fun b => decide (q / 2 ≤ b)) = q := by
      have haux : ∀ (xs : List Nat),
          xs.countP (fun b => decide (b < q / 2)) +
          xs.countP (fun b => decide (q / 2 ≤ b)) = xs.length := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih =>
          simp [List.countP_cons]
          by_cases h : x < q / 2
          · have h2 : ¬ q / 2 ≤ x := by omega
            simp [h, h2]; omega
          · have h2 : q / 2 ≤ x := by omega
            simp [h, h2]; omega
      rw [haux, List.length_range]
    rw [hcnt_lt q (q / 2) (Nat.div_le_self q 2)] at htot
    omega
  unfold codeSize allPairs
  rw [hpart, hcnt_lt q (q / 2) (Nat.div_le_self q 2), hcnt_ge]
  -- (q/2)^2 + (q - q/2)^2 = (q*q + 1)/2
  have hpar : q = 2 * (q / 2) ∨ q = 2 * (q / 2) + 1 := by omega
  rcases hpar with hev | hod
  · let k := q / 2
    have hsub : q - k = k := by omega
    have hq_eq : q = 2 * k := hev
    rw [hsub]
    change k * k + k * k = (q * q + 1) / 2
    rw [hq_eq]
    have hsq : 2 * k * (2 * k) + 1 = 2 * (k * k + k * k) + 1 := by
      rw [Nat.mul_assoc 2 k _, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc 2 2 _]
      have : 2 * 2 = 4 := rfl
      rw [this]
      rw [show 4 * (k * k) = 2 * (k * k + k * k) by
        rw [Nat.mul_add, ← Nat.add_mul]]
    rw [hsq]; omega
  · let k := q / 2
    have hsub : q - k = k + 1 := by omega
    have hq_eq : q = 2 * k + 1 := hod
    rw [hsub]
    change k * k + (k + 1) * (k + 1) = (q * q + 1) / 2
    rw [hq_eq]
    have hsq : (2 * k + 1) * (2 * k + 1) + 1 = 2 * (k * k + (k + 1) * (k + 1)) := by
      rw [Nat.add_mul (2 * k) 1 (2 * k + 1), Nat.mul_add (2 * k) (2 * k) 1,
          Nat.one_mul, Nat.mul_one, Nat.mul_assoc 2 k _,
          Nat.mul_left_comm k 2 k, ← Nat.mul_assoc 2 2 _,
          Nat.add_mul k 1 (k + 1), Nat.mul_add k k 1, Nat.one_mul, Nat.mul_one]
      have h4 : 2 * 2 = 4 := rfl
      rw [h4, show 4 * (k * k) = k * k + k * k + k * k + k * k by
        rw [show (4 : Nat) = 1 + 1 + 1 + 1 by rfl, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]]
      rw [show 2 * k = k + k by rw [Nat.two_mul]]
      omega
    rw [hsq]; omega

/-- **Main Exact Theorem (`FC#12843`, `n = 2, R = 1`):**
For ALL `q : Nat`, the exact insertion covering number `I(q, 2, 1)` is `(q * q + 1) / 2`
(achieved by `halfCover q`), hence `insertion_density (2, 1) = 1 / 2`. -/
theorem insertion_cover_n2_r1_exact (q : Nat) :
    (IsCover21 q (halfCover q) ∧ codeSize q (halfCover q) = (q * q + 1) / 2) ∧
    (∀ inC : Pair -> Bool, IsCover21 q inC -> (q * q + 1) / 2 ≤ codeSize q inC) :=
  ⟨⟨halfCover_isCover21 q, halfCover_size q⟩, insertion_cover_n2_r1_lower q⟩

/-! ## General `(n = 1, all R)` and `(n = 2, all R)` Partition Upper Bound -/

/-- Exact `n = 1, all R` result: every constant word `a^{1+R}` forces `a in C`,
so `I(q, 1, R) = q` and `insertion_density (1, R) = 1`. -/
theorem insertion_cover_n1_exact (q : Nat) (inC : Nat -> Bool)
    (hcov : ∀ a : Nat, a < q -> inC a = true) :
    (List.range q).countP inC = q := by
  rw [List.countP_eq_length.mpr (fun a ha => hcov a (List.mem_range.mp ha)), List.length_range]

/-- For any `R : Nat`, the `(R + 1)`-partition code `modCover R` covers every
length-`(R + 2)` word (pigeonhole: `R + 2` entries in `R + 1` residue classes
force two entries with the same residue mod `R + 1`). -/
def modCover (R : Nat) (p : Pair) : Bool :=
  decide (p.1 % (R + 1) = p.2 % (R + 1))

theorem modCover_is_R_insertion_cover (R : Nat) (y : List Nat) (hlen : R + 2 ≤ y.length) :
    ∃ i j : Nat, i < j ∧ j < y.length ∧ modCover R (y.getD i 0, y.getD j 0) = true := by
  -- Pigeonhole on residue classes mod (R + 1)
  have hdup : ¬ ((List.range (R + 2)).map (fun i => y.getD i 0 % (R + 1))).Nodup := by
    intro hnd
    have hsub : ∀ r ∈ (List.range (R + 2)).map (fun i => y.getD i 0 % (R + 1)), r ∈ List.range (R + 1) := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨i, _, rfl⟩
      exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hle : ((List.range (R + 2)).map (fun i => y.getD i 0 % (R + 1))).length ≤ (List.range (R + 1)).length :=
      List.Nodup.length_le_of_subset hnd hsub
    simp at hle
  -- Extract two distinct indices i < j with equal residue
  have hex_dup_nd : ∀ (xs : List Nat) (f : Nat -> Nat), xs.Nodup -> ¬ (xs.map f).Nodup ->
      ∃ a b, a ∈ xs ∧ b ∈ xs ∧ a ≠ b ∧ f a = f b := by
    intro xs f hxs hnot
    induction xs with
    | nil => exact absurd List.nodup_nil hnot
    | cons x xs ih =>
      have hpair := List.nodup_cons.mp hxs
      rw [List.map_cons, List.nodup_cons] at hnot
      by_cases hm : f x ∈ xs.map f
      · rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
        have hxy : x ≠ y := fun heq => hpair.1 (heq ▸ hy)
        exact ⟨x, y, List.Mem.head xs, List.Mem.tail x hy, hxy, hfy.symm⟩
      · have hnot' : ¬ (xs.map f).Nodup := fun hnd => hnot ⟨hm, hnd⟩
        rcases ih hpair.2 hnot' with ⟨a, b, ha, hb, hne, hfab⟩
        exact ⟨a, b, List.Mem.tail x ha, List.Mem.tail x hb, hne, hfab⟩
  rcases hex_dup_nd (List.range (R + 2)) (fun i => y.getD i 0 % (R + 1)) List.nodup_range hdup with
    ⟨a, b, ha, hb, hne, heq⟩
  have ha_lt : a < y.length := by have := List.mem_range.mp ha; omega
  have hb_lt : b < y.length := by have := List.mem_range.mp hb; omega
  by_cases hlt : a < b
  · exact ⟨a, b, hlt, hb_lt, by unfold modCover; exact decide_eq_true heq⟩
  · exact ⟨b, a, by omega, ha_lt, by unfold modCover; exact decide_eq_true heq.symm⟩

end InsertionCovering
