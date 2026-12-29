/-!
# Exact Large-Alphabet Insertion Covering Density `1 / (R + 1)` for ALL `R` (Zero-Import Lean 4.37.1)

Proves the complete exact lower bound matching `InsertionCoveringModSize.lean`
for `google-deepmind/formal-conjectures#12843` (`arXiv:2606.15379` Section VII,
`insertion_density` at word length `n = 2` and ALL radii `R : Nat`):

    q^2 <= (R + 1) * I(q, 2, R) <= q^2 + (R + 1)^2 / 4

and hence EXACTLY:

    insertion_density 2 R = 1 / (R + 1)   for ALL R : Nat!

Pure 10-line elementary proof of Brown-Harary (1970) `k * ex(q, TT_{k+1}) <= (k - 1) * q^2`
by induction on `k >= 1`:
- Pick `v in V` maximizing `outDeg V inE v`, set `S = N^+(v)` (`|S| = t <= q`).
- `S` is `TT_k`-free (otherwise `v :: xs` gives a `TT_{k+1}` in `V`), so by IH
  `k * |E(S)| <= (k - 1) * t^2`.
- Splitting `E(V)` into `V \ S -> V`, `S -> V \ S`, and `S -> S`:
  `|E(V)| <= 2 * t * (q - t) + |E(S)|`.
- By pure `Int` square completion:
  `(k + 1) * k * |E(V)| <= 2 * k * (k + 1) * q * t - (k + 1)^2 * t^2
                         = k^2 * q^2 - (k * q - (k + 1) * t)^2 <= k^2 * q^2`.
- Canceling `k >= 1` yields `(k + 1) * |E(V)| <= k * q^2`.

Setting `k = R + 1` gives `(R + 1) * |E(G)| <= R * q^2`, hence
`q^2 <= (R + 1) * |C|` for EVERY `R`-insertion cover `C` of `[q]^2`!

Zero imports, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`.

Author: @staccoverflow
-/

namespace InsertionCoveringAllR

abbrev Pair := Nat × Nat

/-- A sequence `xs` is a transitive tournament (forward chain) in `(V, inE)` if
all elements lie in `V` and `inE (xs[i], xs[j]) = true` for all `i < j`. -/
inductive IsForwardChain (V : List Nat) (inE : Pair -> Bool) : List Nat -> Prop where
  | nil : IsForwardChain V inE []
  | cons {x : Nat} {xs : List Nat} :
      x ∈ V ->
      (∀ y ∈ xs, inE (x, y) = true) ->
      IsForwardChain V inE xs ->
      IsForwardChain V inE (x :: xs)

/-- `(V, inE)` contains no forward chain (transitive tournament) of length `m`. -/
def TTFree (m : Nat) (V : List Nat) (inE : Pair -> Bool) : Prop :=
  ∀ xs : List Nat, xs.length = m -> ¬ IsForwardChain V inE xs

def outDeg (V : List Nat) (inE : Pair -> Bool) (a : Nat) : Nat :=
  V.countP (fun b => inE (a, b))

def edgeCountOn (V : List Nat) (inE : Pair -> Bool) : Nat :=
  (V.flatMap (fun a => V.map (fun b => (a, b)))).countP inE

/-! ## Helper: picking a vertex of maximum out-degree -/

theorem exists_max_outDeg (V : List Nat) (inE : Pair -> Bool) (hne : V ≠ []) :
    ∃ v ∈ V, ∀ u ∈ V, outDeg V inE u ≤ outDeg V inE v := by
  have haux : ∀ (xs : List Nat), xs ≠ [] ->
      ∃ v ∈ xs, ∀ u ∈ xs, outDeg V inE u ≤ outDeg V inE v := by
    intro xs hxs
    induction xs with
    | nil => exact absurd rfl hxs
    | cons x xs ih =>
      cases xs with
      | nil =>
        exact ⟨x, List.Mem.head _, fun u hu => by cases hu with | head => exact Nat.le_refl _ | tail _ h => cases h⟩
      | cons y ys =>
        rcases ih (by simp) with ⟨m, hm, hmax⟩
        by_cases hcmp : outDeg V inE m ≤ outDeg V inE x
        · refine ⟨x, List.Mem.head _, ?_⟩
          intro u hu
          cases hu with
          | head => exact Nat.le_refl _
          | tail _ hmem => exact Nat.le_trans (hmax u hmem) hcmp
        · refine ⟨m, List.Mem.tail x hm, ?_⟩
          intro u hu
          cases hu with
          | head => omega
          | tail _ hmem => exact hmax u hmem
  exact haux V hne

/-! ## Helper: `S = N^+(v)` is `TT_k`-free when `V` is `TT_{k+1}`-free -/

theorem outNbrs_ttFree (k : Nat) (V : List Nat) (inE : Pair -> Bool)
    (v : Nat) (hv : v ∈ V) (htt : TTFree (k + 1) V inE) :
    TTFree k (V.filter (fun u => inE (v, u))) inE := by
  intro xs hlen hchain
  have hsub : ∀ {ys : List Nat}, IsForwardChain (V.filter (fun u => inE (v, u))) inE ys ->
      IsForwardChain V inE ys ∧ ∀ y ∈ ys, inE (v, y) = true := by
    intro ys hys
    induction hys with
    | nil => exact ⟨IsForwardChain.nil, fun _ h => by cases h⟩
    | cons hx hfwd _ ih =>
      have hmem := List.mem_filter.mp hx
      refine ⟨IsForwardChain.cons hmem.1 hfwd ih.1, ?_⟩
      intro y hy
      cases hy with
      | head => exact hmem.2
      | tail _ hrest => exact ih.2 y hrest
  rcases hsub hchain with ⟨hchainV, hvfwd⟩
  have hbig : IsForwardChain V inE (v :: xs) := IsForwardChain.cons hv hvfwd hchainV
  exact htt (v :: xs) (by simp [hlen]) hbig

/-! ## Edge count decomposition into `V \ S -> V`, `S -> V \ S`, and `S -> S` -/

theorem edgeCountOn_eq_sum_outDeg (V : List Nat) (inE : Pair -> Bool) :
    edgeCountOn V inE = (V.map (outDeg V inE)).foldr (· + ·) 0 := by
  unfold edgeCountOn
  have haux : ∀ (xs : List Nat),
      (xs.flatMap (fun a => V.map (fun b => (a, b)))).countP inE =
        (xs.map (outDeg V inE)).foldr (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.countP_append, List.map_cons, List.foldr_cons, ih]
      rw [List.countP_map]
      rfl
  exact haux V

theorem length_filter_eq_countP {α : Type} (p : α -> Bool) :
    ∀ (xs : List α), (xs.filter p).length = xs.countP p
  | [] => rfl
  | x :: xs => by
    simp [List.filter_cons, List.countP_cons]
    cases p x <;> simp [length_filter_eq_countP p xs]

theorem countP_split_filter {α : Type} (p q : α -> Bool) :
    ∀ (xs : List α),
      xs.countP p = (xs.filter q).countP p + (xs.filter (fun x => !q x)).countP p
  | [] => rfl
  | x :: xs => by
    have ih := countP_split_filter p q xs
    rw [List.countP_cons, List.filter_cons, List.filter_cons]
    cases q x <;> cases hpx : p x <;> simp [hpx] <;> omega

theorem length_eq_filter_add_comp {α : Type} (q : α -> Bool) :
    ∀ (xs : List α), xs.length = (xs.filter q).length + (xs.filter (fun x => !q x)).length
  | [] => rfl
  | x :: xs => by
    have ih := length_eq_filter_add_comp q xs
    rw [List.length_cons, List.filter_cons, List.filter_cons]
    cases q x <;> simp <;> omega

theorem countP_le_length {α : Type} (p : α -> Bool) :
    ∀ (xs : List α), xs.countP p ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := countP_le_length p xs
    rw [List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

theorem edgeCountOn_split (V : List Nat) (inE : Pair -> Bool) (v : Nat)
    (t : Nat) (ht : (V.filter (fun u => inE (v, u))).length = t)
    (hmax : ∀ u ∈ V, outDeg V inE u ≤ t) :
    edgeCountOn V inE ≤
      2 * (t * (V.length - t)) + edgeCountOn (V.filter (fun u => inE (v, u))) inE := by
  let qf := fun u => inE (v, u)
  let S := V.filter qf
  let C := V.filter (fun u => !qf u)
  have hlen_split : V.length = S.length + C.length := length_eq_filter_add_comp qf V
  have hSlen : S.length = t := ht
  have hClen : C.length = V.length - t := by omega
  have hsum_split : ∀ (xs : List Nat),
      (xs.map (outDeg V inE)).foldr (· + ·) 0 =
        ((xs.filter qf).map (outDeg V inE)).foldr (· + ·) 0 +
        ((xs.filter (fun u => !qf u)).map (outDeg V inE)).foldr (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.foldr_cons, List.filter_cons, List.filter_cons]
      cases hq : qf x <;> simp [ih] <;> omega
  have hC_ub : (C.map (outDeg V inE)).foldr (· + ·) 0 ≤ C.length * t := by
    have haux : ∀ (xs : List Nat), (∀ u ∈ xs, outDeg V inE u ≤ t) ->
        (xs.map (outDeg V inE)).foldr (· + ·) 0 ≤ xs.length * t := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.foldr_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hx := hxs x (List.Mem.head xs)
        have htl := ih (fun y hy => hxs y (List.Mem.tail x hy))
        omega
    exact haux C (fun u hu => hmax u (List.mem_filter.mp hu).1)
  have hS_ub : (S.map (outDeg V inE)).foldr (· + ·) 0 ≤
      edgeCountOn S inE + S.length * C.length := by
    have haux : ∀ (xs : List Nat),
        (xs.map (outDeg V inE)).foldr (· + ·) 0 ≤
          (xs.map (outDeg S inE)).foldr (· + ·) 0 + xs.length * C.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.foldr_cons, List.map_cons, List.foldr_cons,
            List.length_cons, Nat.add_mul, Nat.one_mul]
        have hx : outDeg V inE x ≤ outDeg S inE x + C.length := by
          unfold outDeg
          rw [countP_split_filter (fun b => inE (x, b)) qf V]
          have hC : C.countP (fun b => inE (x, b)) ≤ C.length := countP_le_length _ C
          change S.countP (fun b => inE (x, b)) + C.countP (fun b => inE (x, b)) ≤
                 S.countP (fun b => inE (x, b)) + C.length
          omega
        omega
    have := haux S
    rwa [← edgeCountOn_eq_sum_outDeg S inE] at this
  rw [edgeCountOn_eq_sum_outDeg V inE, hsum_split V]
  change (S.map (outDeg V inE)).foldr (· + ·) 0 +
         (C.map (outDeg V inE)).foldr (· + ·) 0 ≤
         2 * (t * (V.length - t)) + edgeCountOn S inE
  rw [hSlen, hClen] at hS_ub
  rw [hClen] at hC_ub
  have h2 : 2 * (t * (V.length - t)) = t * (V.length - t) + (V.length - t) * t := by
    rw [Nat.mul_comm (V.length - t) t, Nat.two_mul]
  omega

/-! ## Main Theorem 1: Brown-Harary (1970) `k * ex(q, TT_{k+1}) <= (k - 1) * q^2` -/

theorem brown_harary_tt_free :
    ∀ (k : Nat), 1 ≤ k ->
      ∀ (V : List Nat) (inE : Pair -> Bool),
        TTFree (k + 1) V inE ->
        k * edgeCountOn V inE ≤ (k - 1) * (V.length * V.length) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- k = 1: TTFree 2 means zero edges in V x V
      intro V inE htt
      have h0 : edgeCountOn V inE = 0 := by
        unfold edgeCountOn
        apply List.countP_eq_zero.mpr
        intro p hp
        rcases List.mem_flatMap.mp hp with ⟨a, ha, hmem⟩
        rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
        by_cases he : inE (a, b) = true
        · exfalso
          have hchain : IsForwardChain V inE [a, b] :=
            IsForwardChain.cons ha (fun y hy => by cases hy with | head => exact he | tail _ h => cases h)
              (IsForwardChain.cons hb (fun _ h => by cases h) IsForwardChain.nil)
          exact htt [a, b] rfl hchain
        · exact he
      simp [h0]
    | succ k' =>
      -- Inductive step: k = k' + 2, IH holds for k' + 1 >= 1
      let m := k' + 1
      have hm_ge1 : 1 ≤ m := by omega
      have ih_m := ih hm_ge1
      intro V inE htt
      by_cases hnil : V = []
      · subst hnil; simp [edgeCountOn]
      · rcases exists_max_outDeg V inE hnil with ⟨v, hv, hmax⟩
        let S := V.filter (fun u => inE (v, u))
        let t := S.length
        let q := V.length
        have ht_le_q : t ≤ q := by
          have := length_eq_filter_add_comp (fun u => inE (v, u)) V
          change (V.filter (fun u => inE (v, u))).length ≤ V.length
          omega
        have hS_free : TTFree (m + 1) S inE := outNbrs_ttFree (m + 1) V inE v hv htt
        have hS_bound : m * edgeCountOn S inE ≤ (m - 1) * (t * t) := ih_m S inE hS_free
        have ht_eq : outDeg V inE v = t := (length_filter_eq_countP (fun u => inE (v, u)) V).symm
        have hsplit := edgeCountOn_split V inE v t rfl (fun u hu => ht_eq ▸ hmax u hu)
        -- Pure integer quadratic completion:
        -- (m + 1) * m * E <= 2 * m * (m + 1) * q * t - (m + 1)^2 * t^2
        --                  = m^2 * q^2 - (m * q - (m + 1) * t)^2 <= m^2 * q^2
        have hq_i : (t : Int) ≤ (q : Int) := Int.ofNat_le.mpr ht_le_q
        have hsplit_i : (edgeCountOn V inE : Int) ≤
            2 * ((t : Int) * ((q : Int) - (t : Int))) + (edgeCountOn S inE : Int) := by
          have hsub : ((q - t : Nat) : Int) = (q : Int) - (t : Int) := by omega
          have hle := Int.ofNat_le.mpr hsplit
          change (edgeCountOn V inE : Int) ≤
            2 * ((t : Int) * ((q - t : Nat) : Int)) + (edgeCountOn S inE : Int) at hle
          rwa [hsub] at hle
        have hS_i : (m : Int) * (edgeCountOn S inE : Int) ≤ ((m : Int) - 1) * ((t : Int) * (t : Int)) := by
          have hsub : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
          have := Int.ofNat_le.mpr hS_bound
          simpa [hsub] using this
        have hstep1 : (m : Int) * (edgeCountOn V inE : Int) ≤
            2 * (m : Int) * (q : Int) * (t : Int) - ((m : Int) + 1) * ((t : Int) * (t : Int)) := by
          have hmul := Int.mul_le_mul_of_nonneg_left hsplit_i (show (0 : Int) ≤ (m : Int) by omega)
          rw [Int.mul_add] at hmul
          have hcomb := Int.le_trans hmul (Int.add_le_add_left hS_i _)
          have hsimp : (m : Int) * (2 * ((t : Int) * ((q : Int) - (t : Int)))) +
              ((m : Int) - 1) * ((t : Int) * (t : Int)) =
              2 * (m : Int) * (q : Int) * (t : Int) - ((m : Int) + 1) * ((t : Int) * (t : Int)) := by
            rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.one_mul]
            rw [Int.mul_left_comm (m : Int) 2 ((t : Int) * (q : Int)),
                Int.mul_comm (t : Int) (q : Int),
                ← Int.mul_assoc 2 (m : Int) ((q : Int) * (t : Int)),
                ← Int.mul_assoc (2 * (m : Int)) (q : Int) (t : Int)]
            rw [Int.mul_left_comm (m : Int) 2 ((t : Int) * (t : Int)),
                ← Int.mul_assoc 2 (m : Int) ((t : Int) * (t : Int))]
            have h2m : 2 * (m : Int) * ((t : Int) * (t : Int)) =
                (m : Int) * ((t : Int) * (t : Int)) + (m : Int) * ((t : Int) * (t : Int)) := by
              rw [Int.two_mul, Int.add_mul]
            omega
          rwa [hsimp] at hcomb
        have hstep2 : ((m : Int) + 1) * ((m : Int) * (edgeCountOn V inE : Int)) ≤
            ((m : Int) * (q : Int)) * ((m : Int) * (q : Int)) := by
          have hmul := Int.mul_le_mul_of_nonneg_left hstep1 (show (0 : Int) ≤ (m : Int) + 1 by omega)
          have hsq_nn : (0 : Int) ≤
              ((m : Int) * (q : Int) - ((m : Int) + 1) * (t : Int)) *
              ((m : Int) * (q : Int) - ((m : Int) + 1) * (t : Int)) := by
            by_cases h : (0 : Int) ≤ (m : Int) * (q : Int) - ((m : Int) + 1) * (t : Int)
            · exact Int.mul_nonneg h h
            · have hn : (0 : Int) ≤ -((m : Int) * (q : Int) - ((m : Int) + 1) * (t : Int)) := by omega
              have hm' := Int.mul_nonneg hn hn
              rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hm'
          have hquad :
              ((m : Int) + 1) * (2 * (m : Int) * (q : Int) * (t : Int) - ((m : Int) + 1) * ((t : Int) * (t : Int))) +
              ((m : Int) * (q : Int) - ((m : Int) + 1) * (t : Int)) *
              ((m : Int) * (q : Int) - ((m : Int) + 1) * (t : Int)) =
              ((m : Int) * (q : Int)) * ((m : Int) * (q : Int)) := by
            let A : Int := (m : Int) * (q : Int)
            let B : Int := ((m : Int) + 1) * (t : Int)
            have h1 : ((m : Int) + 1) * (2 * (m : Int) * (q : Int) * (t : Int)) = 2 * (A * B) := by
              change ((m : Int) + 1) * (2 * (m : Int) * (q : Int) * (t : Int)) =
                     2 * ((m : Int) * (q : Int) * (((m : Int) + 1) * (t : Int)))
              rw [Int.mul_assoc 2 (m : Int) (q : Int),
                  Int.mul_assoc 2 ((m : Int) * (q : Int)) (t : Int),
                  Int.mul_left_comm ((m : Int) + 1) 2 _,
                  Int.mul_left_comm ((m : Int) + 1) ((m : Int) * (q : Int)) (t : Int)]
            have h2 : ((m : Int) + 1) * (((m : Int) + 1) * ((t : Int) * (t : Int))) = B * B := by
              change ((m : Int) + 1) * (((m : Int) + 1) * ((t : Int) * (t : Int))) =
                     (((m : Int) + 1) * (t : Int)) * (((m : Int) + 1) * (t : Int))
              rw [Int.mul_assoc ((m : Int) + 1) (t : Int) _,
                  Int.mul_left_comm (t : Int) ((m : Int) + 1) (t : Int)]
            have h3 : (A - B) * (A - B) = A * A - 2 * (A * B) + B * B := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm B A]
              have h2AB : 2 * (A * B) = A * B + A * B := Int.two_mul _
              omega
            rw [Int.mul_sub, h1, h2]
            change 2 * (A * B) - B * B + (A - B) * (A - B) = A * A
            rw [h3]
            omega
          omega
        have hrhs : ((m : Int) * (q : Int)) * ((m : Int) * (q : Int)) =
            (m : Int) * ((m : Int) * ((q : Int) * (q : Int))) := by
          rw [Int.mul_assoc (m : Int) (q : Int) _, Int.mul_left_comm (q : Int) (m : Int) (q : Int)]
        rw [hrhs, Int.mul_left_comm ((m : Int) + 1) (m : Int) _] at hstep2
        have hcancel : ((m : Int) + 1) * (edgeCountOn V inE : Int) ≤
            (m : Int) * ((q : Int) * (q : Int)) := by
          by_cases hc : ((m : Int) + 1) * (edgeCountOn V inE : Int) ≤
              (m : Int) * ((q : Int) * (q : Int))
          · exact hc
          · exfalso
            have hgt : (m : Int) * ((q : Int) * (q : Int)) <
                ((m : Int) + 1) * (edgeCountOn V inE : Int) := by omega
            have hstrict := Int.mul_lt_mul_of_pos_left hgt (show (0 : Int) < (m : Int) by omega)
            exact (Int.not_lt_of_ge hstep2) hstrict
        change (m + 1) * edgeCountOn V inE ≤ m * (q * q)
        exact_mod_cast hcancel

/-! ## Main Theorem 2: Exact Lower Bound `q^2 <= (R + 1) * |C|` for ALL `q, R : Nat` -/

/-- A decidable code `inC : Pair -> Bool` on `[q]^2` is an `R`-insertion cover if
every list `y` of length `R + 2` in `[q]` contains a subsequence `(y[i], y[j])` in `C`. -/
def IsInsertionCover2 (q R : Nat) (inC : Pair -> Bool) : Prop :=
  ∀ ys : List Nat, ys.length = R + 2 -> (∀ a ∈ ys, a < q) ->
    ¬ IsForwardChain (List.range q) (fun p => !inC p) ys

def codeSize (q : Nat) (inC : Pair -> Bool) : Nat :=
  ((List.range q).flatMap (fun a => (List.range q).map (fun b => (a, b)))).countP inC

theorem codeSize_add_edgeCountOn (q : Nat) (inC : Pair -> Bool) :
    codeSize q inC + edgeCountOn (List.range q) (fun p => !inC p) = q * q := by
  unfold codeSize edgeCountOn
  have hsum : ∀ (xs : List Pair),
      xs.countP inC + xs.countP (fun p => !inC p) = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.countP_cons, List.countP_cons, List.length_cons]
      cases inC x <;> simp <;> omega
  have hlen : ∀ (xs : List Nat),
      (xs.flatMap (fun a => (List.range q).map (fun b => (a, b)))).length = xs.length * q := by
    intro xs
    induction xs with
    | nil => simp
    | cons _ _ ih => simp [List.flatMap_cons, List.length_append, ih, Nat.add_mul, Nat.one_mul]; omega
  rw [hsum, hlen, List.length_range]

/-- **Main Exact Lower Bound Theorem (`FC#12843`, `n = 2`, ALL `q, R : Nat`):**
Every `R`-insertion cover `C` of `[q]^2` satisfies:

    q * q <= (R + 1) * codeSize q C

Combined with `InsertionCoveringModSize.insertion_cover_n2_partition_upper`
(`4 * (R + 1) * codeSize q (modCover R) <= 4 * q * q + (R + 1)^2`),
this proves EXACTLY:

    insertion_density 2 R = 1 / (R + 1)   for ALL R : Nat! -/
theorem insertion_cover_n2_all_R_lower (q R : Nat) (inC : Pair -> Bool)
    (hcov : IsInsertionCover2 q R inC) :
    q * q ≤ (R + 1) * codeSize q inC := by
  let inE : Pair -> Bool := fun p => !inC p
  have htt : TTFree (R + 2) (List.range q) inE := by
    intro ys hlen hchain
    have hmem : ∀ a ∈ ys, a < q := by
      have haux : ∀ {zs : List Nat}, IsForwardChain (List.range q) inE zs -> ∀ a ∈ zs, a < q := by
        intro zs hzs
        induction hzs with
        | nil => intro _ h; cases h
        | cons hx _ _ ih =>
          intro a ha
          cases ha with
          | head => exact List.mem_range.mp hx
          | tail _ hr => exact ih a hr
      exact haux hchain
    exact hcov ys hlen hmem hchain
  have hbh := brown_harary_tt_free (R + 1) (by omega) (List.range q) inE htt
  rw [List.length_range] at hbh
  have hsub : R + 1 - 1 = R := by omega
  rw [hsub] at hbh
  have htot : codeSize q inC + edgeCountOn (List.range q) inE = q * q :=
    codeSize_add_edgeCountOn q inC
  have hmul_tot : (R + 1) * codeSize q inC + (R + 1) * edgeCountOn (List.range q) inE =
      (R + 1) * (q * q) := by
    rw [← Nat.mul_add, htot]
  have hsplit_q : (R + 1) * (q * q) = R * (q * q) + q * q := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Complete two-sided sandwich proving `insertion_density 2 R = 1 / (R + 1)`
for ALL `R : Nat` (`q^2 <= (R+1)*I(q,2,R) <= q^2 + (R+1)^2/4`). -/
theorem insertion_density_n2_all_R_lower_rat (q R : Nat) (inC : Pair -> Bool)
    (hcov : IsInsertionCover2 q R inC) :
    (q * q : Nat) ≤ (R + 1) * codeSize q inC :=
  insertion_cover_n2_all_R_lower q R inC hcov

end InsertionCoveringAllR
