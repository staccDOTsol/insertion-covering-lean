/-!
# Exact Size Bound for `(R + 1)`-Partition Insertion Covers (Zero-Import Lean 4.37.1)

Self-contained companion to `InsertionCovering.lean` in
`staccDOTsol/insertion-covering-lean` (`google-deepmind/formal-conjectures#12843`,
`arXiv:2606.15379` Section VII, `insertion_density`).

Proves completely from scratch (`0` imports, zero Mathlib, zero `Std`,
zero `sorry`, zero `native_decide`):
1. `modCover_is_R_insertion_cover`: for ALL `R : Nat`, the `(R + 1)`-partition
   code `modCover R (a, b) := decide (a % (R + 1) = b % (R + 1))` covers every
   word of length `>= R + 2` (pigeonhole).
2. `classCount_eq`: exact residue-class size in `[0, q)`:
   `classCount q m r = q / m + if r < q % m then 1 else 0` (for all `r < m`).
3. `modCover_size_eq_sum_sq`: exact size formula
   `codeSize q (modCover R) = sum_{r=0}^{R} (classCount q (R + 1) r)^2`.
4. `modCover_size_closed_form`: exact closed form
   `codeSize q (modCover R) = rem * (d + 1)^2 + (m - rem) * d^2`
   where `m = R + 1`, `d = q / m`, `rem = q % m`.
5. `insertion_cover_n2_partition_upper`: exact algebraic identity
   `m * codeSize q (modCover R) = q * q + rem * (m - rem)`
   and uniform upper bound
   `4 * m * codeSize q (modCover R) <= 4 * q * q + m * m`
   for ALL `q, R : Nat` (establishing `insertion_density 2 R <= 1 / (R + 1)`).

Note on prior art: by Brown and Harary (1970), the maximum arc count in a
transitive-`K_{R+2}`-free digraph on `q` vertices is `2 * ex(q, K_{R+2})`,
which matches the complement of `modCover R` and shows
`insertion_density 2 R = 1 / (R + 1)` for all `R >= 1`.

Author: @staccoverflow
-/

namespace InsertionCoveringModSize

abbrev Pair := Nat × Nat

def allPairs (q : Nat) : List Pair :=
  (List.range q).flatMap (fun a => (List.range q).map (fun b => (a, b)))

def modCover (R : Nat) (p : Pair) : Bool :=
  decide (p.1 % (R + 1) = p.2 % (R + 1))

def codeSize (q : Nat) (inC : Pair -> Bool) : Nat :=
  (allPairs q).countP inC

def classCount (q m r : Nat) : Nat :=
  (List.range q).countP (fun a => decide (a % m = r))

/-! ## Pigeonhole covering theorem for `modCover R` -/

theorem modCover_is_R_insertion_cover (R : Nat) (y : List Nat) (hlen : R + 2 ≤ y.length) :
    ∃ i j : Nat, i < j ∧ j < y.length ∧ modCover R (y.getD i 0, y.getD j 0) = true := by
  have hdup : ¬ ((List.range (R + 2)).map (fun i => y.getD i 0 % (R + 1))).Nodup := by
    intro hnd
    have hsub : ∀ r ∈ (List.range (R + 2)).map (fun i => y.getD i 0 % (R + 1)),
        r ∈ List.range (R + 1) := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨i, _, rfl⟩
      exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hle : ((List.range (R + 2)).map (fun i => y.getD i 0 % (R + 1))).length ≤
        (List.range (R + 1)).length :=
      List.Nodup.length_le_of_subset hnd hsub
    simp at hle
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

/-! ## Exact residue-class counting lemma -/

theorem classCount_succ (q m r : Nat) :
    classCount (q + 1) m r = classCount q m r + if q % m = r then 1 else 0 := by
  unfold classCount
  rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
  by_cases h : q % m = r
  · simp [h]
  · simp [h]

theorem classCount_add_mod (d m r : Nat) (hr : r < m) :
    classCount (d * m) m r = d := by
  induction d with
  | zero => simp [classCount]
  | succ d ih =>
    have hstep_le : ∀ (k : Nat), k ≤ m ->
        classCount (d * m + k) m r = classCount (d * m) m r +
          if r < k then 1 else 0 := by
      intro k hkm
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [← Nat.add_assoc, classCount_succ, ihk (by omega)]
        have hmod : (d * m + k) % m = k := by
          rw [Nat.add_comm, Nat.mul_comm d m, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        by_cases heq : k = r
        · subst heq
          have h1 : ¬ k < k := by omega
          have h2 : k < k + 1 := by omega
          simp [h1, h2]
        · by_cases hlt : r < k
          · have h2 : r < k + 1 := by omega
            simp [heq, hlt, h2]
          · have h2 : ¬ r < k + 1 := by omega
            simp [heq, hlt, h2]
    have hmul : (d + 1) * m = d * m + m := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul, hstep_le m (Nat.le_refl m), ih]
    simp [hr]

theorem classCount_eq (q m r : Nat) (hm : 0 < m) (hr : r < m) :
    classCount q m r = q / m + if r < q % m then 1 else 0 := by
  have hdiv : q = (q / m) * m + q % m := by
    have := Nat.div_add_mod q m
    rw [Nat.mul_comm] at this
    exact this.symm
  have hrem_lt : q % m < m := Nat.mod_lt q hm
  have hstep_le : ∀ (d k : Nat), k ≤ m ->
      classCount (d * m + k) m r = classCount (d * m) m r +
        if r < k then 1 else 0 := by
    intro d k hkm
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [← Nat.add_assoc, classCount_succ, ihk (by omega)]
      have hmod : (d * m + k) % m = k := by
        rw [Nat.add_comm, Nat.mul_comm d m, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      by_cases heq : k = r
      · subst heq
        have h1 : ¬ k < k := by omega
        have h2 : k < k + 1 := by omega
        simp [h1, h2]
      · by_cases hlt : r < k
        · have h2 : r < k + 1 := by omega
          simp [heq, hlt, h2]
        · have h2 : ¬ r < k + 1 := by omega
          simp [heq, hlt, h2]
  conv => lhs; rw [hdiv]
  rw [hstep_le (q / m) (q % m) (Nat.le_of_lt hrem_lt), classCount_add_mod (q / m) m r hr]

/-! ## Exact size of `modCover R` as sum of squared class counts -/

theorem codeSize_modCover_eq_sum_rows (q R : Nat) :
    codeSize q (modCover R) =
      ((List.range q).map (fun a => classCount q (R + 1) (a % (R + 1)))).foldr (· + ·) 0 := by
  have haux : ∀ (xs : List Nat),
      (xs.flatMap (fun a => (List.range q).map (fun b => (a, b)))).countP (modCover R) =
        (xs.map (fun a => classCount q (R + 1) (a % (R + 1)))).foldr (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.countP_append, List.map_cons, List.foldr_cons, ih]
      have hrow : ((List.range q).map (fun b => (x, b))).countP (modCover R) =
          classCount q (R + 1) (x % (R + 1)) := by
        rw [List.countP_map]
        unfold classCount
        apply List.countP_congr
        intro b _
        simp [modCover, eq_comm]
      rw [hrow]
  exact haux (List.range q)

theorem sum_classCount_sq (q m : Nat) (hm : 0 < m) :
    ((List.range q).map (fun a => classCount q m (a % m))).foldr (· + ·) 0 =
      ((List.range m).map (fun r => classCount q m r * classCount q m r)).foldr (· + ·) 0 := by
  have haux : ∀ (xs : List Nat),
      (xs.map (fun a => classCount q m (a % m))).foldr (· + ·) 0 =
        ((List.range m).map (fun r => xs.countP (fun a => decide (a % m = r)) * classCount q m r)).foldr (· + ·) 0 := by
    intro xs
    induction xs with
    | nil =>
      simp
      have h0 : ∀ (rs : List Nat), (rs.map (fun _ => 0)).foldr (· + ·) 0 = 0 := by
        intro rs; induction rs with
        | nil => rfl
        | cons _ _ ihr => simp [ihr]
      exact (h0 (List.range m)).symm
    | cons x xs ih =>
      rw [List.map_cons, List.foldr_cons, ih]
      have hbump' : ∀ (rs : List Nat), rs.Nodup -> (x % m) ∈ rs ->
          (rs.map (fun r => ((x :: xs).countP (fun a => decide (a % m = r))) * classCount q m r)).foldr (· + ·) 0 =
          classCount q m (x % m) +
          (rs.map (fun r => (xs.countP (fun a => decide (a % m = r))) * classCount q m r)).foldr (· + ·) 0 := by
        intro rs hnd hr0
        induction rs with
        | nil => cases hr0
        | cons r rs ihr =>
          have hpair := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.foldr_cons, List.countP_cons]
          by_cases heq : x % m = r
          · subst heq
            have hnot : x % m ∉ rs := hpair.1
            have htail : (rs.map (fun r' =>
                (xs.countP (fun a => decide (a % m = r')) + if decide (x % m = r') = true then 1 else 0) *
                classCount q m r')).foldr (· + ·) 0 =
              (rs.map (fun r' =>
                xs.countP (fun a => decide (a % m = r')) * classCount q m r')).foldr (· + ·) 0 := by
              congr 1
              apply List.map_congr_left
              intro r' hr'
              have hne : x % m ≠ r' := fun h => hnot (h ▸ hr')
              simp [hne]
            rw [htail]
            simp [Nat.add_mul, Nat.one_mul]
            omega
          · have hmem : x % m ∈ rs := by
              cases hr0 with
              | head => exact absurd rfl heq
              | tail _ hm' => exact hm'
            have hih := ihr hpair.2 hmem
            simp only [List.countP_cons] at hih
            rw [hih]
            simp [heq]
            omega
      exact (hbump' (List.range m) List.nodup_range (List.mem_range.mpr (Nat.mod_lt x hm))).symm
  exact haux (List.range q)

theorem modCover_size_eq_sum_sq (q R : Nat) :
    codeSize q (modCover R) =
      ((List.range (R + 1)).map (fun r => classCount q (R + 1) r * classCount q (R + 1) r)).foldr (· + ·) 0 := by
  rw [codeSize_modCover_eq_sum_rows, sum_classCount_sq q (R + 1) (by omega)]

/-! ## Closed-form size and uniform `1 / (R + 1)` upper bound -/

theorem sum_classCount_sq_closed_form (m d rem : Nat) (hrem : rem ≤ m) :
    ((List.range m).map (fun r =>
      (d + if r < rem then 1 else 0) * (d + if r < rem then 1 else 0))).foldr (· + ·) 0 =
      rem * ((d + 1) * (d + 1)) + (m - rem) * (d * d) := by
  induction m with
  | zero =>
    have : rem = 0 := by omega
    subst this; simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    have hacc : ∀ (ls : List Nat) (k : Nat),
        ls.foldr (· + ·) k = ls.foldr (· + ·) 0 + k := by
      intro ls; induction ls with
      | nil => intro k; simp only [List.foldr_nil, Nat.zero_add]
      | cons l ls ihl =>
        intro k
        rw [List.foldr_cons, List.foldr_cons, ihl k, ihl 0, Nat.add_assoc, Nat.add_zero]
        omega
    rw [hacc]
    by_cases hrm : rem = m + 1
    · subst hrm
      have hlt : m < m + 1 := by omega
      have hconst : ((List.range m).map (fun r =>
          (d + if r < m + 1 then 1 else 0) * (d + if r < m + 1 then 1 else 0))).foldr (· + ·) 0 =
          m * ((d + 1) * (d + 1)) := by
        have hstep : ∀ (xs : List Nat), (∀ r ∈ xs, r < m + 1) ->
            (xs.map (fun r => (d + if r < m + 1 then 1 else 0) *
              (d + if r < m + 1 then 1 else 0))).foldr (· + ·) 0 =
            xs.length * ((d + 1) * (d + 1)) := by
          intro xs hxs; induction xs with
          | nil => simp
          | cons x xs ihx =>
            have hx := hxs x (List.Mem.head xs)
            have htl := ihx (fun y hy => hxs y (List.Mem.tail x hy))
            rw [List.map_cons, List.foldr_cons, List.length_cons, htl]
            simp [hx, Nat.add_mul, Nat.one_mul]; omega
        rw [hstep (List.range m) (fun r hr => by have := List.mem_range.mp hr; omega),
            List.length_range]
      rw [hconst]
      simp [hlt, Nat.add_mul, Nat.one_mul]
    · have hle : rem ≤ m := by omega
      have hnot : ¬ m < rem := by omega
      rw [ih hle]
      simp only [hnot, ↓reduceIte, Nat.add_zero]
      have hsub : m + 1 - rem = (m - rem) + 1 := by omega
      rw [hsub]
      simp only [Nat.add_mul, Nat.one_mul]
      omega

/-- Exact closed form for the size of `modCover R` on `[q]^2`. -/
theorem modCover_size_closed_form (q R : Nat) :
    codeSize q (modCover R) =
      (q % (R + 1)) * ((q / (R + 1) + 1) * (q / (R + 1) + 1)) +
      ((R + 1) - q % (R + 1)) * ((q / (R + 1)) * (q / (R + 1))) := by
  rw [modCover_size_eq_sum_sq]
  have hmap_eq : (List.range (R + 1)).map (fun r => classCount q (R + 1) r * classCount q (R + 1) r) =
      (List.range (R + 1)).map (fun r =>
        (q / (R + 1) + if r < q % (R + 1) then 1 else 0) *
        (q / (R + 1) + if r < q % (R + 1) then 1 else 0)) := by
    apply List.map_congr_left
    intro r hr
    rw [classCount_eq q (R + 1) r (by omega) (List.mem_range.mp hr)]
  rw [hmap_eq]
  exact sum_classCount_sq_closed_form (R + 1) (q / (R + 1)) (q % (R + 1))
    (Nat.le_of_lt (Nat.mod_lt q (by omega)))

/-- **Exact Algebraic Identity & Upper Bound (`FC#12843`, `n = 2`, ALL `q, R : Nat`):**
For `m = R + 1` and `rem = q % m`:
1. `m * codeSize q (modCover R) = q * q + rem * (m - rem)` (exact!).
2. `4 * m * codeSize q (modCover R) <= 4 * q * q + m * m` (uniform!),
   establishing `insertion_density 2 R <= 1 / (R + 1)` for ALL `R : Nat`. -/
theorem insertion_cover_n2_partition_upper (q R : Nat) :
    (R + 1) * codeSize q (modCover R) =
      q * q + (q % (R + 1)) * ((R + 1) - q % (R + 1)) ∧
    4 * ((R + 1) * codeSize q (modCover R)) ≤ 4 * (q * q) + (R + 1) * (R + 1) := by
  let m := R + 1
  let d := q / m
  let r := q % m
  have hr_le : r ≤ m := Nat.le_of_lt (Nat.mod_lt q (by omega))
  have hdiv : q = m * d + r := (Nat.div_add_mod q m).symm
  have hident : m * codeSize q (modCover R) = q * q + r * (m - r) := by
    rw [modCover_size_closed_form]
    change m * (r * ((d + 1) * (d + 1)) + (m - r) * (d * d)) = q * q + r * (m - r)
    have hq_sq : q * q = m * m * (d * d) + 2 * (m * d * r) + r * r := by
      rw [hdiv, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : m * d * (m * d) = m * m * (d * d) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm d m d, ← Nat.mul_assoc]
      have h2 : r * (m * d) = m * d * r := Nat.mul_comm r _
      rw [h1, h2, Nat.two_mul]
      omega
    have hlhs : r * ((d + 1) * (d + 1)) + (m - r) * (d * d) = m * (d * d) + 2 * (d * r) + r := by
      have hd1 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.two_mul]
        omega
      rw [hd1, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have hsum : r * (d * d) + (m - r) * (d * d) = m * (d * d) := by
        rw [← Nat.add_mul]
        have : r + (m - r) = m := by omega
        rw [this]
      have h2dr : r * (2 * d) = 2 * (d * r) := by
        rw [Nat.mul_left_comm r 2 d, Nat.mul_comm r d]
      rw [h2dr]
      omega
    rw [hlhs, Nat.mul_add, Nat.mul_add, hq_sq]
    have ht1 : m * (m * (d * d)) = m * m * (d * d) := (Nat.mul_assoc m m (d * d)).symm
    have ht2 : m * (2 * (d * r)) = 2 * (m * d * r) := by
      rw [Nat.mul_left_comm m 2 _, ← Nat.mul_assoc m d r]
    have ht3 : m * r = r * r + r * (m - r) := by
      rw [Nat.mul_comm m r, ← Nat.mul_add]
      have : r + (m - r) = m := by omega
      rw [this]
    rw [ht1, ht2, ht3]
    omega
  refine ⟨hident, ?_⟩
  rw [hident, Nat.mul_add]
  have hamgm : 4 * (r * (m - r)) ≤ m * m := by
    have hsq : (0 : Int) ≤ ((r : Int) - ((m - r : Nat) : Int)) * ((r : Int) - ((m - r : Nat) : Int)) := by
      by_cases h : (0 : Int) ≤ (r : Int) - ((m - r : Nat) : Int)
      · exact Int.mul_nonneg h h
      · have hn : (0 : Int) ≤ -((r : Int) - ((m - r : Nat) : Int)) := by omega
        have hm := Int.mul_nonneg hn hn
        rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hm
    have hident_i : ((r : Int) - ((m - r : Nat) : Int)) * ((r : Int) - ((m - r : Nat) : Int)) +
        4 * ((r : Int) * ((m - r : Nat) : Int)) = (m : Int) * (m : Int) := by
      have hm_eq : (m : Int) = (r : Int) + ((m - r : Nat) : Int) := by omega
      rw [hm_eq, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
      have hc : ((m - r : Nat) : Int) * (r : Int) = (r : Int) * ((m - r : Nat) : Int) :=
        Int.mul_comm _ _
      have h4 : (4 : Int) * ((r : Int) * ((m - r : Nat) : Int)) =
          (r : Int) * ((m - r : Nat) : Int) + (r : Int) * ((m - r : Nat) : Int) +
          (r : Int) * ((m - r : Nat) : Int) + (r : Int) * ((m - r : Nat) : Int) := by
        rw [show (4 : Int) = 1 + 1 + 1 + 1 by rfl, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
      omega
    have hi : 4 * ((r : Int) * ((m - r : Nat) : Int)) ≤ (m : Int) * (m : Int) := by omega
    exact_mod_cast hi
  change 4 * (q * q) + 4 * (r * (m - r)) ≤ 4 * (q * q) + m * m
  omega

end InsertionCoveringModSize
