/-
  QldpcFormal/Core.lean
  =====================
  Pure Init-only Lean 4.34.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 ofReduceBool)
  Soundness kernel for exact CSS minimum-distance and rank certificates:
    1. Exact CSS definitions: InKer, InRowSpace, IsLogical, hammingWeight, StabMin, CssCommute, HasExactRank
    2. ker_even_weight: odd column degrees => every kernel vector has even Hamming weight
    3. min_weight_stab_min: CSS commutation + logical of weight <= W => stabilizer-minimal logical of weight <= W
    4. transitive_anchor_reduction: transitive Aut(HX, HZ) => anchor qubit 0 = true WLOG
    5. zx_duality_distance: bijective ZX swap permutation => d_X >= d implies d_Z >= d
    6. replayLoop_sound: pure-kernel GMP-bitmask B&B refutation-stream soundness (all 6 opcodes)
-/

namespace QldpcFormal

-- ============================================================================
-- 1. CORE GF(2) VECTOR & CSS DEFINITIONS
-- ============================================================================

abbrev Vec := Nat → Bool

def boolNat : Bool → Nat
  | true => 1
  | false => 0

def hammingWeight : Nat → Vec → Nat
  | 0, _ => 0
  | n + 1, v => hammingWeight n v + boolNat (v n)

def rowParity (row : List Nat) (v : Vec) : Bool :=
  row.foldl (fun acc q => xor acc (v q)) false

def InKer (checks : List (List Nat)) (v : Vec) : Prop :=
  ∀ r ∈ checks, rowParity r v = false

def rowVec (row : List Nat) : Vec :=
  fun q => row.contains q

def xorVec (u v : Vec) : Vec :=
  fun q => xor (u q) (v q)

def xorComb (rows : List (List Nat)) (coeffs : List Bool) : Vec :=
  fun q =>
    (rows.zip coeffs).foldl (fun acc p => if p.2 then xor acc (p.1.contains q) else acc) false

def InRowSpace (n : Nat) (rows : List (List Nat)) (v : Vec) : Prop :=
  ∃ coeffs : List Bool, coeffs.length = rows.length ∧ ∀ q, q < n → v q = xorComb rows coeffs q

def IsLogical (n : Nat) (Hsame Hopp : List (List Nat)) (v : Vec) : Prop :=
  InKer Hopp v ∧ ¬ InRowSpace n Hsame v

def CssCommute (HX HZ : List (List Nat)) : Prop :=
  ∀ rx ∈ HX, ∀ rz ∈ HZ, rowParity rz (rowVec rx) = false

def StabMin (stabs : List (List Nat)) (v : Vec) : Prop :=
  ∀ h ∈ stabs, 2 * (h.filter (fun q => v q)).length ≤ h.length

-- ============================================================================
-- 2. ELEMENTARY BIT & PARITY LEMMAS
-- ============================================================================

theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem nat_beq_ne_of_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq; subst heq; simp at h

theorem testBit_zero (i : Nat) : Nat.testBit 0 i = false := by
  simp [Nat.testBit]

theorem rowParity_foldl_xor (row : List Nat) (v : Vec) (b : Bool) :
    row.foldl (fun acc q => xor acc (v q)) b = xor b (rowParity row v) := by
  unfold rowParity
  induction row generalizing b with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor b (v q)), ih (v q)]
    cases b <;> cases v q <;> cases List.foldl (fun acc q => acc ^^ v q) false qs <;> rfl

theorem rowParity_cons (q : Nat) (qs : List Nat) (v : Vec) :
    rowParity (q :: qs) v = xor (v q) (rowParity qs v) := by
  unfold rowParity
  simp only [List.foldl_cons, Bool.false_xor]
  exact rowParity_foldl_xor qs v (v q)

theorem rowParity_nil (v : Vec) : rowParity [] v = false := rfl

theorem rowParity_xorVec (row : List Nat) (u v : Vec) :
    rowParity row (xorVec u v) = xor (rowParity row u) (rowParity row v) := by
  induction row with
  | nil => rfl
  | cons q qs ih =>
    rw [rowParity_cons, rowParity_cons, rowParity_cons, ih]
    unfold xorVec
    cases u q <;> cases v q <;> cases rowParity qs u <;> cases rowParity qs v <;> rfl

theorem rowParity_congr (row : List Nat) (u v : Vec) (h : ∀ q ∈ row, u q = v q) :
    rowParity row u = rowParity row v := by
  induction row with
  | nil => rfl
  | cons q qs ih =>
    rw [rowParity_cons, rowParity_cons, h q (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem inKer_xorVec {checks : List (List Nat)} {u v : Vec}
    (hu : InKer checks u) (hv : InKer checks v) : InKer checks (xorVec u v) := by
  intro r hr
  rw [rowParity_xorVec, hu r hr, hv r hr]
  rfl

theorem inKer_congr {n : Nat} {checks : List (List Nat)} {u v : Vec}
    (hvalid : ∀ r ∈ checks, ∀ q ∈ r, q < n)
    (heq : ∀ q, q < n → u q = v q) (hu : InKer checks u) : InKer checks v := by
  intro r hr
  rw [← rowParity_congr r u v (fun q hq => heq q (hvalid r hr q hq))]
  exact hu r hr

theorem xorComb_foldl_xor (pairs : List (List Nat × Bool)) (q : Nat) (b : Bool) :
    pairs.foldl (fun acc p => if p.2 then xor acc (p.1.contains q) else acc) b =
    xor b (pairs.foldl (fun acc p => if p.2 then xor acc (p.1.contains q) else acc) false) := by
  induction pairs generalizing b with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    cases p.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih b
    · simp only [↓reduceIte, Bool.false_xor]
      rw [ih (xor b (p.1.contains q)), ih (p.1.contains q)]
      cases b <;> cases p.1.contains q <;>
        cases ps.foldl (fun acc p => if p.2 then xor acc (p.1.contains q) else acc) false <;> rfl

theorem xorComb_xor (rows : List (List Nat)) (c1 c2 : List Bool)
    (h1 : c1.length = rows.length) (h2 : c2.length = rows.length) (q : Nat) :
    xorComb rows (List.zipWith xor c1 c2) q = xor (xorComb rows c1 q) (xorComb rows c2 q) := by
  unfold xorComb
  induction rows generalizing c1 c2 with
  | nil => cases c1 <;> cases c2 <;> simp at h1 h2 ⊢
  | cons r rs ih =>
    cases c1 with
    | nil => simp at h1
    | cons a as =>
      cases c2 with
      | nil => simp at h2
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
        simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.foldl_cons]
        have hstep := ih as bs h1 h2
        rw [xorComb_foldl_xor (rs.zip (List.zipWith xor as bs)) q]
        rw [xorComb_foldl_xor (rs.zip as) q]
        rw [xorComb_foldl_xor (rs.zip bs) q]
        rw [hstep]
        cases a <;> cases b <;> cases r.contains q <;>
          cases (rs.zip as).foldl (fun acc p => if p.2 then xor acc (p.1.contains q) else acc) false <;>
          cases (rs.zip bs).foldl (fun acc p => if p.2 then xor acc (p.1.contains q) else acc) false <;> rfl

theorem inRowSpace_self (n : Nat) (rows : List (List Nat)) (h : List Nat) (hh : h ∈ rows) :
    InRowSpace n rows (rowVec h) := by
  induction rows with
  | nil => cases hh
  | cons r rs ih =>
    rcases List.mem_cons.mp hh with rfl | hmem
    · refine ⟨true :: List.replicate rs.length false, by simp, fun q _ => ?_⟩
      unfold xorComb rowVec
      simp only [List.zip_cons_cons, List.foldl_cons, ↓reduceIte, Bool.false_xor]
      have hzero : ∀ (ls : List (List Nat)) (b : Bool),
          (ls.zip (List.replicate ls.length false)).foldl
            (fun acc p => if p.2 then xor acc (p.1.contains q) else acc) b = b := by
        intro ls
        induction ls with
        | nil => intro b; rfl
        | cons x xs ihx =>
          intro b
          simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.foldl_cons,
                     Bool.false_eq_true, ↓reduceIte]
          exact ihx b
      rw [hzero rs]
    · rcases ih hmem with ⟨cs, hlen, heq⟩
      refine ⟨false :: cs, by simp [hlen], fun q hq => ?_⟩
      unfold xorComb
      simp only [List.zip_cons_cons, List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
      exact heq q hq

theorem inRowSpace_xor {n : Nat} {rows : List (List Nat)} {u v : Vec}
    (hu : InRowSpace n rows u) (hv : InRowSpace n rows v) :
    InRowSpace n rows (xorVec u v) := by
  rcases hu with ⟨c1, h1, hu⟩
  rcases hv with ⟨c2, h2, hv⟩
  refine ⟨List.zipWith xor c1 c2, by simp [h1, h2], fun q hq => ?_⟩
  rw [xorComb_xor rows c1 c2 h1 h2 q]
  unfold xorVec
  rw [hu q hq, hv q hq]

theorem not_inRowSpace_xor_row {n : Nat} {rows : List (List Nat)} {v : Vec} {h : List Nat}
    (hh : h ∈ rows) (hnv : ¬ InRowSpace n rows v) :
    ¬ InRowSpace n rows (xorVec v (rowVec h)) := by
  intro hmem
  apply hnv
  have h1 := inRowSpace_xor hmem (inRowSpace_self n rows h hh)
  rcases h1 with ⟨cs, hlen, heq⟩
  refine ⟨cs, hlen, fun q hq => ?_⟩
  have hq' := heq q hq
  unfold xorVec at hq'
  cases hv : v q <;> cases hr : (rowVec h) q <;> simp [hv, hr] at hq' ⊢ <;> exact hq'

theorem inRowSpace_zero (n : Nat) (rows : List (List Nat)) :
    InRowSpace n rows (fun _ => false) := by
  refine ⟨List.replicate rows.length false, by simp, fun q _ => ?_⟩
  unfold xorComb
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.foldl_cons,
               Bool.false_eq_true, ↓reduceIte]
    exact ih

theorem logical_nonzero {n : Nat} {Hsame Hopp : List (List Nat)} {v : Vec}
    (hL : IsLogical n Hsame Hopp v) : ∃ q, q < n ∧ v q = true := by
  by_cases h : ∃ q, q < n ∧ v q = true
  · exact h
  · exfalso
    apply hL.2
    rcases inRowSpace_zero n Hsame with ⟨cs, hlen, h0⟩
    refine ⟨cs, hlen, fun q hq => ?_⟩
    have hvq : v q = false := by
      cases hv : v q with
      | false => rfl
      | true => exact absurd ⟨q, hq, hv⟩ h
    rw [hvq]
    exact h0 q hq

-- ============================================================================
-- 3. HAMMING WEIGHT & STABILIZER-MINIMALITY REDUCTION (min_weight_stab_min)
-- ============================================================================

def countIn (n : Nat) (row : List Nat) (v : Vec) : Nat :=
  hammingWeight n (fun q => row.contains q && v q)

theorem hammingWeight_xor_row (n : Nat) (row : List Nat) (v : Vec) :
    hammingWeight n (xorVec v (rowVec row)) + 2 * countIn n row v =
    hammingWeight n v + hammingWeight n (rowVec row) := by
  unfold countIn xorVec rowVec
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [hammingWeight]
    cases v k <;> cases row.contains k <;> simp only [boolNat, Bool.false_xor, Bool.true_xor, Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false] <;> omega

theorem countIn_eq_filter_nodup (n : Nat) (row : List Nat) (v : Vec)
    (hnd : row.Nodup) (hlt : ∀ q ∈ row, q < n) :
    countIn n row v = (row.filter (fun q => v q)).length := by
  unfold countIn
  induction row with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    have hz : ∀ m, hammingWeight m (fun _ => false) = 0 := by
      intro m; induction m with | zero => rfl | succ k ihk => simp [hammingWeight, boolNat, ihk]
    exact hz n
  | cons a as ih =>
    have hnd_a : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hnd
    have ha_lt : a < n := hlt a (by simp)
    have has_lt : ∀ q ∈ as, q < n := fun q hq => hlt q (by simp [hq])
    have hstep : ∀ m,
        hammingWeight m (fun q => (a :: as).contains q && v q) =
        hammingWeight m (fun q => as.contains q && v q) +
          boolNat (decide (a < m) && v a) := by
      intro m
      induction m with
      | zero => simp [hammingWeight, boolNat]
      | succ k ihk =>
        simp only [hammingWeight, ihk]
        by_cases hka : k = a
        · subst hka
          have hna : as.contains k = false := by
            cases hc : as.contains k with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc) hnd_a.1
          have hca : (k :: as).contains k = true := by simp
          rw [hna, hca]
          cases v k <;> simp [boolNat] <;> omega
        · have hca : (a :: as).contains k = as.contains k := by
            rw [List.contains_cons]
            have hne : (k == a) = false := beq_eq_false_iff_ne.mpr hka
            simp [hne]
          rw [hca]
          by_cases hlt1 : a < k
          · have hlt2 : a < k + 1 := by omega
            simp only [hlt1, hlt2, decide_true]; omega
          · have hlt2 : ¬(a < k + 1) := by omega
            simp only [hlt1, hlt2, decide_false]; omega
    rw [hstep n, ih hnd_a.2 has_lt]
    simp only [List.filter_cons]
    cases hv : v a <;> simp only [ha_lt, decide_true, Bool.and_true, Bool.and_false, boolNat, List.length_cons, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem list_filter_const_true (l : List Nat) : l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem hammingWeight_rowVec_nodup (n : Nat) (row : List Nat)
    (hnd : row.Nodup) (hlt : ∀ q ∈ row, q < n) :
    hammingWeight n (rowVec row) = row.length := by
  have h1 := countIn_eq_filter_nodup n row (fun _ => true) hnd hlt
  unfold countIn at h1
  have h2 : (fun q => row.contains q && true) = rowVec row := by
    funext q; simp [rowVec]
  rw [h2, list_filter_const_true] at h1
  exact h1

/-- Minimum-weight reduction: if any logical of weight ≤ W exists, then a stabilizer-minimal
    logical of weight ≤ W exists (by strong induction on `hammingWeight n v`). -/
theorem min_weight_stab_min {n W : Nat} {HX HZ : List (List Nat)}
    (hcomm : CssCommute HX HZ)
    (hndX : ∀ h ∈ HX, h.Nodup)
    (hltX : ∀ h ∈ HX, ∀ q ∈ h, q < n) :
    ∀ w, ∀ v : Vec, IsLogical n HX HZ v → hammingWeight n v = w → w ≤ W →
      ∃ vstar : Vec, IsLogical n HX HZ vstar ∧ hammingWeight n vstar ≤ W ∧ StabMin HX vstar := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro v hL hw hle
    by_cases hsm : StabMin HX v
    · exact ⟨v, hL, by omega, hsm⟩
    · -- There exists h ∈ HX violating 2 * (h.filter v).length ≤ h.length
      have hex : ∃ h ∈ HX, ¬ (2 * (h.filter (fun q => v q)).length ≤ h.length) := by
        unfold StabMin at hsm
        by_cases he : ∃ h ∈ HX, ¬ (2 * (h.filter (fun q => v q)).length ≤ h.length)
        · exact he
        · exfalso; apply hsm; intro h hh
          by_cases hok : 2 * (h.filter (fun q => v q)).length ≤ h.length
          · exact hok
          · exact absurd ⟨h, hh, hok⟩ he
      rcases hex with ⟨h, hh, hbad⟩
      let v' := xorVec v (rowVec h)
      have hL' : IsLogical n HX HZ v' :=
        ⟨inKer_xorVec hL.1 (fun rz hrz => hcomm h hh rz hrz),
         not_inRowSpace_xor_row hh hL.2⟩
      have hwt := hammingWeight_xor_row n h v
      rw [countIn_eq_filter_nodup n h v (hndX h hh) (hltX h hh),
          hammingWeight_rowVec_nodup n h (hndX h hh) (hltX h hh)] at hwt
      have hlt_w : hammingWeight n v' < w := by
        change hammingWeight n (xorVec v (rowVec h)) < w
        omega
      exact ih (hammingWeight n v') hlt_w v' hL' rfl (by omega)

-- ============================================================================
-- 4. EVEN-WEIGHT PARITY THEOREM (ker_even_weight)
-- ============================================================================

def colCount (checks : List (List Nat)) (q : Nat) : Nat :=
  (checks.filter (fun r => r.contains q)).length

def rowSumWeight (checks : List (List Nat)) (v : Vec) : Nat :=
  checks.foldl (fun acc r => acc + (r.filter (fun q => v q)).length) 0

theorem rowParity_eq_filter_odd (r : List Nat) (v : Vec) :
    rowParity r v = decide ((r.filter (fun q => v q)).length % 2 = 1) := by
  induction r with
  | nil => rfl
  | cons q qs ih =>
    rw [rowParity_cons, ih]
    simp only [List.filter_cons]
    cases v q
    · simp
    · simp only
      have hmod : ((qs.filter (fun q => v q)).length + 1) % 2 = 1 ↔ (qs.filter (fun q => v q)).length % 2 = 0 := by omega
      cases hm : (qs.filter (fun q => v q)).length % 2 with
      | zero =>
        have : ((qs.filter (fun q => v q)).length + 1) % 2 = 1 := by omega
        simp [this]
      | succ k =>
        have hk : k = 0 := by omega
        subst hk
        have : ((qs.filter (fun q => v q)).length + 1) % 2 = 0 := by omega
        simp [this]

theorem foldl_add_init {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

theorem rowSumWeight_even_of_inKer {checks : List (List Nat)} {v : Vec}
    (hker : InKer checks v) : rowSumWeight checks v % 2 = 0 := by
  unfold rowSumWeight
  induction checks with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init rs (fun r => (r.filter (fun q => v q)).length)]
    have hr0 : rowParity r v = false := hker r (by simp)
    rw [rowParity_eq_filter_odd] at hr0
    have hre : (r.filter (fun q => v q)).length % 2 = 0 := by
      cases hm : (r.filter (fun q => v q)).length % 2 with
      | zero => rfl
      | succ k =>
        have : k = 0 := by omega
        subst this; simp [hm] at hr0
    have hrs := ih (fun x hx => hker x (by simp [hx]))
    omega

def colSumWeight (n : Nat) (checks : List (List Nat)) (v : Vec) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => colSumWeight k checks v + match v k with | true => colCount checks k | false => 0

theorem countIn_eq_colSum_single (n : Nat) (r : List Nat) (v : Vec) :
    countIn n r v = colSumWeight n [r] v := by
  unfold countIn
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [hammingWeight, colSumWeight, colCount, List.filter_cons, List.filter_nil]
    rw [ih]
    cases r.contains k <;> cases v k <;> simp [boolNat]

theorem filter_len_eq_colSum_single (n : Nat) (r : List Nat) (v : Vec)
    (hnd : r.Nodup) (hlt : ∀ q ∈ r, q < n) :
    (r.filter (fun q => v q)).length = colSumWeight n [r] v := by
  rw [← countIn_eq_filter_nodup n r v hnd hlt]
  exact countIn_eq_colSum_single n r v

theorem colCount_cons (r : List Nat) (rs : List (List Nat)) (q : Nat) :
    colCount (r :: rs) q = colCount [r] q + colCount rs q := by
  unfold colCount
  simp only [List.filter_cons, List.filter_nil]
  cases r.contains q <;> simp <;> omega

theorem colSumWeight_cons (n : Nat) (r : List Nat) (rs : List (List Nat)) (v : Vec) :
    colSumWeight n (r :: rs) v = colSumWeight n [r] v + colSumWeight n rs v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [colSumWeight]
    rw [ih, colCount_cons]
    cases v k <;> simp <;> omega

theorem colSumWeight_nil (n : Nat) (v : Vec) : colSumWeight n [] v = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [colSumWeight, colCount, List.filter_nil, List.length_nil, ih]
    cases v k <;> rfl

theorem rowSumWeight_eq_colSumWeight (n : Nat) (checks : List (List Nat)) (v : Vec)
    (hnd : ∀ r ∈ checks, r.Nodup) (hlt : ∀ r ∈ checks, ∀ q ∈ r, q < n) :
    rowSumWeight checks v = colSumWeight n checks v := by
  unfold rowSumWeight
  induction checks with
  | nil => simp [colSumWeight_nil]
  | cons r rs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init rs (fun r => (r.filter (fun q => v q)).length)]
    rw [ih (fun x hx => hnd x (by simp [hx])) (fun x hx => hlt x (by simp [hx]))]
    rw [filter_len_eq_colSum_single n r v (hnd r (by simp)) (hlt r (by simp))]
    have hcons : colSumWeight n (r :: rs) v = colSumWeight n [r] v + colSumWeight n rs v := colSumWeight_cons n r rs v
    omega

theorem colSumWeight_mod2_eq_hammingWeight (n : Nat) (checks : List (List Nat)) (v : Vec)
    (hodd : ∀ q, q < n → colCount checks q % 2 = 1) :
    colSumWeight n checks v % 2 = hammingWeight n v % 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun q hq => hodd q (by omega))
    have hk := hodd k (by omega)
    simp only [colSumWeight, hammingWeight]
    cases v k <;> simp [boolNat] <;> omega

/-- Even-weight parity theorem: if every column of `checks` has odd degree,
    every vector in `ker(checks)` has even Hamming weight. -/
theorem ker_even_weight {n : Nat} {checks : List (List Nat)} {v : Vec}
    (hnd : ∀ r ∈ checks, r.Nodup)
    (hlt : ∀ r ∈ checks, ∀ q ∈ r, q < n)
    (hodd : ∀ q, q < n → colCount checks q % 2 = 1)
    (hker : InKer checks v) :
    hammingWeight n v % 2 = 0 := by
  have h1 := rowSumWeight_even_of_inKer hker
  rw [rowSumWeight_eq_colSumWeight n checks v hnd hlt] at h1
  rw [colSumWeight_mod2_eq_hammingWeight n checks v hodd] at h1
  exact h1

-- ============================================================================
-- 5. PERMUTATIONS, AUTOMORPHISM TRANSITIVITY, AND ZX DUALITY
-- ============================================================================

def IsPerm (n : Nat) (f finv : Nat → Nat) : Prop :=
  (∀ q, q < n → f q < n) ∧
  (∀ q, q < n → finv q < n) ∧
  (∀ q, q < n → finv (f q) = q) ∧
  (∀ q, q < n → f (finv q) = q)

def pullback (f : Nat → Nat) (v : Vec) : Vec :=
  fun q => v (f q)

def clearBit (v : Vec) (a : Nat) : Vec :=
  fun q => if q == a then false else v q

theorem hammingWeight_congr (n : Nat) (u v : Vec) (h : ∀ q, q < n → u q = v q) :
    hammingWeight n u = hammingWeight n v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [hammingWeight, h k (by omega), ih (fun q hq => h q (by omega))]

theorem hammingWeight_zero_all_false (n : Nat) (v : Vec) (h : hammingWeight n v = 0) :
    ∀ q, q < n → v q = false := by
  induction n with
  | zero => intro q hq; omega
  | succ k ih =>
    simp only [hammingWeight] at h
    intro q hq
    by_cases hqk : q = k
    · subst hqk; cases hv : v q <;> simp [hv, boolNat] at h ⊢
    · apply ih (by cases hv : v k <;> simp [hv, boolNat] at h <;> omega) q (by omega)

theorem hammingWeight_all_false (n : Nat) (v : Vec) (h : ∀ q, q < n → v q = false) :
    hammingWeight n v = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [hammingWeight, h k (by omega), boolNat, Nat.add_zero]
    exact ih (fun q hq => h q (by omega))

theorem hammingWeight_pos_exists (n : Nat) (v : Vec) (h : 0 < hammingWeight n v) :
    ∃ a, a < n ∧ v a = true := by
  induction n with
  | zero => simp [hammingWeight] at h
  | succ k ih =>
    simp only [hammingWeight] at h
    cases hv : v k with
    | true => exact ⟨k, by omega, hv⟩
    | false =>
      simp [hv, boolNat] at h
      rcases ih h with ⟨a, ha, hva⟩
      exact ⟨a, by omega, hva⟩

theorem hammingWeight_clearBit (n a : Nat) (v : Vec) (ha : a < n) (hva : v a = true) :
    hammingWeight n v = hammingWeight n (clearBit v a) + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [hammingWeight]
    by_cases hka : k = a
    · subst hka
      have hcongr : hammingWeight k v = hammingWeight k (clearBit v k) := by
        apply hammingWeight_congr
        intro q hq
        unfold clearBit
        have hne : (q == k) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [hne]
      have hck : clearBit v k k = false := by unfold clearBit; simp
      rw [hcongr, hva, hck]; rfl
    · have hck : clearBit v a k = v k := by
        unfold clearBit
        have hne : (k == a) = false := beq_eq_false_iff_ne.mpr hka
        simp [hne]
      have ih' := ih (by omega)
      rw [hck, ih']
      omega

theorem hammingWeight_pullback_aux (n : Nat) (f finv : Nat → Nat) (hp : IsPerm n f finv) :
    ∀ w, ∀ v : Vec, hammingWeight n v = w → hammingWeight n (pullback f v) = w := by
  intro w
  induction w with
  | zero =>
    intro v hw
    apply hammingWeight_all_false
    intro q hq
    exact hammingWeight_zero_all_false n v hw (f q) (hp.1 q hq)
  | succ k ih =>
    intro v hw
    rcases hammingWeight_pos_exists n v (by omega) with ⟨a, ha, hva⟩
    let v' := clearBit v a
    have hw' : hammingWeight n v' = k := by
      have hcb0 := hammingWeight_clearBit n a v ha hva
      change hammingWeight n (clearBit v a) = k
      omega
    have ihv' := ih v' hw'
    let b := finv a
    have hb : b < n := hp.2.1 a ha
    have hpb : pullback f v b = true := by
      unfold pullback b
      rw [hp.2.2.2 a ha]
      exact hva
    have hcongr : hammingWeight n (clearBit (pullback f v) b) = hammingWeight n (pullback f v') := by
      apply hammingWeight_congr
      intro q hq
      unfold clearBit pullback v'
      by_cases hqb : q = b
      · subst hqb
        have hfb : f b = a := hp.2.2.2 a ha
        rw [hfb]
        simp [clearBit]
      · have hne1 : (q == b) = false := beq_eq_false_iff_ne.mpr hqb
        have hfq_ne : f q ≠ a := by
          intro heq
          apply hqb
          have := congrArg finv heq
          rw [hp.2.2.1 q hq] at this
          exact this
        have hne2 : (f q == a) = false := beq_eq_false_iff_ne.mpr hfq_ne
        simp [clearBit, hne1, hne2]
    have hcb := hammingWeight_clearBit n b (pullback f v) hb hpb
    rw [hcongr, ihv'] at hcb
    exact hcb

theorem hammingWeight_pullback {n : Nat} {f finv : Nat → Nat} (hp : IsPerm n f finv) (v : Vec) :
    hammingWeight n (pullback f v) = hammingWeight n v :=
  hammingWeight_pullback_aux n f finv hp (hammingWeight n v) v rfl

/-- `PreservesRows n f src dst` means every row `r ∈ dst` is the pullback of some row `r' ∈ src`
    of the same length (so `r.contains q = r'.contains (f q)` for all `q < n`). -/
def PreservesRows (n : Nat) (f : Nat → Nat) (src dst : List (List Nat)) : Prop :=
  ∀ r ∈ dst, ∃ r' ∈ src, r'.length = r.length ∧ ∀ q, q < n → r.contains q = r'.contains (f q)

theorem countIn_pullback_eq {n : Nat} {f finv : Nat → Nat} (hp : IsPerm n f finv)
    {r r' : List Nat} (heq : ∀ q, q < n → r.contains q = r'.contains (f q)) (v : Vec) :
    countIn n r (pullback f v) = countIn n r' v := by
  unfold countIn
  have h1 : hammingWeight n (fun q => r.contains q && pullback f v q) =
            hammingWeight n (pullback f (fun q => r'.contains q && v q)) := by
    apply hammingWeight_congr
    intro q hq
    unfold pullback
    rw [heq q hq]
  rw [h1]
  exact hammingWeight_pullback hp (fun q => r'.contains q && v q)

theorem pullback_inKer {n : Nat} {f finv : Nat → Nat} {src dst : List (List Nat)}
    (hp : IsPerm n f finv)
    (hndS : ∀ r ∈ src, r.Nodup) (hltS : ∀ r ∈ src, ∀ q ∈ r, q < n)
    (hndD : ∀ r ∈ dst, r.Nodup) (hltD : ∀ r ∈ dst, ∀ q ∈ r, q < n)
    (hpres : PreservesRows n f src dst)
    {v : Vec} (hker : InKer src v) : InKer dst (pullback f v) := by
  intro r hr
  rcases hpres r hr with ⟨r', hr', _, heq⟩
  rw [rowParity_eq_filter_odd]
  rw [← countIn_eq_filter_nodup n r (pullback f v) (hndD r hr) (hltD r hr)]
  rw [countIn_pullback_eq hp heq v]
  rw [countIn_eq_filter_nodup n r' v (hndS r' hr') (hltS r' hr')]
  rw [← rowParity_eq_filter_odd]
  exact hker r' hr'

theorem pullback_stabMin {n : Nat} {f finv : Nat → Nat} {src dst : List (List Nat)}
    (hp : IsPerm n f finv)
    (hndS : ∀ r ∈ src, r.Nodup) (hltS : ∀ r ∈ src, ∀ q ∈ r, q < n)
    (hndD : ∀ r ∈ dst, r.Nodup) (hltD : ∀ r ∈ dst, ∀ q ∈ r, q < n)
    (hpres : PreservesRows n f src dst)
    {v : Vec} (hsm : StabMin src v) : StabMin dst (pullback f v) := by
  intro r hr
  rcases hpres r hr with ⟨r', hr', hlen, heq⟩
  rw [← countIn_eq_filter_nodup n r (pullback f v) (hndD r hr) (hltD r hr)]
  rw [countIn_pullback_eq hp heq v]
  rw [countIn_eq_filter_nodup n r' v (hndS r' hr') (hltS r' hr')]
  rw [← hlen]
  exact hsm r' hr'

theorem inRowSpace_of_pullback_rows {n : Nat} {f finv : Nat → Nat} {src dst : List (List Nat)}
    (hp : IsPerm n f finv)
    (hpres : PreservesRows n f src dst)
    {v : Vec} (hrs : InRowSpace n dst (pullback f v)) : InRowSpace n src v := by
  rcases hrs with ⟨coeffs, hlen, heq⟩
  -- Prove by induction on dst/coeffs that `pullback finv (xorComb dst coeffs)` is in `InRowSpace n src`
  have haux : ∀ (ds : List (List Nat)) (cs : List Bool),
      cs.length = ds.length →
      (∀ r ∈ ds, ∃ r' ∈ src, ∀ q, q < n → r.contains q = r'.contains (f q)) →
      InRowSpace n src (pullback finv (xorComb ds cs)) := by
    intro ds
    induction ds with
    | nil =>
      intro cs hcs _
      cases cs with
      | nil =>
        rcases inRowSpace_zero n src with ⟨zcs, hzlen, hz⟩
        refine ⟨zcs, hzlen, fun q hq => ?_⟩
        exact hz q hq
      | cons _ _ => simp at hcs
    | cons d ds ih =>
      intro cs hcs hsub
      cases cs with
      | nil => simp at hcs
      | cons c cs' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hcs
        have htail := ih cs' hcs (fun r hr => hsub r (by simp [hr]))
        cases c with
        | false =>
          rcases htail with ⟨tcs, htlen, hteq⟩
          refine ⟨tcs, htlen, fun q hq => ?_⟩
          have h1 := hteq q hq
          unfold pullback xorComb at h1 ⊢
          simp only [List.zip_cons_cons, List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
          exact h1
        | true =>
          rcases hsub d (by simp) with ⟨r', hr', hreq⟩
          have hcomb := inRowSpace_xor (inRowSpace_self n src r' hr') htail
          rcases hcomb with ⟨ucs, hulen, hueq⟩
          refine ⟨ucs, hulen, fun q hq => ?_⟩
          have h1 := hueq q hq
          unfold xorVec rowVec pullback xorComb at h1
          unfold pullback xorComb
          simp only [List.zip_cons_cons, List.foldl_cons, ↓reduceIte, Bool.false_xor]
          rw [xorComb_foldl_xor (ds.zip cs') (finv q)]
          have hfinv : finv q < n := hp.2.1 q hq
          have hff : f (finv q) = q := hp.2.2.2 q hq
          rw [hreq (finv q) hfinv, hff]
          exact h1
  have hmain := haux dst coeffs hlen (fun r hr => by
    rcases hpres r hr with ⟨r', hr', _, hq⟩; exact ⟨r', hr', hq⟩)
  rcases hmain with ⟨sc, hslen, hseq⟩
  refine ⟨sc, hslen, fun q hq => ?_⟩
  have h1 := hseq q hq
  unfold pullback at h1
  have h2 := heq (finv q) (hp.2.1 q hq)
  unfold pullback at h2
  rw [hp.2.2.2 q hq] at h2
  rw [h2, h1]

theorem pullback_preserves_logical {n : Nat} {f finv : Nat → Nat}
    {HsameS HoppS HsameD HoppD : List (List Nat)}
    (hp : IsPerm n f finv)
    (hndO_S : ∀ r ∈ HoppS, r.Nodup) (hltO_S : ∀ r ∈ HoppS, ∀ q ∈ r, q < n)
    (hndO_D : ∀ r ∈ HoppD, r.Nodup) (hltO_D : ∀ r ∈ HoppD, ∀ q ∈ r, q < n)
    (hpresO : PreservesRows n f HoppS HoppD)
    (hpresS : PreservesRows n f HsameS HsameD)
    {v : Vec} (hL : IsLogical n HsameS HoppS v) :
    IsLogical n HsameD HoppD (pullback f v) :=
  ⟨pullback_inKer hp hndO_S hltO_S hndO_D hltO_D hpresO hL.1,
   fun hrs => hL.2 (inRowSpace_of_pullback_rows hp hpresS hrs)⟩

/-- ZX Duality: a bijective qubit swap `(f, finv)` mapping `HX ↔ HZ` transfers a lower bound
    from X-logicals (`IsLogical n HX HZ`) to Z-logicals (`IsLogical n HZ HX`). -/
theorem zx_duality_distance {n d : Nat} {f finv : Nat → Nat} {HX HZ : List (List Nat)}
    (hp : IsPerm n f finv)
    (hndX : ∀ r ∈ HX, r.Nodup) (hltX : ∀ r ∈ HX, ∀ q ∈ r, q < n)
    (hndZ : ∀ r ∈ HZ, r.Nodup) (hltZ : ∀ r ∈ HZ, ∀ q ∈ r, q < n)
    (hXtoZ : PreservesRows n f HX HZ)
    (hZtoX : PreservesRows n f HZ HX)
    (hdX : ∀ v : Vec, IsLogical n HX HZ v → d ≤ hammingWeight n v) :
    ∀ v : Vec, IsLogical n HZ HX v → d ≤ hammingWeight n v := by
  intro v hL
  have hL' : IsLogical n HX HZ (pullback f v) :=
    pullback_preserves_logical hp hndX hltX hndZ hltZ hXtoZ hZtoX hL
  have hwt := hammingWeight_pullback hp v
  have hge := hdX (pullback f v) hL'
  omega

-- Decidable checkers for PermData & Automorphism Generators
structure PermData where
  fwd : List Nat
  inv : List Nat

def PermData.f (p : PermData) (q : Nat) : Nat := p.fwd.getD q q
def PermData.finv (p : PermData) (q : Nat) : Nat := p.inv.getD q q

def checkRangeBool (n : Nat) (P : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => P k && checkRangeBool k P

theorem checkRangeBool_true (n : Nat) (P : Nat → Bool)
    (h : checkRangeBool n P = true) : ∀ q, q < n → P q = true := by
  induction n with
  | zero => intro q hq; omega
  | succ k ih =>
    simp only [checkRangeBool, Bool.and_eq_true] at h
    intro q hq
    by_cases hqk : q = k
    · subst hqk; exact h.1
    · exact ih h.2 q (by omega)

def isPermBool (n : Nat) (p : PermData) : Bool :=
  checkRangeBool n (fun q =>
    let fq := p.f q
    let iq := p.finv q
    Nat.blt fq n && Nat.blt iq n && Nat.beq (p.finv fq) q && Nat.beq (p.f iq) q)

theorem isPerm_of_bool (n : Nat) (p : PermData) (h : isPermBool n p = true) :
    IsPerm n p.f p.finv := by
  have hall := checkRangeBool_true n _ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq; have := hall q hq; simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this; exact this.1.1.1
  · intro q hq; have := hall q hq; simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this; exact this.1.1.2
  · intro q hq; have := hall q hq; simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this; exact this.1.2
  · intro q hq; have := hall q hq; simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this; exact this.2

def rowPreservedBy (p : PermData) (r r' : List Nat) : Bool :=
  Nat.beq r'.length r.length &&
  r.all (fun q => r'.contains (p.f q)) &&
  r'.all (fun q' => r.contains (p.finv q'))

def preservesRowsBool (p : PermData) (src dst : List (List Nat)) : Bool :=
  dst.all (fun r => src.any (fun r' => rowPreservedBy p r r'))

theorem preservesRows_of_bool {n : Nat} {p : PermData} {src dst : List (List Nat)}
    (hp : IsPerm n p.f p.finv)
    (h : preservesRowsBool p src dst = true) :
    PreservesRows n p.f src dst := by
  unfold preservesRowsBool at h
  intro r hr
  have h1 := List.all_eq_true.mp h r hr
  rcases List.any_eq_true.mp h1 with ⟨r', hr', hmatch⟩
  unfold rowPreservedBy at hmatch
  simp only [Bool.and_eq_true, Nat.beq_eq] at hmatch
  refine ⟨r', hr', hmatch.1.1, fun q hq => ?_⟩
  cases hc : r.contains q with
  | true =>
    have hmem : q ∈ r := List.contains_iff_mem.mp hc
    have := List.all_eq_true.mp hmatch.1.2 q hmem
    exact this.symm
  | false =>
    cases hc' : r'.contains (p.f q) with
    | false => rfl
    | true =>
      have hmem' : p.f q ∈ r' := List.contains_iff_mem.mp hc'
      have hback := List.all_eq_true.mp hmatch.2 (p.f q) hmem'
      rw [hp.2.2.1 q hq] at hback
      rw [hc] at hback
      cases hback

/-- Apply a word of generator indices (from `gens`) to a vector `v` by iterated pullback. -/
def applyWordVec (gens : List PermData) (word : List Nat) (v : Vec) : Vec :=
  match word with
  | [] => v
  | g :: gs =>
    match gens[g]? with
    | none => applyWordVec gens gs v
    | some p => pullback p.f (applyWordVec gens gs v)

def applyWordIdx (gens : List PermData) (word : List Nat) (q : Nat) : Nat :=
  match word with
  | [] => q
  | g :: gs =>
    match gens[g]? with
    | none => applyWordIdx gens gs q
    | some p => applyWordIdx gens gs (p.f q)

theorem applyWordVec_eval (gens : List PermData) (word : List Nat) (v : Vec) (q : Nat) :
    applyWordVec gens word v q = v (applyWordIdx gens word q) := by
  induction word generalizing q with
  | nil => rfl
  | cons g gs ih =>
    simp only [applyWordVec, applyWordIdx]
    cases hg : gens[g]? with
    | none => exact ih q
    | some p =>
      unfold pullback
      exact ih (p.f q)

theorem applyWordVec_preserves {n : Nat} {HX HZ : List (List Nat)} {gens : List PermData}
    (hndX : ∀ r ∈ HX, r.Nodup) (hltX : ∀ r ∈ HX, ∀ q ∈ r, q < n)
    (hndZ : ∀ r ∈ HZ, r.Nodup) (hltZ : ∀ r ∈ HZ, ∀ q ∈ r, q < n)
    (hgens : ∀ p ∈ gens, IsPerm n p.f p.finv ∧ PreservesRows n p.f HX HX ∧ PreservesRows n p.f HZ HZ)
    (word : List Nat) {v : Vec}
    (hL : IsLogical n HX HZ v) (hsm : StabMin HX v) :
    IsLogical n HX HZ (applyWordVec gens word v) ∧
    StabMin HX (applyWordVec gens word v) ∧
    hammingWeight n (applyWordVec gens word v) = hammingWeight n v := by
  induction word with
  | nil => exact ⟨hL, hsm, rfl⟩
  | cons g gs ih =>
    simp only [applyWordVec]
    cases hg : gens[g]? with
    | none => exact ih
    | some p =>
      have hmem : p ∈ gens := List.mem_of_getElem? hg
      rcases hgens p hmem with ⟨hp, hpx, hpz⟩
      rcases ih with ⟨hL', hsm', hwt'⟩
      refine ⟨pullback_preserves_logical hp hndZ hltZ hndZ hltZ hpz hpx hL',
              pullback_stabMin hp hndX hltX hndX hltX hpx hsm', ?_⟩
      rw [hammingWeight_pullback hp, hwt']

/-- Transitive automorphism anchor reduction: if `gens` are automorphisms of `(HX, HZ)` and
    for every `q < n` there is a word sending `0 ↦ q`, then any stabilizer-minimal logical `v`
    yields one with `u 0 = true` of the exact same weight. -/
theorem transitive_anchor_reduction {n : Nat} {HX HZ : List (List Nat)}
    {gens : List PermData} {words : List (List Nat)}
    (hndX : ∀ r ∈ HX, r.Nodup) (hltX : ∀ r ∈ HX, ∀ q ∈ r, q < n)
    (hndZ : ∀ r ∈ HZ, r.Nodup) (hltZ : ∀ r ∈ HZ, ∀ q ∈ r, q < n)
    (hgens : ∀ p ∈ gens, IsPerm n p.f p.finv ∧ PreservesRows n p.f HX HX ∧ PreservesRows n p.f HZ HZ)
    (htrans : ∀ q, q < n → applyWordIdx gens (words.getD q []) 0 = q)
    {v : Vec} (hL : IsLogical n HX HZ v) (hsm : StabMin HX v) :
    ∃ u : Vec, IsLogical n HX HZ u ∧ StabMin HX u ∧ hammingWeight n u = hammingWeight n v ∧ u 0 = true := by
  rcases logical_nonzero hL with ⟨q, hq, hvq⟩
  let w := words.getD q []
  let u := applyWordVec gens w v
  rcases applyWordVec_preserves hndX hltX hndZ hltZ hgens w hL hsm with ⟨huL, husm, huwt⟩
  refine ⟨u, huL, husm, huwt, ?_⟩
  unfold u
  rw [applyWordVec_eval, htrans q hq, hvq]

-- ============================================================================
-- 6. EXACT GF(2) RANK CERTIFICATE VIA RREF BASIS WITNESS
-- ============================================================================

def HasExactRank (n : Nat) (H : List (List Nat)) (r : Nat) : Prop :=
  ∃ B : List (List Nat),
    B.length = r ∧
    (∀ v : Vec, InRowSpace n H v ↔
      ∃ c : List Bool, c.length = r ∧ ∀ q, q < n → v q = xorComb B c q) ∧
    (∀ c1 c2 : List Bool, c1.length = r → c2.length = r →
      (∀ q, q < n → xorComb B c1 q = xorComb B c2 q) → c1 = c2)

theorem xorComb_inRowSpace {n : Nat} {H : List (List Nat)} {B : List (List Nat)}
    (hB : ∀ b ∈ B, InRowSpace n H (rowVec b)) :
    ∀ c : List Bool, c.length = B.length → InRowSpace n H (xorComb B c) := by
  induction B with
  | nil =>
    intro c hc
    cases c with
    | nil =>
      rcases inRowSpace_zero n H with ⟨zcs, hzlen, hz⟩
      refine ⟨zcs, hzlen, fun q hq => ?_⟩
      exact hz q hq
    | cons _ _ => simp at hc
  | cons b bs ih =>
    intro c hc
    cases c with
    | nil => simp at hc
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hc
      have htail := ih (fun x hx => hB x (by simp [hx])) as hc
      cases a with
      | false =>
        rcases htail with ⟨cs, hcl, hceq⟩
        refine ⟨cs, hcl, fun q hq => ?_⟩
        unfold xorComb at hceq ⊢
        simp only [List.zip_cons_cons, List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
        exact hceq q hq
      | true =>
        have hcomb := inRowSpace_xor (hB b (by simp)) htail
        rcases hcomb with ⟨cs, hcl, hceq⟩
        refine ⟨cs, hcl, fun q hq => ?_⟩
        have h1 := hceq q hq
        unfold xorVec rowVec xorComb at h1
        unfold xorComb
        simp only [List.zip_cons_cons, List.foldl_cons, ↓reduceIte, Bool.false_xor]
        rw [xorComb_foldl_xor (bs.zip as) q]
        exact h1

def isRrefBasisBool (n : Nat) (B : List (List Nat)) (pivs : List Nat) : Bool :=
  Nat.beq B.length pivs.length &&
  (pivs.all (fun p => Nat.blt p n)) &&
  checkRangeBool B.length (fun i =>
    checkRangeBool pivs.length (fun j =>
      ((B.getD i []).contains (pivs.getD j 0)) == Nat.beq i j))

theorem xorComb_at_pivot (B : List (List Nat)) (pivs : List Nat) (c : List Bool)
    (hlenB : B.length = pivs.length) (hlenc : c.length = B.length)
    (hrref : ∀ i j, i < B.length → j < pivs.length →
      (B.getD i []).contains (pivs.getD j 0) = decide (i = j)) :
    ∀ j, j < pivs.length → xorComb B c (pivs.getD j 0) = c.getD j false := by
  -- Prove by induction on B, generalizing pivs/c/j via an index-shifted helper
  have haux : ∀ (bs : List (List Nat)) (cs : List Bool) (p : Nat) (k : Nat),
      cs.length = bs.length →
      (∀ i, i < bs.length → (bs.getD i []).contains p = decide (i = k)) →
      xorComb bs cs p = if k < bs.length then cs.getD k false else false := by
    intro bs
    induction bs with
    | nil =>
      intro cs p k hcs _
      cases cs with
      | nil => simp [xorComb]
      | cons _ _ => simp at hcs
    | cons b bs ih =>
      intro cs p k hcs hhit
      cases cs with
      | nil => simp at hcs
      | cons a as =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hcs
        unfold xorComb
        simp only [List.zip_cons_cons, List.foldl_cons]
        have h0 := hhit 0 (by simp)
        simp only [List.getD_cons_zero] at h0
        cases k with
        | zero =>
          simp only [decide_true] at h0
          have hall0 : ∀ i, i < bs.length → (bs.getD i []).contains p = false := by
            intro i hi
            have := hhit (i + 1) (by simp; omega)
            simp only [List.getD_cons_succ] at this
            simpa using this
          have htail0 : (bs.zip as).foldl (fun acc x => if x.2 then xor acc (x.1.contains p) else acc) false = false := by
            have h1 := ih as p bs.length hcs (fun i hi => by
              have hne : i ≠ bs.length := by omega
              rw [hall0 i hi]; simp [hne])
            unfold xorComb at h1
            have hnl : ¬(bs.length < bs.length) := by omega
            simp only [hnl, ↓reduceIte] at h1
            exact h1
          cases a with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.zero_lt_succ, List.getD_cons_zero]
            exact htail0
          | true =>
            simp only [↓reduceIte, h0, Bool.false_xor, List.length_cons, Nat.zero_lt_succ, List.getD_cons_zero]
            rw [xorComb_foldl_xor (bs.zip as) p, htail0]; rfl
        | succ k' =>
          have hne0 : (0 : Nat) ≠ k' + 1 := by omega
          simp only [hne0, decide_false] at h0
          have htail := ih as p k' hcs (fun i hi => by
            have := hhit (i + 1) (by simp; omega)
            simp only [List.getD_cons_succ] at this
            have heq : (i + 1 = k' + 1) ↔ (i = k') := by omega
            simpa [heq] using this)
          unfold xorComb at htail
          cases a with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_lt_add_iff_right, List.getD_cons_succ]
            exact htail
          | true =>
            simp only [↓reduceIte, h0, Bool.false_xor, List.length_cons, Nat.add_lt_add_iff_right, List.getD_cons_succ]
            exact htail
  intro j hj
  have h1 := haux B c (pivs.getD j 0) j hlenc (fun i hi => hrref i j hi hj)
  have hjB : j < B.length := by omega
  simpa [hjB] using h1

theorem list_eq_of_getD {α : Type} (d : α) (l1 l2 : List α)
    (hlen : l1.length = l2.length) (h : ∀ i, i < l1.length → l1.getD i d = l2.getD i d) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp at hlen ⊢
  | cons a as ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 := h 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      subst h0
      congr 1
      apply ih bs hlen
      intro i hi
      have := h (i + 1) (by simp; omega)
      simpa using this

def rowMask : List Nat → Nat
  | [] => 0
  | q :: qs => Nat.lor (Nat.shiftLeft 1 q) (rowMask qs)

def xorCombMask : List (List Nat) → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | r :: rs, c :: cs => if c then Nat.xor (rowMask r) (xorCombMask rs cs) else xorCombMask rs cs

theorem rowMask_testBit (r : List Nat) (q : Nat) : (rowMask r).testBit q = r.contains q := by
  induction r with
  | nil => exact testBit_zero q
  | cons a as ih =>
    simp only [rowMask, List.contains_cons]
    have hor : ((Nat.shiftLeft 1 a).lor (rowMask as)).testBit q =
        ((Nat.shiftLeft 1 a).testBit q || (rowMask as).testBit q) := Nat.testBit_or _ _ q
    rw [hor]
    have h1 : (Nat.shiftLeft 1 a).testBit q = decide (a = q) := by
      have h : Nat.shiftLeft 1 a = 1 <<< a := rfl
      rw [h, Nat.testBit_shiftLeft]
      by_cases haq : a = q
      · subst haq; simp
      · by_cases hlt : q < a
        · have : ¬(a ≤ q) := by omega
          simp [this, haq]
        · have hge : a ≤ q := by omega
          have hpos : q - a ≥ 1 := by omega
          have htb : (1 : Nat).testBit (q - a) = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hpow : 2 ^ (q - a) ≥ 2 := by
              have := Nat.pow_le_pow_right (by omega : 0 < 2) hpos
              omega
            have hdiv : 1 / 2 ^ (q - a) = 0 := Nat.div_eq_of_lt (by omega)
            simp [hdiv]
          simp [hge, htb, haq]
    rw [h1, ih]
    by_cases haq : a = q
    · subst haq; simp
    · have hne : (q == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm haq)
      simp [haq, hne]

theorem xorCombMask_testBit (rows : List (List Nat)) (cs : List Bool) (q : Nat)
    (hlen : cs.length = rows.length) :
    (xorCombMask rows cs).testBit q = xorComb rows cs q := by
  induction rows generalizing cs with
  | nil => cases cs <;> simp [xorCombMask, xorComb] at hlen ⊢
  | cons r rs ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      unfold xorCombMask xorComb
      simp only [List.zip_cons_cons, List.foldl_cons]
      have htail := ih cs' hlen
      unfold xorComb at htail
      cases c with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact htail
      | true =>
        simp only [↓reduceIte, Bool.false_xor]
        have hxor : ((rowMask r).xor (xorCombMask rs cs')).testBit q =
            xor ((rowMask r).testBit q) ((xorCombMask rs cs').testBit q) := Nat.testBit_xor _ _ q
        rw [hxor, rowMask_testBit, htail, xorComb_foldl_xor (rs.zip cs') q (r.contains q)]

def rrefWitnessOk (n r : Nat) (H B : List (List Nat)) (pivs : List Nat)
    (coeffsB : List (List Bool)) : Bool :=
  Nat.beq B.length r &&
  Nat.beq pivs.length r &&
  Nat.beq coeffsB.length r &&
  isRrefBasisBool n B pivs &&
  -- Every basis row B[i] has exact bitmask equal to xorCombMask H coeffsB[i]
  checkRangeBool r (fun i =>
    let ci := coeffsB.getD i []
    Nat.beq ci.length H.length &&
    Nat.beq (rowMask (B.getD i [])) (xorCombMask H ci)) &&
  -- Every row h ∈ H has exact bitmask equal to xorCombMask B (pivs.map h.contains)
  H.all (fun h =>
    let ch := pivs.map (fun p => h.contains p)
    Nat.beq (rowMask h) (xorCombMask B ch))

theorem hasExactRank_of_rref {n r : Nat} {H B : List (List Nat)} {pivs : List Nat}
    {coeffsB : List (List Bool)}
    (hok : rrefWitnessOk n r H B pivs coeffsB = true) :
    HasExactRank n H r := by
  unfold rrefWitnessOk at hok
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hBr, hpr⟩, hcr⟩, hrrefB⟩, hBinH⟩, hHinB⟩
  unfold isRrefBasisBool at hrrefB
  simp only [Bool.and_eq_true, Nat.beq_eq] at hrrefB
  rcases hrrefB with ⟨⟨_, hpivlt⟩, hpivmat⟩
  have hB_in_H : ∀ b ∈ B, InRowSpace n H (rowVec b) := by
    intro b hb
    rcases List.getElem_of_mem hb with ⟨i, hi, rfl⟩
    have hi' : i < r := by omega
    have hci := checkRangeBool_true r _ hBinH i hi'
    simp only [Bool.and_eq_true, Nat.beq_eq] at hci
    refine ⟨coeffsB.getD i [], hci.1, fun q _ => ?_⟩
    have htb := congrArg (fun x => x.testBit q) hci.2
    rw [rowMask_testBit, xorCombMask_testBit H (coeffsB.getD i []) q hci.1] at htb
    unfold rowVec
    have hget : B.getD i [] = B[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [← hget]; exact htb
  have hH_in_B : ∀ h ∈ H, InRowSpace n B (rowVec h) := by
    intro h hh
    have h1 := List.all_eq_true.mp hHinB h hh
    simp only [Nat.beq_eq] at h1
    have hchlen : (pivs.map (fun p => h.contains p)).length = B.length := by simp [hBr, hpr]
    refine ⟨pivs.map (fun p => h.contains p), hchlen, fun q _ => ?_⟩
    have htb := congrArg (fun x => x.testBit q) h1
    rw [rowMask_testBit, xorCombMask_testBit B _ q hchlen] at htb
    exact htb
  have hrref_prop : ∀ i j, i < B.length → j < pivs.length →
      (B.getD i []).contains (pivs.getD j 0) = decide (i = j) := by
    intro i j hi hj
    have h1 := checkRangeBool_true B.length _ hpivmat i hi
    have h2 := checkRangeBool_true pivs.length _ h1 j hj
    simp only [beq_iff_eq] at h2
    by_cases hij : i = j
    · subst hij; rw [Nat.beq_refl i] at h2; simp only [decide_true]; exact h2
    · have hb : Nat.beq i j = false := nat_beq_false hij
      rw [hb] at h2; simp only [hij, decide_false]; exact h2
  refine ⟨B, hBr, ?_, ?_⟩
  · intro v
    constructor
    · intro ⟨cs, hcs, hveq⟩
      have hcombB := xorComb_inRowSpace hH_in_B cs hcs
      rcases hcombB with ⟨cb, hcbl, hcbeq⟩
      refine ⟨cb, by omega, fun q hq => ?_⟩
      rw [hveq q hq, hcbeq q hq]
    · intro ⟨cb, hcbl, hveq⟩
      have hcombH := xorComb_inRowSpace hB_in_H cb (by omega)
      rcases hcombH with ⟨ch, hchl, hcheq⟩
      refine ⟨ch, hchl, fun q hq => ?_⟩
      rw [hveq q hq, hcheq q hq]
  · intro c1 c2 hc1 hc2 heq
    apply list_eq_of_getD false c1 c2 (by omega)
    intro j hj
    have hj' : j < pivs.length := by omega
    have hpj_mem : pivs.getD j 0 ∈ pivs := by
      have : pivs.getD j 0 = pivs[j] := by simp [List.getD_eq_getElem?_getD, hj']
      rw [this]; exact List.getElem_mem hj'
    have hpj_lt : pivs.getD j 0 < n := by
      have := List.all_eq_true.mp hpivlt (pivs.getD j 0) hpj_mem
      simpa [Nat.blt_eq] using this
    have h1 := xorComb_at_pivot B pivs c1 (by omega) (by omega) hrref_prop j hj'
    have h2 := xorComb_at_pivot B pivs c2 (by omega) (by omega) hrref_prop j hj'
    have h3 := heq (pivs.getD j 0) hpj_lt
    rw [h1, h2] at h3
    exact h3

-- ============================================================================
-- 7. PURE-KERNEL GMP-BITMASK B&B REFUTATION VERIFIER (replayLoop & SOUNDNESS)
-- ============================================================================

def mask256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mask128 : Nat := 0xffffffffffffffffffffffffffffffff
def mask54  : Nat := 0x3fffffffffffff

def testBitFast (x i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight x i) 1) 1
def getTable (tbl msk stride idx : Nat) : Nat := Nat.land (Nat.shiftRight tbl (idx * stride)) msk

def hasMoreThanBits : Nat → Nat → Bool
  | 0, x => !Nat.beq x 0
  | k + 1, x => if Nat.beq x 0 then false else hasMoreThanBits k (Nat.land x (x - 1))

def isSingleBit (x : Nat) : Bool := (!Nat.beq x 0) && Nat.beq (Nat.land x (x - 1)) 0

inductive Res where
  | fail : Res
  | ok : Nat → Nat → List Nat → Res

def Res.isOk : Res → Bool
  | .ok _ _ _ => true
  | .fail => false

def checkPack (mZ cmtZ free odd : Nat) : Nat → Nat → Nat → Nat → List Nat → Res
  | 0, _, w, l, rs => .ok w l rs
  | k + 1, used, w, l, rs =>
    match l with
    | l' + 1 =>
      let c := Nat.land w 255
      if Nat.blt c mZ && testBitFast odd c then
        let fc := Nat.land (getTable cmtZ mask256 256 c) free
        if Nat.beq (Nat.land used fc) 0 then
          checkPack mZ cmtZ free odd k (Nat.lor used fc) (Nat.shiftRight w 8) l' rs
        else .fail
      else .fail
    | 0 =>
      match rs with
      | [] => .fail
      | nw :: nrs =>
        let c := Nat.land nw 255
        if Nat.blt c mZ && testBitFast odd c then
          let fc := Nat.land (getTable cmtZ mask256 256 c) free
          if Nat.beq (Nat.land used fc) 0 then
            checkPack mZ cmtZ free odd k (Nat.lor used fc) (Nat.shiftRight nw 8) 7 nrs
          else .fail
        else .fail

def replayLoop (mZ mX maxCol cmtZ cctZ qmtZ cmtX : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Res
  | 0, _, _, _, _, _, _, _, _, _ => .fail
  | fuel + 1, 0, _, S, free, odd, rem, w, l, rs =>
    match l with
    | l' + 1 =>
      let op := Nat.land w 255
      let w1 := Nat.shiftRight w 8
      if Nat.blt op mZ then
        if testBitFast odd op then
          replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 7 (getTable cctZ mask54 54 op) S free odd rem w1 l' rs
        else .fail
      else if Nat.ble 241 op && Nat.ble op 250 then
        let k := op - 240
        if Nat.blt rem k then checkPack mZ cmtZ free odd k 0 w1 l' rs else .fail
      else if Nat.beq op 251 then
        if hasMoreThanBits (maxCol * rem) odd then .ok w1 l' rs else .fail
      else if Nat.beq op 253 then
        match l' with
        | l'' + 1 =>
          let h := Nat.land w1 255
          if Nat.blt h mX && hasMoreThanBits 2 (Nat.land S (getTable cmtX mask256 256 h)) then
            let hm := getTable cmtX mask256 256 h
            replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 S (Nat.xor free (Nat.land free hm)) odd rem (Nat.shiftRight w1 8) l'' rs
          else .fail
        | 0 => match rs with
          | [] => .fail
          | nw :: nrs =>
            let h := Nat.land nw 255
            if Nat.blt h mX && hasMoreThanBits 2 (Nat.land S (getTable cmtX mask256 256 h)) then
              let hm := getTable cmtX mask256 256 h
              replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 S (Nat.xor free (Nat.land free hm)) odd rem (Nat.shiftRight nw 8) 7 nrs
            else .fail
      else if Nat.beq op 252 then
        match l' with
        | l'' + 1 =>
          let c := Nat.land w1 255
          if Nat.blt c mZ && !testBitFast odd c then
            let fc := Nat.land (getTable cmtZ mask256 256 c) free
            if isSingleBit fc then
              replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 S (Nat.xor free fc) odd rem (Nat.shiftRight w1 8) l'' rs
            else .fail
          else .fail
        | 0 => match rs with
          | [] => .fail
          | nw :: nrs =>
            let c := Nat.land nw 255
            if Nat.blt c mZ && !testBitFast odd c then
              let fc := Nat.land (getTable cmtZ mask256 256 c) free
              if isSingleBit fc then
                replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 S (Nat.xor free fc) odd rem (Nat.shiftRight nw 8) 7 nrs
              else .fail
            else .fail
      else if Nat.beq op 254 then
        match l' with
        | l'' + 1 =>
          let h := Nat.land w1 255
          if Nat.blt h mX && hasMoreThanBits 3 (Nat.land S (getTable cmtX mask256 256 h)) then
            .ok (Nat.shiftRight w1 8) l'' rs
          else .fail
        | 0 => match rs with
          | [] => .fail
          | nw :: nrs =>
            let h := Nat.land nw 255
            if Nat.blt h mX && hasMoreThanBits 3 (Nat.land S (getTable cmtX mask256 256 h)) then
              .ok (Nat.shiftRight nw 8) 7 nrs
            else .fail
      else .fail
    | 0 =>
      match rs with
      | [] => .fail
      | nw :: nrs =>
        let op := Nat.land nw 255
        let w1 := Nat.shiftRight nw 8
        if Nat.blt op mZ then
          if testBitFast odd op then
            replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 7 (getTable cctZ mask54 54 op) S free odd rem w1 7 nrs
          else .fail
        else if Nat.ble 241 op && Nat.ble op 250 then
          let k := op - 240
          if Nat.blt rem k then checkPack mZ cmtZ free odd k 0 w1 7 nrs else .fail
        else if Nat.beq op 251 then
          if hasMoreThanBits (maxCol * rem) odd then .ok w1 7 nrs else .fail
        else if Nat.beq op 253 then
          let h := Nat.land w1 255
          if Nat.blt h mX && hasMoreThanBits 2 (Nat.land S (getTable cmtX mask256 256 h)) then
            let hm := getTable cmtX mask256 256 h
            replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 S (Nat.xor free (Nat.land free hm)) odd rem (Nat.shiftRight w1 8) 6 nrs
          else .fail
        else if Nat.beq op 252 then
          let c := Nat.land w1 255
          if Nat.blt c mZ && !testBitFast odd c then
            let fc := Nat.land (getTable cmtZ mask256 256 c) free
            if isSingleBit fc then
              replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 S (Nat.xor free fc) odd rem (Nat.shiftRight w1 8) 6 nrs
            else .fail
          else .fail
        else if Nat.beq op 254 then
          let h := Nat.land w1 255
          if Nat.blt h mX && hasMoreThanBits 3 (Nat.land S (getTable cmtX mask256 256 h)) then
            .ok (Nat.shiftRight w1 8) 6 nrs
          else .fail
        else .fail
  | fuel + 1, cols + 1, packed, S, free, odd, rem, w, l, rs =>
    let code := Nat.land packed 511
    if Nat.beq code 0 then .ok w l rs
    else
      let q := code - 1
      let rest := Nat.shiftRight packed 9
      if testBitFast free q then
        let bitq := Nat.shiftLeft 1 q
        let free' := Nat.xor free bitq
        if Nat.beq rem 0 then
          replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel cols rest S free' odd rem w l rs
        else
          match replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 (Nat.lor S bitq) free' (Nat.xor odd (getTable qmtZ mask128 128 q)) (rem - 1) w l rs with
          | .fail => .fail
          | .ok w' l' rs' => replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel cols rest S free' odd rem w' l' rs'
      else
        replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel cols rest S free odd rem w l rs

-- ============================================================================
-- 8. BITWISE & WEIGHT LEMMAS FOR replayLoop SOUNDNESS
-- ============================================================================

theorem testBitFast_eq (x i : Nat) : testBitFast x i = x.testBit i := by
  unfold testBitFast
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hsh : Nat.shiftRight x i = x / 2 ^ i := Nat.shiftRight_eq_div_pow x i
  have hand : Nat.land (x / 2 ^ i) 1 = (x / 2 ^ i) % 2 := Nat.and_one_is_mod (x / 2 ^ i)
  rw [hsh, hand]
  cases h : (x / 2 ^ i) % 2 with
  | zero => rfl
  | succ k =>
    have : k = 0 := by omega
    subst this; rfl

theorem nat_land_testBit (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem nat_lor_testBit (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem nat_xor_testBit (x y i : Nat) : (Nat.xor x y).testBit i = xor (x.testBit i) (y.testBit i) :=
  Nat.testBit_xor x y i

theorem nat_shiftLeft_one_testBit (q i : Nat) : (Nat.shiftLeft 1 q).testBit i = decide (q = i) := by
  have h : Nat.shiftLeft 1 q = 1 <<< q := rfl
  rw [h, Nat.testBit_shiftLeft]
  by_cases hqi : q = i
  · subst hqi; simp
  · by_cases hlt : i < q
    · have : ¬(q ≤ i) := by omega
      simp [this, hqi]
    · have hge : q ≤ i := by omega
      have hpos : i - q ≥ 1 := by omega
      have htb : (1 : Nat).testBit (i - q) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ (i - q) ≥ 2 := by
          have : 2 ^ 1 ≤ 2 ^ (i - q) := Nat.pow_le_pow_right (by omega) hpos
          omega
        have hdiv : 1 / 2 ^ (i - q) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      simp [hge, htb, hqi]

theorem hammingWeight_le_of_imp (n : Nat) (u v : Vec)
    (h : ∀ q, q < n → u q = true → v q = true) :
    hammingWeight n u ≤ hammingWeight n v := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have ih' := ih (fun q hq => h q (by omega))
    simp only [hammingWeight]
    cases hu : u k with
    | false => cases v k <;> simp only [boolNat] <;> omega
    | true =>
      have hv := h k (by omega) hu
      rw [hv]; simp only [boolNat]; omega

theorem hammingWeight_lt_of_imp_strict (n : Nat) (u v : Vec)
    (h : ∀ q, q < n → u q = true → v q = true)
    (a : Nat) (ha : a < n) (hua : u a = false) (hva : v a = true) :
    hammingWeight n u + 1 ≤ hammingWeight n v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [hammingWeight]
    by_cases hka : k = a
    · subst hka
      have hle := hammingWeight_le_of_imp k u v (fun q hq => h q (by omega))
      rw [hua, hva]; simp only [boolNat]; omega
    · have ih' := ih (fun q hq => h q (by omega)) (by omega)
      cases hu : u k with
      | false => cases v k <;> simp only [boolNat] <;> omega
      | true =>
        have hv := h k (by omega) hu
        rw [hv]; simp only [boolNat]; omega

/-- `Nat.land x (x - 1)` for `x > 0` clears the lowest set bit of `x`, strictly reducing `hammingWeight`. -/
theorem clear_lsb_lt_hammingWeight (x : Nat) (hx : x ≠ 0) :
    ∀ m, (∀ i, m ≤ i → x.testBit i = false) →
    (∀ i, m ≤ i → (Nat.land x (x - 1)).testBit i = false) ∧
    hammingWeight m (fun i => (Nat.land x (x - 1)).testBit i) + 1 ≤ hammingWeight m (fun i => x.testBit i) := by
  -- Find the least i with x.testBit i = true
  have hex : ∃ i, x.testBit i = true := by
    by_cases h : ∃ i, x.testBit i = true
    · exact h
    · exfalso; apply hx
      apply Nat.eq_of_testBit_eq
      intro i
      rw [testBit_zero]
      cases ht : x.testBit i with
      | false => rfl
      | true => exact absurd ⟨i, ht⟩ h
  -- Prove there is a smallest bit `b` with `x.testBit b = true`
  have hmin : ∃ b, x.testBit b = true ∧ ∀ j, j < b → x.testBit j = false := by
    have haux : ∀ k, x.testBit k = true → ∃ b, x.testBit b = true ∧ ∀ j, j < b → x.testBit j = false := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        by_cases hlt : ∃ j, j < k ∧ x.testBit j = true
        · rcases hlt with ⟨j, hjk, hj⟩
          exact ih j hjk hj
        · refine ⟨k, hk, fun j hjk => ?_⟩
          cases ht : x.testBit j with
          | false => rfl
          | true => exact absurd ⟨j, hjk, ht⟩ hlt
    rcases hex with ⟨k, hk⟩
    exact haux k hk
  rcases hmin with ⟨b, hxb, hbelow⟩
  -- For x with lowest set bit b: (x - 1).testBit b = false, so (x &&& (x - 1)).testBit b = false!
  have hx_div : x = (x / 2 ^ b) * 2 ^ b := by
    have hmod : x % 2 ^ b = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_zero, Nat.testBit_mod_two_pow]
      by_cases hjb : j < b
      · simp [hjb, hbelow j hjb]
      · simp [hjb]
    have hda := Nat.div_add_mod x (2 ^ b)
    rw [hmod, Nat.add_zero, Nat.mul_comm] at hda
    exact hda.symm
  have hq_odd : (x / 2 ^ b) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hxb
    simpa using hxb
  have hxm1_b : (x - 1).testBit b = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ b ≥ 1 := Nat.one_le_two_pow
    have hqpos : x / 2 ^ b ≥ 1 := by
      cases hq0 : x / 2 ^ b with
      | zero => rw [hq0] at hq_odd; simp at hq_odd
      | succ _ => omega
    have hdiv : (x - 1) / 2 ^ b = x / 2 ^ b - 1 := by
      have hmul : (x / 2 ^ b - 1) * 2 ^ b + 2 ^ b = x := by
        have h1 : (x / 2 ^ b - 1 + 1) * 2 ^ b = (x / 2 ^ b - 1) * 2 ^ b + 2 ^ b := Nat.succ_mul _ _
        have h2 : x / 2 ^ b - 1 + 1 = x / 2 ^ b := by omega
        rw [h2] at h1
        rw [← h1, ← hx_div]
      have hx1 : x - 1 = (x / 2 ^ b - 1) * 2 ^ b + (2 ^ b - 1) := by omega
      rw [hx1, Nat.mul_comm]
      have h1 := Nat.mul_add_div (by omega : 0 < 2 ^ b) (x / 2 ^ b - 1) (2 ^ b - 1)
      have h2 : (2 ^ b - 1) / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      omega
    rw [hdiv]
    have : (x / 2 ^ b - 1) % 2 = 0 := by omega
    simp [this]
  intro m hm
  have hbm : b < m := by
    by_cases hlt : b < m
    · exact hlt
    · have := hm b (by omega)
      rw [this] at hxb; cases hxb
  constructor
  · intro i hi
    rw [nat_land_testBit, hm i hi]; rfl
  · apply hammingWeight_lt_of_imp_strict m _ _
    · intro i _ hi
      rw [nat_land_testBit] at hi
      simp only [Bool.and_eq_true] at hi
      exact hi.1
    · exact hbm
    · rw [nat_land_testBit, hxm1_b]; simp
    · exact hxb

theorem hasMoreThanBits_gt_hammingWeight :
    ∀ k x m, hasMoreThanBits k x = true →
    (∀ i, m ≤ i → x.testBit i = false) →
    k < hammingWeight m (fun i => x.testBit i) := by
  intro k
  induction k with
  | zero =>
    intro x m hx hm
    unfold hasMoreThanBits at hx
    have hne : x ≠ 0 := by
      intro h0; subst h0; simp at hx
    rcases clear_lsb_lt_hammingWeight x hne m hm with ⟨_, hlt⟩
    omega
  | succ k ih =>
    intro x m hx hm
    unfold hasMoreThanBits at hx
    by_cases hx0 : x = 0
    · subst hx0; simp at hx
    · have hne_b : Nat.beq x 0 = false := nat_beq_false hx0
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte] at hx
      rcases clear_lsb_lt_hammingWeight x hx0 m hm with ⟨hm', hlt⟩
      have ih' := ih (Nat.land x (x - 1)) m hx hm'
      omega

theorem isSingleBit_hammingWeight_eq_one (x m : Nat)
    (hs : isSingleBit x = true)
    (hm : ∀ i, m ≤ i → x.testBit i = false) :
    hammingWeight m (fun i => x.testBit i) = 1 := by
  unfold isSingleBit at hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hs
  have hxne : x ≠ 0 := by
    intro h0; subst h0; simp at hs
  -- Since x &&& (x - 1) = 0, x is a single bit! Show hammingWeight ≤ 1 and ≥ 1.
  rcases clear_lsb_lt_hammingWeight x hxne m hm with ⟨_, hge1⟩
  -- Wait: we also need hammingWeight ≤ 1! Prove directly: for any i with x.testBit i = true,
  -- if there were two bits i1 < i2 set in x, then (x - 1).testBit i2 = true, contradicting x &&& (x-1) = 0!
  have huniq : ∀ i1 i2, i1 < i2 → x.testBit i1 = true → x.testBit i2 = true → False := by
    intro i1 i2 hlt h1 h2
    have hpow1 : 2 ^ i1 < 2 ^ i2 := Nat.pow_lt_pow_right (by omega) hlt
    have hrem_pos : x % 2 ^ i2 ≠ 0 := by
      intro h0
      have := congrArg (fun z => z.testBit i1) h0
      rw [Nat.testBit_mod_two_pow, testBit_zero] at this
      simp [hlt, h1] at this
    -- Since x % 2^i2 > 0, (x - 1) / 2^i2 = x / 2^i2!
    have hdiv_eq : (x - 1) / 2 ^ i2 = x / 2 ^ i2 := by
      have hda := Nat.div_add_mod x (2 ^ i2)
      have hmlt : x % 2 ^ i2 < 2 ^ i2 := Nat.mod_lt x (Nat.two_pow_pos i2)
      have hx1 : x - 1 = 2 ^ i2 * (x / 2 ^ i2) + (x % 2 ^ i2 - 1) := by omega
      rw [hx1]
      have hstep := Nat.mul_add_div (Nat.two_pow_pos i2) (x / 2 ^ i2) (x % 2 ^ i2 - 1)
      have hsmall : (x % 2 ^ i2 - 1) / 2 ^ i2 = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have hxm1_2 : (x - 1).testBit i2 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
      rw [Nat.testBit_eq_decide_div_mod_eq] at h2
      exact h2
    have hzero := congrArg (fun z => z.testBit i2) hs.2
    rw [nat_land_testBit, h2, hxm1_2, testBit_zero] at hzero
    cases hzero
  have hle1 : ∀ k, (∀ i1 i2, i1 < i2 → i2 < k → x.testBit i1 = true → x.testBit i2 = true → False) →
      hammingWeight k (fun i => x.testBit i) ≤ 1 := by
    intro k
    induction k with
    | zero => intro _; simp [hammingWeight]
    | succ k' ih =>
      intro hu
      simp only [hammingWeight]
      cases hk : x.testBit k' with
      | false =>
        simp only [boolNat, Nat.add_zero]
        exact ih (fun i1 i2 h12 h2k => hu i1 i2 h12 (by omega))
      | true =>
        have hallf : ∀ j, j < k' → x.testBit j = false := by
          intro j hj
          cases hxj : x.testBit j with
          | false => rfl
          | true => exact absurd (hu j k' hj (by omega) hxj hk) (by decide)
        rw [hammingWeight_all_false k' (fun i => x.testBit i) hallf]
        simp only [boolNat]; omega
  have h1 := hle1 m (fun i1 i2 h12 _ => huniq i1 i2 h12)
  omega

-- ============================================================================
-- 9. TABLES INVARIANT & replayLoop_sound
-- ============================================================================

def TablesMatch (n mZ mX maxCol : Nat) (HX HZ : List (List Nat))
    (cmtZ cctZ qmtZ cmtX : Nat) : Prop :=
  HZ.length = mZ ∧
  HX.length = mX ∧
  (∀ r ∈ HZ, r.Nodup ∧ ∀ q ∈ r, q < n) ∧
  (∀ h ∈ HX, h.Nodup ∧ h.length ≤ 6 ∧ ∀ q ∈ h, q < n) ∧
  (∀ c, c < mZ →
    (∀ q, (getTable cmtZ mask256 256 c).testBit q = (HZ.getD c []).contains q) ∧
    (∀ q, (HZ.getD c []).contains q = true →
      ∃ i, i < 6 ∧ Nat.land (Nat.shiftRight (getTable cctZ mask54 54 c) (9 * i)) 511 = q + 1) ∧
    (∀ i j, i < j → j < 6 →
      Nat.land (Nat.shiftRight (getTable cctZ mask54 54 c) (9 * i)) 511 = 0 →
      Nat.land (Nat.shiftRight (getTable cctZ mask54 54 c) (9 * j)) 511 = 0)) ∧
  (∀ q, q < n →
    colCount HZ q ≤ maxCol ∧
    (∀ c, (getTable qmtZ mask128 128 q).testBit c = (decide (c < mZ) && (HZ.getD c []).contains q))) ∧
  (∀ h, h < mX →
    ∀ q, (getTable cmtX mask256 256 h).testBit q = (HX.getD h []).contains q)

def Consistent (n mZ : Nat) (HZ : List (List Nat)) (v : Vec) (S free odd rem : Nat) : Prop :=
  (∀ q, q < n → S.testBit q = true → v q = true) ∧
  (∀ q, q < n → v q = true → S.testBit q = true ∨ free.testBit q = true) ∧
  (∀ q, S.testBit q = true → free.testBit q = false) ∧
  (∀ q, n ≤ q → S.testBit q = false ∧ free.testBit q = false) ∧
  (∀ c, c < mZ → odd.testBit c = rowParity (HZ.getD c []) (fun q => S.testBit q)) ∧
  (∀ c, mZ ≤ c → odd.testBit c = false) ∧
  hammingWeight n (fun q => v q && free.testBit q) ≤ rem

theorem odd_check_has_free_witness {n mZ : Nat} {HZ : List (List Nat)}
    {v : Vec} {S free odd rem c : Nat}
    (hHZ : ∀ r ∈ HZ, ∀ q ∈ r, q < n) (hlenZ : HZ.length = mZ)
    (hker : InKer HZ v) (hcon : Consistent n mZ HZ v S free odd rem)
    (hc : c < mZ) (hodd : odd.testBit c = true) :
    ∃ q, q < n ∧ (HZ.getD c []).contains q = true ∧ v q = true ∧ free.testBit q = true := by
  have hmem : HZ.getD c [] ∈ HZ := by
    have : HZ.getD c [] = HZ[c]'(by omega) := by simp [List.getD_eq_getElem?_getD, hlenZ, hc]
    rw [this]; exact List.getElem_mem (by omega)
  have hpv : rowParity (HZ.getD c []) v = false := hker (HZ.getD c []) hmem
  have hpS : rowParity (HZ.getD c []) (fun q => S.testBit q) = true := by
    rw [← hcon.2.2.2.2.1 c hc]; exact hodd
  have hdiff : ∃ q ∈ HZ.getD c [], v q ≠ S.testBit q := by
    by_cases h : ∃ q ∈ HZ.getD c [], v q ≠ S.testBit q
    · exact h
    · exfalso
      have heq := rowParity_congr (HZ.getD c []) v (fun q => S.testBit q) (fun q hq => by
        by_cases he : v q = S.testBit q
        · exact he
        · exact absurd ⟨q, hq, he⟩ h)
      rw [hpv, hpS] at heq; cases heq
  rcases hdiff with ⟨q, hqmem, hqne⟩
  have hqlt : q < n := hHZ (HZ.getD c []) hmem q hqmem
  have hSfalse : S.testBit q = false := by
    cases hs : S.testBit q with
    | false => rfl
    | true =>
      have hv := hcon.1 q hqlt hs
      exact absurd (by rw [hv, hs]) hqne
  have hvtrue : v q = true := by
    cases hv : v q with
    | true => rfl
    | false => exact absurd (by rw [hv, hSfalse]) hqne
  have hfree : free.testBit q = true := by
    rcases hcon.2.1 q hqlt hvtrue with hst | hft
    · rw [hSfalse] at hst; cases hst
    · exact hft
  exact ⟨q, hqlt, List.contains_iff_mem.mpr hqmem, hvtrue, hfree⟩

theorem checkPack_sound {n mZ mX maxCol cmtZ cctZ qmtZ cmtX : Nat} {HX HZ : List (List Nat)}
    (ht : TablesMatch n mZ mX maxCol HX HZ cmtZ cctZ qmtZ cmtX)
    {v : Vec} {S free odd rem : Nat}
    (hker : InKer HZ v) (hcon : Consistent n mZ HZ v S free odd rem) :
    ∀ k used w l rs,
      (checkPack mZ cmtZ free odd k used w l rs).isOk = true →
      k ≤ hammingWeight n (fun q => v q && (free.testBit q && !used.testBit q)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    have hstep : ∀ c used w' l' rs',
        c < mZ → odd.testBit c = true →
        Nat.land used (Nat.land (getTable cmtZ mask256 256 c) free) = 0 →
        (checkPack mZ cmtZ free odd k (Nat.lor used (Nat.land (getTable cmtZ mask256 256 c) free)) w' l' rs').isOk = true →
        k + 1 ≤ hammingWeight n (fun q => v q && (free.testBit q && !used.testBit q)) := by
      intro c used w' l' rs' hc hodd hdisj hok
      let fc := Nat.land (getTable cmtZ mask256 256 c) free
      have hih := ih (Nat.lor used fc) w' l' rs' hok
      rcases odd_check_has_free_witness (fun r hr => (ht.2.2.1 r hr).2) ht.1 hker hcon hc hodd with
        ⟨q0, hq0lt, hq0in, hvq0, hfq0⟩
      have hfc0 : fc.testBit q0 = true := by
        unfold fc; rw [nat_land_testBit, (ht.2.2.2.2.1 c hc).1 q0, hq0in, hfq0]; rfl
      have hu0 : used.testBit q0 = false := by
        have := congrArg (fun z => z.testBit q0) hdisj
        rw [nat_land_testBit, hfc0, testBit_zero] at this
        simpa using this
      have hstrict := hammingWeight_lt_of_imp_strict n
        (fun q => v q && (free.testBit q && !(Nat.lor used fc).testBit q))
        (fun q => v q && (free.testBit q && !used.testBit q))
        (fun q _ hq => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', nat_lor_testBit, Bool.or_eq_false_iff] at hq ⊢
          exact ⟨hq.1, hq.2.1, hq.2.2.1⟩)
        q0 hq0lt
        (by simp [hfc0])
        (by simp [hvq0, hfq0, hu0])
      omega
    intro used w l rs hok
    unfold checkPack at hok
    cases l with
    | succ l' =>
      dsimp only at hok
      split at hok
      · rename_i hcond
        split at hok
        · rename_i hdisj
          simp only [Bool.and_eq_true, Nat.blt_eq, testBitFast_eq] at hcond
          simp only [Nat.beq_eq] at hdisj
          exact hstep (Nat.land w 255) used (Nat.shiftRight w 8) l' rs hcond.1 hcond.2 hdisj hok
        · simp [Res.isOk] at hok
      · simp [Res.isOk] at hok
    | zero =>
      cases rs with
      | nil => simp [Res.isOk] at hok
      | cons nw nrs =>
        dsimp only at hok
        split at hok
        · rename_i hcond
          split at hok
          · rename_i hdisj
            simp only [Bool.and_eq_true, Nat.blt_eq, testBitFast_eq] at hcond
            simp only [Nat.beq_eq] at hdisj
            exact hstep (Nat.land nw 255) used (Nat.shiftRight nw 8) 7 nrs hcond.1 hcond.2 hdisj hok
          · simp [Res.isOk] at hok
        · simp [Res.isOk] at hok

theorem odd_count_le_maxCol_mul_rem {n mZ mX maxCol cmtZ cctZ qmtZ cmtX : Nat} {HX HZ : List (List Nat)}
    (ht : TablesMatch n mZ mX maxCol HX HZ cmtZ cctZ qmtZ cmtX)
    {v : Vec} {S free odd rem : Nat}
    (hker : InKer HZ v) (hcon : Consistent n mZ HZ v S free odd rem) :
    hammingWeight mZ (fun c => odd.testBit c) ≤ maxCol * rem := by
  let wv : Vec := fun q => v q && free.testBit q
  -- 1. hammingWeight mZ odd.testBit ≤ rowSumWeight HZ wv
  have h1 : ∀ k, k ≤ mZ →
      hammingWeight k (fun c => odd.testBit c) ≤
      (HZ.take k).foldl (fun acc r => acc + (r.filter (fun q => wv q)).length) 0 := by
    intro k
    induction k with
    | zero => intro _; simp [hammingWeight]
    | succ k' ih =>
      intro hk
      have hlenZ : HZ.length = mZ := ht.1
      have htake : HZ.take (k' + 1) = HZ.take k' ++ [HZ[k']'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ih' := ih (by omega)
      simp only [hammingWeight]
      cases ho : odd.testBit k' with
      | false => simp only [boolNat]; omega
      | true =>
        rcases odd_check_has_free_witness (fun r hr => (ht.2.2.1 r hr).2) ht.1 hker hcon (by omega) ho with
          ⟨q0, _, hq0in, hvq0, hfq0⟩
        have hltZ : k' < HZ.length := by omega
        have hget : HZ.getD k' [] = HZ[k']'hltZ := by simp [List.getD_eq_getElem?_getD, hltZ]
        rw [hget] at hq0in
        have hq0mem : q0 ∈ HZ[k']'hltZ := List.contains_iff_mem.mp hq0in
        have hfilt_mem : q0 ∈ (HZ[k']'hltZ).filter (fun q => wv q) := by
          rw [List.mem_filter]; exact ⟨hq0mem, by simp [wv, hvq0, hfq0]⟩
        have hpos : 1 ≤ ((HZ[k']'hltZ).filter (fun q => wv q)).length :=
          List.length_pos_of_mem hfilt_mem
        simp only [boolNat]; omega
  have h1full := h1 mZ (Nat.le_refl mZ)
  have htakeAll : HZ.take mZ = HZ := List.take_of_length_le (by rw [ht.1]; exact Nat.le_refl mZ)
  rw [htakeAll] at h1full
  have h2 : rowSumWeight HZ wv = colSumWeight n HZ wv :=
    rowSumWeight_eq_colSumWeight n HZ wv (fun r hr => (ht.2.2.1 r hr).1) (fun r hr => (ht.2.2.1 r hr).2)
  -- 2. colSumWeight n HZ wv ≤ maxCol * hammingWeight n wv
  have h3 : ∀ m, m ≤ n → colSumWeight m HZ wv ≤ maxCol * hammingWeight m wv := by
    intro m
    induction m with
    | zero => intro _; simp [colSumWeight, hammingWeight]
    | succ m' ih =>
      intro hm
      have ih' := ih (by omega)
      have hdeg := (ht.2.2.2.2.2.1 m' (by omega)).1
      simp only [colSumWeight, hammingWeight]
      cases wv m' with
      | false => simp [boolNat]; omega
      | true =>
        simp only [boolNat, Nat.mul_add, Nat.mul_one]
        omega
  have h3full := h3 n (Nat.le_refl n)
  have h4 : maxCol * hammingWeight n wv ≤ maxCol * rem := Nat.mul_le_mul_left maxCol hcon.2.2.2.2.2.2
  unfold rowSumWeight at h2
  omega

theorem stab_gt3_impossible {n mZ mX maxCol cmtZ cctZ qmtZ cmtX : Nat} {HX HZ : List (List Nat)}
    (ht : TablesMatch n mZ mX maxCol HX HZ cmtZ cctZ qmtZ cmtX)
    {v : Vec} {S free odd rem h : Nat}
    (hsm : StabMin HX v) (hcon : Consistent n mZ HZ v S free odd rem)
    (hh : h < mX) (hgt : hasMoreThanBits 3 (Nat.land S (getTable cmtX mask256 256 h)) = true) :
    False := by
  have hhm : ∀ i, n ≤ i → (Nat.land S (getTable cmtX mask256 256 h)).testBit i = false := by
    intro i hi
    rw [nat_land_testBit, (hcon.2.2.2.1 i hi).1]; rfl
  have hgt4 := hasMoreThanBits_gt_hammingWeight 3 _ n hgt hhm
  have hmem : HX.getD h [] ∈ HX := by
    have : HX.getD h [] = HX[h]'(by rw [ht.2.1]; exact hh) := by simp [List.getD_eq_getElem?_getD, ht.2.1, hh]
    rw [this]; exact List.getElem_mem (by rw [ht.2.1]; exact hh)
  have hle : hammingWeight n (fun q => (Nat.land S (getTable cmtX mask256 256 h)).testBit q) ≤
      countIn n (HX.getD h []) v := by
    unfold countIn
    apply hammingWeight_le_of_imp
    intro q hq hbit
    rw [nat_land_testBit, (ht.2.2.2.2.2.2 h hh q)] at hbit
    simp only [Bool.and_eq_true] at hbit
    rw [hbit.2, hcon.1 q hq hbit.1]; rfl
  rw [countIn_eq_filter_nodup n (HX.getD h []) v (ht.2.2.2.1 _ hmem).1 (ht.2.2.2.1 _ hmem).2.2] at hle
  have hsmh := hsm (HX.getD h []) hmem
  have hlen6 := (ht.2.2.2.1 _ hmem).2.1
  omega

theorem consistent_stab_prop {n mZ mX maxCol cmtZ cctZ qmtZ cmtX : Nat} {HX HZ : List (List Nat)}
    (ht : TablesMatch n mZ mX maxCol HX HZ cmtZ cctZ qmtZ cmtX)
    {v : Vec} {S free odd rem h : Nat}
    (hsm : StabMin HX v) (hcon : Consistent n mZ HZ v S free odd rem)
    (hh : h < mX) (hgt : hasMoreThanBits 2 (Nat.land S (getTable cmtX mask256 256 h)) = true) :
    Consistent n mZ HZ v S (Nat.xor free (Nat.land free (getTable cmtX mask256 256 h))) odd rem := by
  let hm := getTable cmtX mask256 256 h
  let free' := Nat.xor free (Nat.land free hm)
  have hfb : ∀ q, free'.testBit q = (free.testBit q && !hm.testBit q) := by
    intro q; unfold free'
    rw [nat_xor_testBit, nat_land_testBit]
    cases free.testBit q <;> cases hm.testBit q <;> rfl
  have hmem : HX.getD h [] ∈ HX := by
    have : HX.getD h [] = HX[h]'(by rw [ht.2.1]; exact hh) := by simp [List.getD_eq_getElem?_getD, ht.2.1, hh]
    rw [this]; exact List.getElem_mem (by rw [ht.2.1]; exact hh)
  have hSbound : ∀ i, n ≤ i → (Nat.land S hm).testBit i = false := by
    intro i hi; rw [nat_land_testBit, (hcon.2.2.2.1 i hi).1]; rfl
  have hgt3 := hasMoreThanBits_gt_hammingWeight 2 _ n hgt hSbound
  have hno_extra : ∀ q, q < n → hm.testBit q = true → S.testBit q = false → v q = false := by
    intro q hq hmq hSq
    cases hvq : v q with
    | false => rfl
    | true =>
      exfalso
      have hstrict := hammingWeight_lt_of_imp_strict n
        (fun x => (Nat.land S hm).testBit x)
        (fun x => (HX.getD h []).contains x && v x)
        (fun x hx hbit => by
          rw [nat_land_testBit] at hbit
          simp only [Bool.and_eq_true] at hbit
          have hxm : (HX.getD h []).contains x = true := by
            rw [← (ht.2.2.2.2.2.2 h hh x)]; exact hbit.2
          rw [hxm, hcon.1 x hx hbit.1]; rfl)
        q hq
        (by rw [nat_land_testBit, hSq]; rfl)
        (by
          have hqm : (HX.getD h []).contains q = true := by
            rw [← (ht.2.2.2.2.2.2 h hh q)]; exact hmq
          rw [hqm, hvq]; rfl)
      have hcnt : hammingWeight n (fun x => (HX.getD h []).contains x && v x) =
          ((HX.getD h []).filter (fun x => v x)).length :=
        countIn_eq_filter_nodup n (HX.getD h []) v (ht.2.2.2.1 _ hmem).1 (ht.2.2.2.1 _ hmem).2.2
      have hsmh := hsm (HX.getD h []) hmem
      have hlen6 := (ht.2.2.2.1 _ hmem).2.1
      have hgt3' : 2 < hammingWeight n (fun x => (Nat.land S hm).testBit x) := hgt3
      rw [hcnt] at hstrict
      omega
  refine ⟨hcon.1, ?_, ?_, ?_, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, ?_⟩
  · intro q hq hvq
    rcases hcon.2.1 q hq hvq with hst | hft
    · exact Or.inl hst
    · right
      rw [hfb q, hft]
      cases hmq : hm.testBit q with
      | false => rfl
      | true =>
        have hSq : S.testBit q = false := by
          cases hs : S.testBit q with
          | false => rfl
          | true => have := hcon.2.2.1 q hs; rw [hft] at this; cases this
        have := hno_extra q hq hmq hSq
        rw [hvq] at this; cases this
  · intro q hSq; rw [hfb q, hcon.2.2.1 q hSq]; rfl
  · intro q hq; exact ⟨(hcon.2.2.2.1 q hq).1, by rw [hfb q, (hcon.2.2.2.1 q hq).2]; rfl⟩
  · have hle := hammingWeight_le_of_imp n (fun q => v q && free'.testBit q) (fun q => v q && free.testBit q)
      (fun q _ hq => by rw [hfb q] at hq; simp only [Bool.and_eq_true] at hq ⊢; exact ⟨hq.1, hq.2.1⟩)
    exact Nat.le_trans hle hcon.2.2.2.2.2.2

theorem consistent_even_unit {n mZ mX maxCol cmtZ cctZ qmtZ cmtX : Nat} {HX HZ : List (List Nat)}
    (ht : TablesMatch n mZ mX maxCol HX HZ cmtZ cctZ qmtZ cmtX)
    {v : Vec} {S free odd rem c : Nat}
    (hker : InKer HZ v) (hcon : Consistent n mZ HZ v S free odd rem)
    (hc : c < mZ) (heven : odd.testBit c = false)
    (hsing : isSingleBit (Nat.land (getTable cmtZ mask256 256 c) free) = true) :
    Consistent n mZ HZ v S (Nat.xor free (Nat.land (getTable cmtZ mask256 256 c) free)) odd rem := by
  let fc := Nat.land (getTable cmtZ mask256 256 c) free
  let free' := Nat.xor free fc
  have hfb : ∀ q, free'.testBit q = (free.testBit q && !fc.testBit q) := by
    intro q; unfold free' fc
    rw [nat_xor_testBit, nat_land_testBit]
    cases free.testBit q <;> cases (getTable cmtZ mask256 256 c).testBit q <;> rfl
  have hfc_zero : ∀ q, q < n → fc.testBit q = true → v q = false := by
    intro q hq hfcq
    cases hvq : v q with
    | false => rfl
    | true =>
      exfalso
      have hmem : HZ.getD c [] ∈ HZ := by
        have : HZ.getD c [] = HZ[c]'(by rw [ht.1]; exact hc) := by simp [List.getD_eq_getElem?_getD, ht.1, hc]
        rw [this]; exact List.getElem_mem (by rw [ht.1]; exact hc)
      -- xorVec v S has even parity on HZ[c]
      have hpar : rowParity (HZ.getD c []) (xorVec v (fun x => S.testBit x)) = false := by
        rw [rowParity_xorVec, hker _ hmem, ← hcon.2.2.2.2.1 c hc, heven]; rfl
      rw [rowParity_eq_filter_odd] at hpar
      have hev_cnt : ((HZ.getD c []).filter (fun x => xorVec v (fun y => S.testBit y) x)).length % 2 = 0 := by
        cases hm : ((HZ.getD c []).filter (fun x => xorVec v (fun y => S.testBit y) x)).length % 2 with
        | zero => rfl
        | succ k =>
          have hlt2 : ((HZ.getD c []).filter (fun x => xorVec v (fun y => S.testBit y) x)).length % 2 < 2 := Nat.mod_lt _ (by omega)
          have hk0 : k = 0 := by omega
          subst hk0; rw [hm] at hpar; simp at hpar
      rw [← countIn_eq_filter_nodup n (HZ.getD c []) _ (ht.2.2.1 _ hmem).1 (ht.2.2.1 _ hmem).2] at hev_cnt
      -- Show countIn n (HZ.getD c []) (xorVec v S) = 1 (bounded by fc which has hammingWeight 1, and ≥ 1 at q!)
      have hfc_bound : ∀ i, n ≤ i → fc.testBit i = false := by
        intro i hi; unfold fc; rw [nat_land_testBit, (hcon.2.2.2.1 i hi).2]; simp
      have hfc1 := isSingleBit_hammingWeight_eq_one fc n hsing hfc_bound
      have hle1 : countIn n (HZ.getD c []) (xorVec v (fun y => S.testBit y)) ≤ 1 := by
        rw [← hfc1]
        unfold countIn
        apply hammingWeight_le_of_imp
        intro x hx hbit
        simp only [Bool.and_eq_true, xorVec] at hbit
        have hvx : v x = true := by
          cases hvx' : v x with
          | true => rfl
          | false =>
            cases hsx : S.testBit x with
            | false => simp [hvx', hsx] at hbit
            | true => have := hcon.1 x hx hsx; rw [hvx'] at this; cases this
        have hSx : S.testBit x = false := by
          cases hsx : S.testBit x with
          | false => rfl
          | true => simp [hvx, hsx] at hbit
        have hfx : free.testBit x = true := by
          rcases hcon.2.1 x hx hvx with hst | hft
          · rw [hSx] at hst; cases hst
          · exact hft
        unfold fc
        rw [nat_land_testBit, (ht.2.2.2.2.1 c hc).1 x, hbit.1, hfx]; rfl
      have hge1 : 1 ≤ countIn n (HZ.getD c []) (xorVec v (fun y => S.testBit y)) := by
        unfold countIn
        have h1 := hammingWeight_lt_of_imp_strict n (fun _ => false)
          (fun x => (HZ.getD c []).contains x && xorVec v (fun y => S.testBit y) x)
          (fun _ _ h => by cases h) q hq rfl (by
            unfold fc at hfcq; rw [nat_land_testBit, (ht.2.2.2.2.1 c hc).1 q] at hfcq
            simp only [Bool.and_eq_true] at hfcq
            have hSq : S.testBit q = false := by
              cases hs : S.testBit q with
              | false => rfl
              | true => have := hcon.2.2.1 q hs; rw [hfcq.2] at this; cases this
            rw [hfcq.1]; simp [xorVec, hvq, hSq])
        have hz := hammingWeight_all_false n (fun _ => false) (fun _ _ => rfl)
        omega
      omega
  refine ⟨hcon.1, ?_, ?_, ?_, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, ?_⟩
  · intro q hq hvq
    rcases hcon.2.1 q hq hvq with hst | hft
    · exact Or.inl hst
    · right
      rw [hfb q, hft]
      cases hfcq : fc.testBit q with
      | false => rfl
      | true => have := hfc_zero q hq hfcq; rw [hvq] at this; cases this
  · intro q hSq; rw [hfb q, hcon.2.2.1 q hSq]; rfl
  · intro q hq; exact ⟨(hcon.2.2.2.1 q hq).1, by rw [hfb q, (hcon.2.2.2.1 q hq).2]; rfl⟩
  · have hle := hammingWeight_le_of_imp n (fun q => v q && free'.testBit q) (fun q => v q && free.testBit q)
      (fun q _ hq => by rw [hfb q] at hq; simp only [Bool.and_eq_true] at hq ⊢; exact ⟨hq.1, hq.2.1⟩)
    exact Nat.le_trans hle hcon.2.2.2.2.2.2

theorem consistent_branch_take {n mZ mX maxCol cmtZ cctZ qmtZ cmtX : Nat} {HX HZ : List (List Nat)}
    (ht : TablesMatch n mZ mX maxCol HX HZ cmtZ cctZ qmtZ cmtX)
    {v : Vec} {S free odd rem q : Nat}
    (hcon : Consistent n mZ HZ v S free odd rem)
    (hfq : free.testBit q = true) (hvq : v q = true) (_hrem : rem ≠ 0) :
    Consistent n mZ HZ v (Nat.lor S (Nat.shiftLeft 1 q)) (Nat.xor free (Nat.shiftLeft 1 q))
      (Nat.xor odd (getTable qmtZ mask128 128 q)) (rem - 1) := by
  have hqlt : q < n := by
    by_cases hlt : q < n
    · exact hlt
    · have := (hcon.2.2.2.1 q (by omega)).2; rw [hfq] at this; cases this
  have hSq : S.testBit q = false := by
    cases hs : S.testBit q with
    | false => rfl
    | true => have := hcon.2.2.1 q hs; rw [hfq] at this; cases this
  let bitq := Nat.shiftLeft 1 q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx hSx
    rw [nat_lor_testBit, nat_shiftLeft_one_testBit] at hSx
    by_cases hqx : q = x
    · subst hqx; exact hvq
    · simp [hqx] at hSx; exact hcon.1 x hx hSx
  · intro x hx hvx
    rcases hcon.2.1 x hx hvx with hSx | hfx
    · left; rw [nat_lor_testBit, hSx]; rfl
    · by_cases hqx : q = x
      · subst hqx; left; rw [nat_lor_testBit, nat_shiftLeft_one_testBit]; simp
      · right; rw [nat_xor_testBit, nat_shiftLeft_one_testBit, hfx]; simp [hqx]
  · intro x hSx
    rw [nat_lor_testBit, nat_shiftLeft_one_testBit] at hSx
    rw [nat_xor_testBit, nat_shiftLeft_one_testBit]
    by_cases hqx : q = x
    · subst hqx; simp [hfq]
    · simp [hqx] at hSx ⊢; exact hcon.2.2.1 x hSx
  · intro x hx
    have hne : q ≠ x := by omega
    rw [nat_lor_testBit, nat_xor_testBit, nat_shiftLeft_one_testBit]
    simp [hne, hcon.2.2.2.1 x hx]
  · intro c hc
    rw [nat_xor_testBit, hcon.2.2.2.2.1 c hc, (ht.2.2.2.2.2.1 q hqlt).2 c]
    simp only [hc, decide_true, Bool.true_and]
    -- Show rowParity (HZ.getD c []) (S | bitq) = xor (rowParity (HZ.getD c []) S) ((HZ.getD c []).contains q)
    have hrow : ∀ x, (Nat.lor S bitq).testBit x = xorVec (fun y => S.testBit y) (fun y => decide (q = y)) x := by
      intro x
      unfold xorVec
      rw [nat_lor_testBit, nat_shiftLeft_one_testBit]
      by_cases hqx : q = x
      · subst hqx; simp [hSq]
      · simp [hqx]
    rw [rowParity_congr (HZ.getD c []) _ _ (fun x _ => hrow x), rowParity_xorVec]
    have hmem : HZ.getD c [] ∈ HZ := by
      have : HZ.getD c [] = HZ[c]'(by rw [ht.1]; exact hc) := by simp [List.getD_eq_getElem?_getD, ht.1, hc]
      rw [this]; exact List.getElem_mem (by rw [ht.1]; exact hc)
    have hnd := (ht.2.2.1 _ hmem).1
    have hsingle : ∀ r : List Nat, r.Nodup → rowParity r (fun y => decide (q = y)) = r.contains q := by
      intro r
      induction r with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hndr
        have hnd' := List.nodup_cons.mp hndr
        rw [rowParity_cons, ih hnd'.2]
        by_cases hqa : q = a
        · subst hqa
          have hna : as.contains q = false := by
            cases hca : as.contains q with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hca) hnd'.1
          rw [hna, List.contains_cons]; simp
        · have hne : (q == a) = false := beq_eq_false_iff_ne.mpr hqa
          rw [List.contains_cons, hne]; simp [hqa]
    rw [hsingle (HZ.getD c []) hnd]
  · intro c hc
    rw [nat_xor_testBit, hcon.2.2.2.2.2.1 c hc, (ht.2.2.2.2.2.1 q hqlt).2 c]
    have hlt : ¬(c < mZ) := by omega
    simp [hlt]
  · have hstrict := hammingWeight_lt_of_imp_strict n
      (fun x => v x && (Nat.xor free bitq).testBit x)
      (fun x => v x && free.testBit x)
      (fun x _ hx => by
        rw [nat_xor_testBit, nat_shiftLeft_one_testBit] at hx
        simp only [Bool.and_eq_true] at hx ⊢
        by_cases hqx : q = x
        · subst hqx; simp [hfq] at hx
        · simp [hqx] at hx; exact ⟨hx.1, hx.2⟩)
      q hqlt
      (by rw [nat_xor_testBit, nat_shiftLeft_one_testBit]; simp [hfq])
      (by simp [hvq, hfq])
    have hrem_le := hcon.2.2.2.2.2.2
    have hstrict' : hammingWeight n (fun x => v x && (Nat.xor free (Nat.shiftLeft 1 q)).testBit x) + 1 ≤
        hammingWeight n (fun x => v x && free.testBit x) := hstrict
    omega

theorem consistent_branch_skip {n mZ : Nat} {HZ : List (List Nat)}
    {v : Vec} {S free odd rem q : Nat}
    (hcon : Consistent n mZ HZ v S free odd rem)
    (hfq : free.testBit q = true) (hvq : v q = false) :
    Consistent n mZ HZ v S (Nat.xor free (Nat.shiftLeft 1 q)) odd rem := by
  have hqlt : q < n := by
    by_cases hlt : q < n
    · exact hlt
    · have := (hcon.2.2.2.1 q (by omega)).2; rw [hfq] at this; cases this
  let bitq := Nat.shiftLeft 1 q
  refine ⟨hcon.1, ?_, ?_, ?_, hcon.2.2.2.2.1, hcon.2.2.2.2.2.1, ?_⟩
  · intro x hx hvx
    rcases hcon.2.1 x hx hvx with hSx | hfx
    · exact Or.inl hSx
    · right
      have hne : q ≠ x := by intro heq; subst heq; rw [hvq] at hvx; cases hvx
      rw [nat_xor_testBit, nat_shiftLeft_one_testBit]; simp [hne, hfx]
  · intro x hSx
    have hne : q ≠ x := by
      intro heq; subst heq; have := hcon.2.2.1 q hSx; rw [hfq] at this; cases this
    rw [nat_xor_testBit, nat_shiftLeft_one_testBit]; simp [hne, hcon.2.2.1 x hSx]
  · intro x hx
    have hne : q ≠ x := by omega
    exact ⟨(hcon.2.2.2.1 x hx).1, by rw [nat_xor_testBit, nat_shiftLeft_one_testBit]; simp [hne, (hcon.2.2.2.1 x hx).2]⟩
  · have hle := hammingWeight_le_of_imp n
      (fun x => v x && (Nat.xor free bitq).testBit x)
      (fun x => v x && free.testBit x)
      (fun x _ hx => by
        rw [nat_xor_testBit, nat_shiftLeft_one_testBit] at hx
        simp only [Bool.and_eq_true] at hx ⊢
        by_cases hqx : q = x
        · subst hqx; rw [hvq] at hx; cases hx.1
        · simp [hqx] at hx; exact ⟨hx.1, hx.2⟩)
    exact Nat.le_trans hle hcon.2.2.2.2.2.2

/-- Witness invariant for the `cols` branching loop in `replayLoop`:
    there exists some `i < cols` whose 9-bit code in `packed` is `q + 1` with `v q = true ∧ free.testBit q = true`,
    and `0`-codes are strictly trailing. -/
def ColsHasWitness (cols packed free : Nat) (v : Vec) : Prop :=
  (∃ i q, i < cols ∧ Nat.land (Nat.shiftRight packed (9 * i)) 511 = q + 1 ∧ v q = true ∧ free.testBit q = true) ∧
  (∀ i j, i < j → j < cols →
    Nat.land (Nat.shiftRight packed (9 * i)) 511 = 0 →
    Nat.land (Nat.shiftRight packed (9 * j)) 511 = 0)

theorem shift_9_step (packed i : Nat) :
    Nat.shiftRight (Nat.shiftRight packed 9) (9 * i) = Nat.shiftRight packed (9 * (i + 1)) := by
  have h : (packed >>> 9) >>> (9 * i) = packed >>> (9 + 9 * i) := (Nat.shiftRight_add packed 9 (9 * i)).symm
  have h1 : 9 + 9 * i = 9 * (i + 1) := by omega
  simpa [h1] using h

/-- Master soundness theorem for `replayLoop`:
    no `Consistent` vector `v ∈ InKer HZ ∩ StabMin HX` can survive a successful refutation stream. -/
theorem replayLoop_sound {n mZ mX maxCol cmtZ cctZ qmtZ cmtX : Nat} {HX HZ : List (List Nat)}
    (ht : TablesMatch n mZ mX maxCol HX HZ cmtZ cctZ qmtZ cmtX)
    {v : Vec} (hker : InKer HZ v) (hsm : StabMin HX v) :
    ∀ fuel cols packed S free odd rem w l rs,
      Consistent n mZ HZ v S free odd rem →
      (cols = 0 ∨ ColsHasWitness cols packed free v) →
      (replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel cols packed S free odd rem w l rs).isOk = true →
      False := by
  intro fuel
  induction fuel with
  | zero =>
    intro cols packed S free odd rem w l rs _ _ hok
    simp [replayLoop, Res.isOk] at hok
  | succ fuel ih =>
    intro cols packed S free odd rem w l rs hcon hcols hok
    cases cols with
    | zero =>
      -- Helper handling one decoded opcode byte (op, w1, l1, rs1)
      have hdecode : ∀ op w1 l1 rs1,
          (if Nat.blt op mZ then
            if testBitFast odd op then
              replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 7 (getTable cctZ mask54 54 op) S free odd rem w1 l1 rs1
            else .fail
          else if Nat.ble 241 op && Nat.ble op 250 then
            let k := op - 240
            if Nat.blt rem k then checkPack mZ cmtZ free odd k 0 w1 l1 rs1 else .fail
          else if Nat.beq op 251 then
            if hasMoreThanBits (maxCol * rem) odd then .ok w1 l1 rs1 else .fail
          else if Nat.beq op 253 then
            match l1 with
            | l2 + 1 =>
              let h := Nat.land w1 255
              if Nat.blt h mX && hasMoreThanBits 2 (Nat.land S (getTable cmtX mask256 256 h)) then
                let hm := getTable cmtX mask256 256 h
                replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 S (Nat.xor free (Nat.land free hm)) odd rem (Nat.shiftRight w1 8) l2 rs1
              else .fail
            | 0 => match rs1 with
              | [] => .fail
              | nw :: nrs =>
                let h := Nat.land nw 255
                if Nat.blt h mX && hasMoreThanBits 2 (Nat.land S (getTable cmtX mask256 256 h)) then
                  let hm := getTable cmtX mask256 256 h
                  replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 S (Nat.xor free (Nat.land free hm)) odd rem (Nat.shiftRight nw 8) 7 nrs
                else .fail
          else if Nat.beq op 252 then
            match l1 with
            | l2 + 1 =>
              let c := Nat.land w1 255
              if Nat.blt c mZ && !testBitFast odd c then
                let fc := Nat.land (getTable cmtZ mask256 256 c) free
                if isSingleBit fc then
                  replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 S (Nat.xor free fc) odd rem (Nat.shiftRight w1 8) l2 rs1
                else .fail
              else .fail
            | 0 => match rs1 with
              | [] => .fail
              | nw :: nrs =>
                let c := Nat.land nw 255
                if Nat.blt c mZ && !testBitFast odd c then
                  let fc := Nat.land (getTable cmtZ mask256 256 c) free
                  if isSingleBit fc then
                    replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 S (Nat.xor free fc) odd rem (Nat.shiftRight nw 8) 7 nrs
                  else .fail
                else .fail
          else if Nat.beq op 254 then
            match l1 with
            | l2 + 1 =>
              let h := Nat.land w1 255
              if Nat.blt h mX && hasMoreThanBits 3 (Nat.land S (getTable cmtX mask256 256 h)) then
                .ok (Nat.shiftRight w1 8) l2 rs1
              else .fail
            | 0 => match rs1 with
              | [] => .fail
              | nw :: nrs =>
                let h := Nat.land nw 255
                if Nat.blt h mX && hasMoreThanBits 3 (Nat.land S (getTable cmtX mask256 256 h)) then
                  .ok (Nat.shiftRight nw 8) 7 nrs
                else .fail
          else .fail).isOk = true → False := by
        intro op w1 l1 rs1 hres
        split at hres
        · -- Opcode < mZ: branch on odd check `op`
          rename_i hop
          simp only [Nat.blt_eq] at hop
          split at hres
          · rename_i hodd
            rw [testBitFast_eq] at hodd
            rcases odd_check_has_free_witness (fun r hr => (ht.2.2.1 r hr).2) ht.1 hker hcon hop hodd with
              ⟨q, _, hqin, hvq, hfq⟩
            rcases (ht.2.2.2.2.1 op hop).2.1 q hqin with ⟨i, hi6, hcode⟩
            have htrail7 : ∀ a b, a < b → b < 7 →
                Nat.land (Nat.shiftRight (getTable cctZ mask54 54 op) (9 * a)) 511 = 0 →
                Nat.land (Nat.shiftRight (getTable cctZ mask54 54 op) (9 * b)) 511 = 0 := by
              intro a b hab hb ha
              by_cases hb6 : b < 6
              · exact (ht.2.2.2.2.1 op hop).2.2 a b hab hb6 ha
              · have hb_eq : b = 6 := by omega
                subst hb_eq
                have hlt54 : getTable cctZ mask54 54 op < 2 ^ 54 := by
                  unfold getTable
                  have hle : Nat.land (Nat.shiftRight cctZ (op * 54)) mask54 ≤ mask54 := Nat.and_le_right
                  have hm54 : mask54 < 2 ^ 54 := by decide
                  omega
                have hdiv0 : Nat.shiftRight (getTable cctZ mask54 54 op) (9 * 6) = 0 := by
                  have hsh : Nat.shiftRight (getTable cctZ mask54 54 op) (9 * 6) = getTable cctZ mask54 54 op / 2 ^ 54 :=
                    Nat.shiftRight_eq_div_pow _ 54
                  rw [hsh]
                  exact Nat.div_eq_of_lt hlt54
                rw [hdiv0]; rfl
            exact ih 7 (getTable cctZ mask54 54 op) S free odd rem w1 l1 rs1 hcon
              (Or.inr ⟨⟨i, q, by omega, hcode, hvq, hfq⟩, htrail7⟩) hres
          · simp [Res.isOk] at hres
        · split at hres
          · -- Opcode 241..250: disjoint odd-check packing
            dsimp only at hres
            split at hres
            · rename_i hlt
              simp only [Nat.blt_eq] at hlt
              have hge := checkPack_sound ht hker hcon (op - 240) 0 w1 l1 rs1 hres
              have hcongr : hammingWeight n (fun q => v q && (free.testBit q && !Nat.testBit 0 q)) =
                  hammingWeight n (fun q => v q && free.testBit q) := by
                apply hammingWeight_congr; intro q _; simp
              rw [hcongr] at hge
              have hrem := hcon.2.2.2.2.2.2
              omega
            · simp [Res.isOk] at hres
          · split at hres
            · -- Opcode 251: degree bound hasMoreThanBits (maxCol * rem) odd
              split at hres
              · rename_i hgt
                have h1 := hasMoreThanBits_gt_hammingWeight (maxCol * rem) odd mZ hgt hcon.2.2.2.2.2.1
                have h2 := odd_count_le_maxCol_mul_rem ht hker hcon
                omega
              · simp [Res.isOk] at hres
            · split at hres
              · -- Opcode 253: stabilizer-minimality domain propagation
                cases l1 with
                | succ l2 =>
                  dsimp only at hres
                  split at hres
                  · rename_i hcond
                    simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
                    have hcon' := consistent_stab_prop ht hsm hcon hcond.1 hcond.2
                    exact ih 0 0 S _ odd rem _ l2 rs1 hcon' (Or.inl rfl) hres
                  · simp [Res.isOk] at hres
                | zero =>
                  cases rs1 with
                  | nil => simp [Res.isOk] at hres
                  | cons nw nrs =>
                    dsimp only at hres
                    split at hres
                    · rename_i hcond
                      simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
                      have hcon' := consistent_stab_prop ht hsm hcon hcond.1 hcond.2
                      exact ih 0 0 S _ odd rem _ 7 nrs hcon' (Or.inl rfl) hres
                    · simp [Res.isOk] at hres
              · split at hres
                · -- Opcode 252: even-check unit propagation
                  cases l1 with
                  | succ l2 =>
                    dsimp only at hres
                    split at hres
                    · rename_i hcond
                      split at hres
                      · rename_i hsing
                        simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', testBitFast_eq] at hcond
                        have hcon' := consistent_even_unit ht hker hcon hcond.1 hcond.2 hsing
                        exact ih 0 0 S _ odd rem _ l2 rs1 hcon' (Or.inl rfl) hres
                      · simp [Res.isOk] at hres
                    · simp [Res.isOk] at hres
                  | zero =>
                    cases rs1 with
                    | nil => simp [Res.isOk] at hres
                    | cons nw nrs =>
                      dsimp only at hres
                      split at hres
                      · rename_i hcond
                        split at hres
                        · rename_i hsing
                          simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', testBitFast_eq] at hcond
                          have hcon' := consistent_even_unit ht hker hcon hcond.1 hcond.2 hsing
                          exact ih 0 0 S _ odd rem _ 7 nrs hcon' (Or.inl rfl) hres
                        · simp [Res.isOk] at hres
                      · simp [Res.isOk] at hres
                · split at hres
                  · -- Opcode 254: stabilizer-minimality contradiction (>3 bits in S ∩ h)
                    cases l1 with
                    | succ l2 =>
                      dsimp only at hres
                      split at hres
                      · rename_i hcond
                        simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
                        exact stab_gt3_impossible ht hsm hcon hcond.1 hcond.2
                      · simp [Res.isOk] at hres
                    | zero =>
                      cases rs1 with
                      | nil => simp [Res.isOk] at hres
                      | cons nw nrs =>
                        dsimp only at hres
                        split at hres
                        · rename_i hcond
                          simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
                          exact stab_gt3_impossible ht hsm hcon hcond.1 hcond.2
                        · simp [Res.isOk] at hres
                  · simp [Res.isOk] at hres
      unfold replayLoop at hok
      cases l with
      | succ l' => exact hdecode (Nat.land w 255) (Nat.shiftRight w 8) l' rs hok
      | zero =>
        cases rs with
        | nil => simp [Res.isOk] at hok
        | cons nw nrs => exact hdecode (Nat.land nw 255) (Nat.shiftRight nw 8) 7 nrs hok
    | succ cols' =>
      rcases hcols with hbad | ⟨⟨i, qstar, hi, hcode, hvstar, hfstar⟩, htrail⟩
      · cases hbad
      unfold replayLoop at hok
      dsimp only at hok
      split at hok
      · -- code = 0: impossible since i < cols' + 1 has code = qstar + 1 ≠ 0!
        rename_i hzero
        simp only [Nat.beq_eq] at hzero
        cases i with
        | zero =>
          have hsh0 : Nat.shiftRight packed (9 * 0) = packed := by
            rw [Nat.mul_zero]; exact Nat.shiftRight_zero
          rw [hsh0] at hcode
          omega
        | succ i' =>
          have h0 := htrail 0 (i' + 1) (by omega) hi (by simpa using hzero)
          omega
      · rename_i hne0
        have hne0' : Nat.land packed 511 ≠ 0 := by
          intro h0; apply hne0; rw [h0]; rfl
        let code := Nat.land packed 511
        let q := code - 1
        let rest := Nat.shiftRight packed 9
        have htrail_rest : ∀ a b, a < b → b < cols' →
            Nat.land (Nat.shiftRight rest (9 * a)) 511 = 0 →
            Nat.land (Nat.shiftRight rest (9 * b)) 511 = 0 := by
          intro a b hab hb ha
          unfold rest at ha ⊢
          rw [shift_9_step] at ha ⊢
          exact htrail (a + 1) (b + 1) (by omega) (by omega) ha
        split at hok
        · -- free.testBit q = true
          rename_i hfq
          rw [testBitFast_eq] at hfq
          cases hvq : v q with
          | true =>
            -- Branch: v q = true!
            split at hok
            · -- rem = 0: impossible since v q = true and free.testBit q = true!
              rename_i hrem0
              simp only [Nat.beq_eq] at hrem0
              have hqlt : q < n := by
                by_cases hlt : q < n
                · exact hlt
                · have := (hcon.2.2.2.1 q (by omega)).2; rw [hfq] at this; cases this
              have hfq' : free.testBit q = true := hfq
              have hpos := hammingWeight_lt_of_imp_strict n (fun _ => false) (fun x => v x && free.testBit x)
                (fun _ _ h => by cases h) q hqlt rfl (by rw [hvq, hfq']; rfl)
              have hrem := hcon.2.2.2.2.2.2
              omega
            · -- rem > 0: the take-branch MUST succeed, contradicting IH!
              rename_i hremne
              have hremne' : rem ≠ 0 := by intro h0; apply hremne; rw [h0]; rfl
              have hcon' := consistent_branch_take ht hcon hfq hvq hremne'
              cases hrec : replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0
                  (Nat.lor S (Nat.shiftLeft 1 q)) (Nat.xor free (Nat.shiftLeft 1 q))
                  (Nat.xor odd (getTable qmtZ mask128 128 q)) (rem - 1) w l rs with
              | fail => rw [hrec] at hok; simp [Res.isOk] at hok
              | ok w' l' rs' =>
                exact ih 0 0 _ _ _ _ w l rs hcon' (Or.inl rfl) (by rw [hrec]; rfl)
          | false =>
            -- v q = false: witness qstar ≠ q, so i = i' + 1 and free' still has qstar!
            have hqne : q ≠ qstar := by intro heq; subst heq; rw [hvq] at hvstar; cases hvstar
            have hi_pos : i ≠ 0 := by
              intro hi0; subst hi0
              have hsh0 : Nat.shiftRight packed (9 * 0) = packed := by rw [Nat.mul_zero]; exact Nat.shiftRight_zero
              rw [hsh0] at hcode
              have hqeq : q = qstar := by change Nat.land packed 511 - 1 = qstar; omega
              exact hqne hqeq
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := Nat.exists_eq_succ_of_ne_zero hi_pos
            have hcon' := consistent_branch_skip hcon hfq hvq
            have hcode' : Nat.land (Nat.shiftRight rest (9 * i')) 511 = qstar + 1 := by
              unfold rest; rw [shift_9_step]; exact hcode
            have hfstar' : (Nat.xor free (Nat.shiftLeft 1 q)).testBit qstar = true := by
              rw [nat_xor_testBit, nat_shiftLeft_one_testBit]; simp [hqne, hfstar]
            have hwit' : ColsHasWitness cols' rest (Nat.xor free (Nat.shiftLeft 1 q)) v :=
              ⟨⟨i', qstar, by omega, hcode', hvstar, hfstar'⟩, htrail_rest⟩
            split at hok
            · exact ih cols' rest S _ odd rem w l rs hcon' (Or.inr hwit') hok
            · cases hrec : replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0
                  (Nat.lor S (Nat.shiftLeft 1 q)) (Nat.xor free (Nat.shiftLeft 1 q))
                  (Nat.xor odd (getTable qmtZ mask128 128 q)) (rem - 1) w l rs with
              | fail => rw [hrec] at hok; simp [Res.isOk] at hok
              | ok w' l' rs' =>
                rw [hrec] at hok
                exact ih cols' rest S _ odd rem w' l' rs' hcon' (Or.inr hwit') hok
        · -- free.testBit q = false: witness qstar has free.testBit qstar = true, so q ≠ qstar!
          rename_i hfq
          rw [testBitFast_eq] at hfq
          have hfqf : free.testBit q = false := by
            cases hf : free.testBit q with | false => rfl | true => exact absurd hf hfq
          have hqne : q ≠ qstar := by intro heq; subst heq; rw [hfqf] at hfstar; cases hfstar
          have hi_pos : i ≠ 0 := by
            intro hi0; subst hi0
            have hsh0 : Nat.shiftRight packed (9 * 0) = packed := by rw [Nat.mul_zero]; exact Nat.shiftRight_zero
            rw [hsh0] at hcode
            have hqeq : q = qstar := by change Nat.land packed 511 - 1 = qstar; omega
            exact hqne hqeq
          obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := Nat.exists_eq_succ_of_ne_zero hi_pos
          have hcode' : Nat.land (Nat.shiftRight rest (9 * i')) 511 = qstar + 1 := by
            unfold rest; rw [shift_9_step]; exact hcode
          exact ih cols' rest S free odd rem w l rs hcon
            (Or.inr ⟨⟨i', qstar, by omega, hcode', hvstar, hfstar⟩, htrail_rest⟩) hok

-- ============================================================================
-- 10. ROOT INITIALIZATION & DECIDABLE TABLE CHECKER
-- ============================================================================

theorem init_consistent {n mZ mX maxCol cmtZ cctZ qmtZ cmtX W : Nat} {HX HZ : List (List Nat)}
    (ht : TablesMatch n mZ mX maxCol HX HZ cmtZ cctZ qmtZ cmtX)
    (hn : 0 < n) (hW : 0 < W)
    {v : Vec} (hv0 : v 0 = true) (hwt : hammingWeight n v ≤ W) :
    Consistent n mZ HZ v 1 ((Nat.shiftLeft 1 n) - 2) (getTable qmtZ mask128 128 0) (W - 1) := by
  have h1bit : ∀ q, (1 : Nat).testBit q = decide (q = 0) := by
    intro q
    have h := nat_shiftLeft_one_testBit 0 q
    have h0 : Nat.shiftLeft 1 0 = 1 := rfl
    rw [h0] at h
    rw [h]
    by_cases hq : q = 0
    · subst hq; rfl
    · have hne : (0 : Nat) ≠ q := Ne.symm hq
      simp [hq, hne]
  have hfbit : ∀ q, ((Nat.shiftLeft 1 n) - 2).testBit q = (decide (0 < q) && decide (q < n)) := by
    intro q
    have hpow : Nat.shiftLeft 1 n = 2 ^ n := by
      have : 1 <<< n = 1 * 2 ^ n := Nat.shiftLeft_eq 1 n
      simpa using this
    rw [hpow]
    have h2n : 2 ^ n ≥ 2 := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hn
      omega
    have hsub : 2 ^ n - 2 = (2 ^ (n - 1) - 1) * 2 := by
      have hpow2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
        have : n = (n - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
      omega
    cases q with
    | zero =>
      rw [Nat.testBit_zero, hsub]
      simp
    | succ q' =>
      rw [Nat.testBit_succ, hsub]
      have hdiv : ((2 ^ (n - 1) - 1) * 2) / 2 = 2 ^ (n - 1) - 1 := Nat.mul_div_cancel _ (by omega)
      rw [hdiv]
      -- (2^k - 1).testBit q' = decide (q' < k)
      have hall1 : ∀ k i, (2 ^ k - 1).testBit i = decide (i < k) := by
        intro k
        induction k with
        | zero => intro i; simp
        | succ k' ih =>
          intro i
          cases i with
          | zero =>
            rw [Nat.testBit_zero]
            have : 2 ^ (k' + 1) ≥ 2 := by
              have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.succ_pos k')
              omega
            have hpow_even : 2 ^ (k' + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
            have : (2 ^ (k' + 1) - 1) % 2 = 1 := by omega
            simp [this]
          | succ i' =>
            rw [Nat.testBit_succ]
            have hpow' : 2 ^ (k' + 1) = 2 ^ k' * 2 := Nat.pow_succ 2 k'
            have h2k : 2 ^ k' ≥ 1 := Nat.one_le_two_pow
            have hdiv' : (2 ^ (k' + 1) - 1) / 2 = 2 ^ k' - 1 := by
              have : 2 ^ (k' + 1) - 1 = (2 ^ k' - 1) * 2 + 1 := by omega
              rw [this]; omega
            rw [hdiv', ih i']
            have : (i' + 1 < k' + 1) ↔ (i' < k') := by omega
            simp [this]
      rw [hall1 (n - 1) q']
      have : (q' < n - 1) ↔ (q' + 1 < n) := by omega
      simp [this]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q _ hq; rw [h1bit] at hq; simp at hq; subst hq; exact hv0
  · intro q hq _
    cases q with
    | zero => left; rw [h1bit]; rfl
    | succ q' => right; rw [hfbit]; simp [hq]
  · intro q hq; rw [h1bit] at hq; simp at hq; subst hq; rw [hfbit]; rfl
  · intro q hq
    have hne : q ≠ 0 := by omega
    have hnlt : ¬(q < n) := by omega
    exact ⟨by rw [h1bit]; simp [hne], by rw [hfbit]; simp [hnlt]⟩
  · intro c hc
    rw [(ht.2.2.2.2.2.1 0 hn).2 c]
    simp only [hc, decide_true, Bool.true_and]
    have hmem : HZ.getD c [] ∈ HZ := by
      have : HZ.getD c [] = HZ[c]'(by rw [ht.1]; exact hc) := by simp [List.getD_eq_getElem?_getD, ht.1, hc]
      rw [this]; exact List.getElem_mem (by rw [ht.1]; exact hc)
    have hnd := (ht.2.2.1 _ hmem).1
    have hsingle : ∀ r : List Nat, r.Nodup → rowParity r (fun q => (1 : Nat).testBit q) = r.contains 0 := by
      intro r
      induction r with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hndr
        have hnd' := List.nodup_cons.mp hndr
        rw [rowParity_cons, ih hnd'.2, h1bit a]
        by_cases ha0 : a = 0
        · subst ha0
          have hna : as.contains 0 = false := by
            cases hca : as.contains 0 with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hca) hnd'.1
          rw [hna, List.contains_cons]; simp
        · have hne : (0 == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm ha0)
          rw [List.contains_cons, hne]; simp [ha0]
    exact (hsingle (HZ.getD c []) hnd).symm
  · intro c hc
    rw [(ht.2.2.2.2.2.1 0 hn).2 c]
    have hnlt : ¬(c < mZ) := by omega
    simp [hnlt]
  · have hstrict := hammingWeight_lt_of_imp_strict n
      (fun q => v q && ((Nat.shiftLeft 1 n) - 2).testBit q) v
      (fun q _ hq => by simp only [Bool.and_eq_true] at hq; exact hq.1)
      0 hn (by rw [hfbit]; simp) hv0
    omega

/-- Decidable `Bool` checker for `TablesMatch` (checked once per concrete code by `by decide`). -/
def isNodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && isNodupBool xs

theorem nodup_of_bool (l : List Nat) (h : isNodupBool l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold isNodupBool at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    apply List.nodup_cons.mpr
    constructor
    · intro hmem
      have hc := List.contains_iff_mem.mpr hmem
      rw [h.1] at hc; cases hc
    · exact ih h.2

def tablesMatchBool (n mZ mX maxCol : Nat) (HX HZ : List (List Nat))
    (cmtZ cctZ qmtZ cmtX : Nat) : Bool :=
  Nat.ble n 256 && Nat.ble mZ 128 &&
  Nat.beq HZ.length mZ && Nat.beq HX.length mX &&
  HZ.all (fun r => isNodupBool r && r.all (fun q => Nat.blt q n)) &&
  HX.all (fun h => isNodupBool h && Nat.ble h.length 6 && h.all (fun q => Nat.blt q n)) &&
  checkRangeBool mZ (fun c =>
    let row := HZ.getD c []
    let cm := getTable cmtZ mask256 256 c
    let cc := getTable cctZ mask54 54 c
    Nat.beq cm (rowMask row) &&
    row.all (fun q =>
      checkRangeBool 6 (fun i => !Nat.beq (Nat.land (Nat.shiftRight cc (9 * i)) 511) (q + 1)) == false) &&
    checkRangeBool 6 (fun i =>
      checkRangeBool 6 (fun j =>
        if Nat.blt i j && Nat.beq (Nat.land (Nat.shiftRight cc (9 * i)) 511) 0 then
          Nat.beq (Nat.land (Nat.shiftRight cc (9 * j)) 511) 0
        else true))) &&
  checkRangeBool n (fun q =>
    let qm := getTable qmtZ mask128 128 q
    Nat.ble (colCount HZ q) maxCol &&
    checkRangeBool 128 (fun c => (qm.testBit c) == (Nat.blt c mZ && (HZ.getD c []).contains q))) &&
  checkRangeBool mX (fun h =>
    let row := HX.getD h []
    let cm := getTable cmtX mask256 256 h
    Nat.beq cm (rowMask row))

theorem mask256_testBit_ge (x q : Nat) (hq : 256 ≤ q) : (Nat.land x mask256).testBit q = false := by
  rw [nat_land_testBit]
  have hlt : mask256 < 2 ^ q := by
    have h1 : mask256 < 2 ^ 256 := by decide
    have h2 : 2 ^ 256 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
    omega
  rw [Nat.testBit_lt_two_pow hlt]; simp

theorem mask128_testBit_ge (x c : Nat) (hc : 128 ≤ c) : (Nat.land x mask128).testBit c = false := by
  rw [nat_land_testBit]
  have hlt : mask128 < 2 ^ c := by
    have h1 : mask128 < 2 ^ 128 := by decide
    have h2 : 2 ^ 128 ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hc
    omega
  rw [Nat.testBit_lt_two_pow hlt]; simp

theorem tablesMatch_of_bool {n mZ mX maxCol : Nat} {HX HZ : List (List Nat)}
    {cmtZ cctZ qmtZ cmtX : Nat}
    (h : tablesMatchBool n mZ mX maxCol HX HZ cmtZ cctZ qmtZ cmtX = true) :
    TablesMatch n mZ mX maxCol HX HZ cmtZ cctZ qmtZ cmtX := by
  unfold tablesMatchBool at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hn256, hmZ128⟩, hlenZ⟩, hlenX⟩, hZok⟩, hXok⟩, hZtbl⟩, hQtbl⟩, hXtbl⟩
  have hZprop : ∀ r ∈ HZ, r.Nodup ∧ ∀ q ∈ r, q < n := by
    intro r hr
    have h1 := List.all_eq_true.mp hZok r hr
    simp only [Bool.and_eq_true] at h1
    exact ⟨nodup_of_bool r h1.1, fun q hq => by
      have := List.all_eq_true.mp h1.2 q hq; simpa [Nat.blt_eq] using this⟩
  have hXprop : ∀ r ∈ HX, r.Nodup ∧ r.length ≤ 6 ∧ ∀ q ∈ r, q < n := by
    intro r hr
    have h1 := List.all_eq_true.mp hXok r hr
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    exact ⟨nodup_of_bool r h1.1.1, h1.1.2, fun q hq => by
      have := List.all_eq_true.mp h1.2 q hq; simpa [Nat.blt_eq] using this⟩
  refine ⟨hlenZ, hlenX, hZprop, hXprop, ?_, ?_, ?_⟩
  · intro c hc
    have h1 := checkRangeBool_true mZ _ hZtbl c hc
    simp only [Bool.and_eq_true] at h1
    have hmemZ : HZ.getD c [] ∈ HZ := by
      have : HZ.getD c [] = HZ[c]'(by omega) := by simp [List.getD_eq_getElem?_getD, hlenZ, hc]
      rw [this]; exact List.getElem_mem (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro q
      have heq : getTable cmtZ mask256 256 c = rowMask (HZ.getD c []) := Nat.eq_of_beq_eq_true h1.1.1
      rw [heq, rowMask_testBit]
    · intro q hqin
      have hqmem := List.contains_iff_mem.mp hqin
      have hqex := List.all_eq_true.mp h1.1.2 q hqmem
      simp only [beq_iff_eq] at hqex
      by_cases hex : ∃ i, i < 6 ∧ Nat.land (Nat.shiftRight (getTable cctZ mask54 54 c) (9 * i)) 511 = q + 1
      · exact hex
      · exfalso
        have hall : checkRangeBool 6 (fun i => !Nat.beq (Nat.land (Nat.shiftRight (getTable cctZ mask54 54 c) (9 * i)) 511) (q + 1)) = true := by
          have haux : ∀ k, k ≤ 6 → checkRangeBool k (fun i => !Nat.beq (Nat.land (Nat.shiftRight (getTable cctZ mask54 54 c) (9 * i)) 511) (q + 1)) = true := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ k' ih =>
              intro hk
              simp only [checkRangeBool, Bool.and_eq_true, Bool.not_eq_true']
              exact ⟨nat_beq_false (fun heq => hex ⟨k', by omega, heq⟩), ih (by omega)⟩
          exact haux 6 (Nat.le_refl 6)
        rw [hall] at hqex; cases hqex
    · intro i j hij hj6 hi0
      have h2 := checkRangeBool_true 6 _ h1.2 i (by omega)
      have h3 := checkRangeBool_true 6 _ h2 j hj6
      have hblt : Nat.blt i j = true := Nat.blt_eq.mpr hij
      simp only [hblt, hi0, and_self, ↓reduceIte, Nat.beq_eq] at h3
      exact h3
  · intro q hq
    have h1 := checkRangeBool_true n _ hQtbl q hq
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    refine ⟨h1.1, fun c => ?_⟩
    by_cases hc128 : c < 128
    · have hceq := checkRangeBool_true 128 _ h1.2 c hc128
      have hceq' := beq_iff_eq.mp hceq
      have hblt : Nat.blt c mZ = decide (c < mZ) := by
        by_cases hlt : c < mZ
        · simp [Nat.blt_eq.mpr hlt, hlt]
        · have hf : Nat.blt c mZ = false := by
            cases hb : Nat.blt c mZ with
            | false => rfl
            | true => exact absurd (Nat.blt_eq.mp hb) hlt
          simp [hf, hlt]
      rw [hblt] at hceq'
      exact hceq'
    · rw [getTable, mask128_testBit_ge _ c (by omega)]
      have hcm : ¬(c < mZ) := by omega
      simp [hcm]
  · intro h hh q
    have h1 := checkRangeBool_true mX _ hXtbl h hh
    have heq : getTable cmtX mask256 256 h = rowMask (HX.getD h []) := Nat.eq_of_beq_eq_true h1
    rw [heq, rowMask_testBit]

-- ============================================================================
-- 11. DECIDABLE HELPERS FOR COMMUTATION & LOGICAL WITNESS CERTIFICATES
-- ============================================================================

def cssCommuteBool (HX HZ : List (List Nat)) : Bool :=
  HX.all (fun rx => HZ.all (fun rz => !rowParity rz (rowVec rx)))

theorem cssCommute_of_bool {HX HZ : List (List Nat)} (h : cssCommuteBool HX HZ = true) :
    CssCommute HX HZ := by
  intro rx hrx rz hrz
  have h1 := List.all_eq_true.mp h rx hrx
  have h2 := List.all_eq_true.mp h1 rz hrz
  simpa using h2

/-- Proves `¬ InRowSpace n H v` using a verified RREF basis `(B, pivs)` and ONE mismatch coordinate `q0 < n`. -/
theorem not_inRowSpace_of_rref_mismatch {n r : Nat} {H B : List (List Nat)} {pivs : List Nat}
    {coeffsB : List (List Bool)} {v : Vec}
    (hok : rrefWitnessOk n r H B pivs coeffsB = true)
    (q0 : Nat) (hq0 : q0 < n)
    (hneq : v q0 ≠ xorComb B (pivs.map (fun p => v p)) q0) :
    ¬ InRowSpace n H v := by
  intro ⟨cs, hcs, hveq⟩
  unfold rrefWitnessOk at hok
  simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hBr, hpr⟩, _⟩, hrrefB⟩, _⟩, hHinB⟩
  unfold isRrefBasisBool at hrrefB
  simp only [Bool.and_eq_true, Nat.beq_eq] at hrrefB
  rcases hrrefB with ⟨⟨_, hpivlt⟩, hpivmat⟩
  have hH_in_B : ∀ h ∈ H, InRowSpace n B (rowVec h) := by
    intro h hh
    have h1 := List.all_eq_true.mp hHinB h hh
    simp only [Nat.beq_eq] at h1
    have hchlen : (pivs.map (fun p => h.contains p)).length = B.length := by simp [hBr, hpr]
    refine ⟨pivs.map (fun p => h.contains p), hchlen, fun q _ => ?_⟩
    have htb := congrArg (fun x => x.testBit q) h1
    rw [rowMask_testBit, xorCombMask_testBit B _ q hchlen] at htb
    exact htb
  have hrref_prop : ∀ i j, i < B.length → j < pivs.length →
      (B.getD i []).contains (pivs.getD j 0) = decide (i = j) := by
    intro i j hi hj
    have h1 := checkRangeBool_true B.length _ hpivmat i hi
    have h2 := checkRangeBool_true pivs.length _ h1 j hj
    simp only [beq_iff_eq] at h2
    by_cases hij : i = j
    · subst hij; rw [Nat.beq_refl i] at h2; simp only [decide_true]; exact h2
    · have hb : Nat.beq i j = false := nat_beq_false hij
      rw [hb] at h2; simp only [hij, decide_false]; exact h2
  rcases xorComb_inRowSpace hH_in_B cs hcs with ⟨cb, hcbl, hcbeq⟩
  have hcb_eq : cb = pivs.map (fun p => v p) := by
    apply list_eq_of_getD false cb (pivs.map (fun p => v p)) (by simp [hcbl, hBr, hpr])
    intro j hj
    have hj' : j < pivs.length := by omega
    have hpj_mem : pivs.getD j 0 ∈ pivs := by
      have : pivs.getD j 0 = pivs[j] := by simp [List.getD_eq_getElem?_getD, hj']
      rw [this]; exact List.getElem_mem hj'
    have hpj_lt : pivs.getD j 0 < n := by
      have := List.all_eq_true.mp hpivlt (pivs.getD j 0) hpj_mem
      simpa [Nat.blt_eq] using this
    have hp1 := xorComb_at_pivot B pivs cb (by omega) hcbl hrref_prop j hj'
    have hv1 := hveq (pivs.getD j 0) hpj_lt
    have hv2 := hcbeq (pivs.getD j 0) hpj_lt
    have hmap : (pivs.map (fun p => v p)).getD j false = v (pivs.getD j 0) := by
      simp [List.getD_eq_getElem?_getD, hj']
    rw [hmap, hv1, hv2, hp1]
  apply hneq
  rw [← hcb_eq, hveq q0 hq0, hcbeq q0 hq0]

/-- End-to-end exact distance theorem for a transitive, odd-column-weight, ZX-dual CSS code!
    Combines:
    - `min_weight_stab_min`
    - `transitive_anchor_reduction`
    - `ker_even_weight`
    - `init_consistent` + `replayLoop_sound`
    - `zx_duality_distance` -/
theorem css_exact_distance_of_stream
    {n mZ mX maxCol cmtZ cctZ qmtZ cmtX W fuel : Nat}
    {HX HZ : List (List Nat)}
    {gens : List PermData} {words : List (List Nat)} {zx : PermData}
    {stream : List Nat}
    (hn : 0 < n) (hW : 0 < W) (hWeven : W % 2 = 0)
    (hcomm : CssCommute HX HZ)
    (ht : TablesMatch n mZ mX maxCol HX HZ cmtZ cctZ qmtZ cmtX)
    (hoddZ : ∀ q, q < n → colCount HZ q % 2 = 1)
    (hgens : ∀ p ∈ gens, IsPerm n p.f p.finv ∧ PreservesRows n p.f HX HX ∧ PreservesRows n p.f HZ HZ)
    (htrans : ∀ q, q < n → applyWordIdx gens (words.getD q []) 0 = q)
    (hzx : IsPerm n zx.f zx.finv ∧ PreservesRows n zx.f HX HZ ∧ PreservesRows n zx.f HZ HX)
    (hreplay : (replayLoop mZ mX maxCol cmtZ cctZ qmtZ cmtX fuel 0 0 1 ((Nat.shiftLeft 1 n) - 2)
                  (getTable qmtZ mask128 128 0) (W - 1) 0 0 stream).isOk = true) :
    (∀ v : Vec, IsLogical n HX HZ v → W + 2 ≤ hammingWeight n v) ∧
    (∀ v : Vec, IsLogical n HZ HX v → W + 2 ≤ hammingWeight n v) := by
  have hndX : ∀ r ∈ HX, r.Nodup := fun r hr => (ht.2.2.2.1 r hr).1
  have hltX : ∀ r ∈ HX, ∀ q ∈ r, q < n := fun r hr => (ht.2.2.2.1 r hr).2.2
  have hndZ : ∀ r ∈ HZ, r.Nodup := fun r hr => (ht.2.2.1 r hr).1
  have hltZ : ∀ r ∈ HZ, ∀ q ∈ r, q < n := fun r hr => (ht.2.2.1 r hr).2
  have hdX : ∀ v : Vec, IsLogical n HX HZ v → W + 2 ≤ hammingWeight n v := by
    intro v hL
    by_cases hge : W + 2 ≤ hammingWeight n v
    · exact hge
    · exfalso
      have hev := ker_even_weight hndZ hltZ hoddZ hL.1
      have hleW : hammingWeight n v ≤ W := by omega
      rcases min_weight_stab_min hcomm hndX hltX (hammingWeight n v) v hL rfl hleW with
        ⟨vstar, hLstar, hwtstar, hsmstar⟩
      rcases transitive_anchor_reduction hndX hltX hndZ hltZ hgens htrans hLstar hsmstar with
        ⟨u, huL, husm, huwt, hu0⟩
      have hcon := init_consistent ht hn hW hu0 (by omega)
      exact replayLoop_sound ht huL.1 husm fuel 0 0 1 ((Nat.shiftLeft 1 n) - 2)
        (getTable qmtZ mask128 128 0) (W - 1) 0 0 stream hcon (Or.inl rfl) hreplay
  exact ⟨hdX, zx_duality_distance hzx.1 hndX hltX hndZ hltZ hzx.2.1 hzx.2.2 hdX⟩

/-- Two-orbit automorphism anchor reduction for general Bivariate Bicycle codes `[[2lm, k, d]]`:
    if every qubit `q < n` is reachable from anchor `0` or anchor `a1` under `gens`,
    then any stabilizer-minimal logical `v` yields an equal-weight one with `u 0 = true` or `u a1 = true`. -/
theorem two_orbit_anchor_reduction {n a1 : Nat} {HX HZ : List (List Nat)}
    {gens : List PermData} {words : List (List Nat)}
    (hndX : ∀ r ∈ HX, r.Nodup) (hltX : ∀ r ∈ HX, ∀ q ∈ r, q < n)
    (hndZ : ∀ r ∈ HZ, r.Nodup) (hltZ : ∀ r ∈ HZ, ∀ q ∈ r, q < n)
    (hgens : ∀ p ∈ gens, IsPerm n p.f p.finv ∧ PreservesRows n p.f HX HX ∧ PreservesRows n p.f HZ HZ)
    (horb : ∀ q, q < n → applyWordIdx gens (words.getD q []) 0 = q ∨ applyWordIdx gens (words.getD q []) a1 = q)
    {v : Vec} (hL : IsLogical n HX HZ v) (hsm : StabMin HX v) :
    (∃ u : Vec, IsLogical n HX HZ u ∧ StabMin HX u ∧ hammingWeight n u = hammingWeight n v ∧ u 0 = true) ∨
    (∃ u : Vec, IsLogical n HX HZ u ∧ StabMin HX u ∧ hammingWeight n u = hammingWeight n v ∧ u a1 = true) := by
  rcases logical_nonzero hL with ⟨q, hq, hvq⟩
  let w := words.getD q []
  let u := applyWordVec gens w v
  rcases applyWordVec_preserves hndX hltX hndZ hltZ hgens w hL hsm with ⟨huL, husm, huwt⟩
  rcases horb q hq with h0 | h1
  · left; exact ⟨u, huL, husm, huwt, by unfold u; rw [applyWordVec_eval, h0, hvq]⟩
  · right; exact ⟨u, huL, husm, huwt, by unfold u; rw [applyWordVec_eval, h1, hvq]⟩

/-- End-to-end exact distance theorem for a 2-orbit, odd-column-weight, ZX-dual CSS code
    (such as general Bivariate Bicycle codes `[[90, 8, 10]]` and `[[108, 8, 10]]`).
    Orbit 0 (`0 ↦ q`) is refuted directly on `(HX, HZ)` via `stream0`;
    Orbit 1 (`a1 ↦ q`) is mapped to qubit 0 via a verified qubit-swap permutation `swapA`
    (`swapA.f 0 = a1`) onto `(HX1, HZ1)` and refuted via `stream1`. -/
theorem css_exact_distance_of_two_streams
    {n a1 mZ mX maxCol cmtZ0 cctZ0 qmtZ0 cmtX0 cmtZ1 cctZ1 qmtZ1 cmtX1 W fuel : Nat}
    {HX HZ HX1 HZ1 : List (List Nat)}
    {gens : List PermData} {words : List (List Nat)} {swapA zx : PermData}
    {stream0 stream1 : List Nat}
    (hn : 0 < n) (hW : 0 < W) (hWeven : W % 2 = 0)
    (hcomm : CssCommute HX HZ)
    (ht0 : TablesMatch n mZ mX maxCol HX HZ cmtZ0 cctZ0 qmtZ0 cmtX0)
    (ht1 : TablesMatch n mZ mX maxCol HX1 HZ1 cmtZ1 cctZ1 qmtZ1 cmtX1)
    (hoddZ : ∀ q, q < n → colCount HZ q % 2 = 1)
    (hgens : ∀ p ∈ gens, IsPerm n p.f p.finv ∧ PreservesRows n p.f HX HX ∧ PreservesRows n p.f HZ HZ)
    (horb : ∀ q, q < n → applyWordIdx gens (words.getD q []) 0 = q ∨ applyWordIdx gens (words.getD q []) a1 = q)
    (hswap : IsPerm n swapA.f swapA.finv ∧ PreservesRows n swapA.f HX HX1 ∧ PreservesRows n swapA.f HZ HZ1 ∧ swapA.f 0 = a1)
    (hzx : IsPerm n zx.f zx.finv ∧ PreservesRows n zx.f HX HZ ∧ PreservesRows n zx.f HZ HX)
    (hreplay0 : (replayLoop mZ mX maxCol cmtZ0 cctZ0 qmtZ0 cmtX0 fuel 0 0 1 ((Nat.shiftLeft 1 n) - 2)
                   (getTable qmtZ0 mask128 128 0) (W - 1) 0 0 stream0).isOk = true)
    (hreplay1 : (replayLoop mZ mX maxCol cmtZ1 cctZ1 qmtZ1 cmtX1 fuel 0 0 1 ((Nat.shiftLeft 1 n) - 2)
                   (getTable qmtZ1 mask128 128 0) (W - 1) 0 0 stream1).isOk = true) :
    (∀ v : Vec, IsLogical n HX HZ v → W + 2 ≤ hammingWeight n v) ∧
    (∀ v : Vec, IsLogical n HZ HX v → W + 2 ≤ hammingWeight n v) := by
  have hndX : ∀ r ∈ HX, r.Nodup := fun r hr => (ht0.2.2.2.1 r hr).1
  have hltX : ∀ r ∈ HX, ∀ q ∈ r, q < n := fun r hr => (ht0.2.2.2.1 r hr).2.2
  have hndZ : ∀ r ∈ HZ, r.Nodup := fun r hr => (ht0.2.2.1 r hr).1
  have hltZ : ∀ r ∈ HZ, ∀ q ∈ r, q < n := fun r hr => (ht0.2.2.1 r hr).2
  have hndX1 : ∀ r ∈ HX1, r.Nodup := fun r hr => (ht1.2.2.2.1 r hr).1
  have hltX1 : ∀ r ∈ HX1, ∀ q ∈ r, q < n := fun r hr => (ht1.2.2.2.1 r hr).2.2
  have hndZ1 : ∀ r ∈ HZ1, r.Nodup := fun r hr => (ht1.2.2.1 r hr).1
  have hltZ1 : ∀ r ∈ HZ1, ∀ q ∈ r, q < n := fun r hr => (ht1.2.2.1 r hr).2
  have hdX : ∀ v : Vec, IsLogical n HX HZ v → W + 2 ≤ hammingWeight n v := by
    intro v hL
    by_cases hge : W + 2 ≤ hammingWeight n v
    · exact hge
    · exfalso
      have hev := ker_even_weight hndZ hltZ hoddZ hL.1
      have hleW : hammingWeight n v ≤ W := by omega
      rcases min_weight_stab_min hcomm hndX hltX (hammingWeight n v) v hL rfl hleW with
        ⟨vstar, hLstar, hwtstar, hsmstar⟩
      rcases two_orbit_anchor_reduction hndX hltX hndZ hltZ hgens horb hLstar hsmstar with
        ⟨u, huL, husm, huwt, hu0⟩ | ⟨u, huL, husm, huwt, hua1⟩
      · have hcon := init_consistent ht0 hn hW hu0 (by omega)
        exact replayLoop_sound ht0 huL.1 husm fuel 0 0 1 ((Nat.shiftLeft 1 n) - 2)
          (getTable qmtZ0 mask128 128 0) (W - 1) 0 0 stream0 hcon (Or.inl rfl) hreplay0
      · let u' := pullback swapA.f u
        have hu'L : IsLogical n HX1 HZ1 u' :=
          pullback_preserves_logical hswap.1 hndZ hltZ hndZ1 hltZ1 hswap.2.2.1 hswap.2.1 huL
        have hu'sm : StabMin HX1 u' :=
          pullback_stabMin hswap.1 hndX hltX hndX1 hltX1 hswap.2.1 husm
        have hu'wt : hammingWeight n u' = hammingWeight n u := hammingWeight_pullback hswap.1 u
        have hu'0 : u' 0 = true := by unfold u' pullback; rw [hswap.2.2.2]; exact hua1
        have hcon1 := init_consistent ht1 hn hW hu'0 (by omega)
        exact replayLoop_sound ht1 hu'L.1 hu'sm fuel 0 0 1 ((Nat.shiftLeft 1 n) - 2)
          (getTable qmtZ1 mask128 128 0) (W - 1) 0 0 stream1 hcon1 (Or.inl rfl) hreplay1
  exact ⟨hdX, zx_duality_distance hzx.1 hndX hltX hndZ hltZ hzx.2.1 hzx.2.2 hdX⟩

end QldpcFormal
