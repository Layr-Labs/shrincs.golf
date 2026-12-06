import ShrincsGolfCandidate.F139_2846.Spec

/-! Canonical serialization of the radix-139 signature. -/

namespace ShrincsGolfCandidate.F139_2846.Wire

open ShrincsGolf
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Simplex
open ShrincsGolfCandidate.F139_2846.Spec
open scoped BigOperators

set_option maxRecDepth 8192
set_option exponentiation.threshold 3000
set_option linter.unusedSimpArgs false

def packChunks (w k : Nat) (f : Fin k → BitVec w) : BitVec (w * k) :=
  BitVec.ofNat (w * k) (∑ i : Fin k, (f i).toNat * 2 ^ (w * i.val))

private theorem sum_chunks_lt (w k : Nat) (f : Fin k → BitVec w) :
    (∑ i : Fin k, (f i).toNat * 2 ^ (w * i.val)) < 2 ^ (w * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i => f i.castSucc)
    have h2 : (f (Fin.last k)).toNat + 1 ≤ 2 ^ w := (f (Fin.last k)).isLt
    have h3 : ((f (Fin.last k)).toNat + 1) * 2 ^ (w * k) ≤ 2 ^ w * 2 ^ (w * k) :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    have hpow : 2 ^ w * 2 ^ (w * k) = 2 ^ (w * (k + 1)) := by rw [← pow_add]; congr 1; ring
    omega

theorem extractChunk_packChunks {w k : Nat} (f : Fin k → BitVec w) (j : Fin k) :
    (packChunks w k f).extractLsb' (w * j.val) w = f j := by
  apply BitVec.eq_of_toNat_eq
  simp only [packChunks, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (sum_chunks_lt w k f)]
  have hsplit :
      (∑ i : Fin k, (f i).toNat * 2 ^ (w * i.val)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) +
      (f j).toNat * 2 ^ (w * j.val) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), (f i).toNat * 2 ^ (w * i.val)) := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin k => i.val < j.val)) {j} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj2 : Disjoint ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j})
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hunion :
        ((Finset.univ.filter (fun i : Fin k => i.val < j.val)) ∪ {j}) ∪
        (Finset.univ.filter (fun i : Fin k => j.val < i.val)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val j.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlow :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) <
      2 ^ (w * j.val) := by
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) =
        ∑ i : Fin j.val, (f ⟨i.val, by omega⟩).toNat * 2 ^ (w * i.val) := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]; exact sum_chunks_lt w j.val (fun i => f ⟨i.val, by omega⟩)
  have hhigh :
      ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), (f i).toNat * 2 ^ (w * i.val)) =
        q * 2 ^ (w * (j.val + 1)) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
      (f i).toNat * 2 ^ (w * (i.val - (j.val + 1))), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]; congr 2
    rw [← Nat.mul_add, Nat.sub_add_cancel hij]
  obtain ⟨q, hq⟩ := hhigh
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)
  have hpow1 : 2 ^ (w * (j.val + 1)) = 2 ^ w * 2 ^ (w * j.val) := by rw [← pow_add]; congr 1; ring
  rw [hpow1, show lo + (f j).toNat * 2 ^ (w * j.val) + q * (2 ^ w * 2 ^ (w * j.val)) =
      lo + ((f j).toNat + q * 2 ^ w) * 2 ^ (w * j.val) by ring]
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (f j).isLt]

theorem packChunks_extractChunk {w k : Nat} (hw : 0 < w) (b : BitVec (w * k)) :
    packChunks w k (fun i : Fin k => b.extractLsb' (w * i.val) w) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro idx hidx
  let j : Fin k := ⟨idx / w, Nat.div_lt_of_lt_mul hidx⟩
  let r := idx % w
  have hr : r < w := Nat.mod_lt _ hw
  have hdm : w * j.val + r = idx := Nat.div_add_mod idx w
  have h1 := extractChunk_packChunks (fun i : Fin k => b.extractLsb' (w * i.val) w) j
  have h2 := congrArg (fun v : BitVec w => v.getLsbD r) h1
  simpa only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and, hdm] using h2

def sigChainNode (s : Sig) (i : Fin N_CHAIN) : NodeC :=
  if h0 : i.val < 4 then s.bgs0 ⟨i.val, h0⟩
  else if h1 : i.val < 20 then s.bgsHi ⟨(i.val - 4) / 4, by omega⟩ ⟨(i.val - 4) % 4, Nat.mod_lt _ (by decide)⟩
  else if h2 : i.val = 20 then s.bgs5.guard
  else if h3 : i.val < 25 then s.bgs5.edges ⟨i.val - 21, by omega⟩
  else if h4 : i.val < 45 then s.bgsLo ⟨(i.val - 25) / 4, by omega⟩ ⟨(i.val - 25) % 4, Nat.mod_lt _ (by decide)⟩
  else if h5 : i.val = 45 then s.bgsL.guard
  else if h6 : i.val < 49 then s.bgsL.edges ⟨i.val - 46, by omega⟩
  else if h7 : i.val = 49 then s.uPath0
  else if h8 : i.val < 73 then (s.ht 0).wots ⟨i.val - 50, by change i.val - 50 < 23; omega⟩
  else if h9 : i.val < 95 then (s.ht 1).wots ⟨i.val - 73, by change i.val - 73 < 22; omega⟩
  else if h10 : i.val < 116 then (s.ht 2).wots ⟨i.val - 95, by change i.val - 95 < 21; omega⟩
  else (s.ht 3).wots ⟨i.val - 116, by
    have hi : i.val < 136 := i.isLt
    change i.val - 116 < 20
    omega⟩

def sigMerkleNode (s : Sig) (j : Fin N_MERKLE) : NodeM :=
  if h0 : j.val < 4 then s.uPath ⟨j.val, h0⟩
  else if h1 : j.val < 13 then (s.ht 0).auth ⟨j.val - 4, by change j.val - 4 < 9; omega⟩
  else if h2 : j.val < 22 then (s.ht 1).auth ⟨j.val - 13, by change j.val - 13 < 9; omega⟩
  else if h3 : j.val < 30 then (s.ht 2).auth ⟨j.val - 22, by change j.val - 22 < 8; omega⟩
  else (s.ht 3).auth ⟨j.val - 30, by
    have hj : j.val < 36 := j.isLt
    change j.val - 30 < 6
    omega⟩

structure Parts where
  chains : Fin N_CHAIN → NodeC
  merkles : Fin N_MERKLE → NodeM
  salt : Salt
  authQuot : (l : Fin 4) → Fin (qAuthCap l)
  topQuot : Fin qTopCap
  ctr : Fin 4 → Nat

def sigParts (s : Sig) : Parts :=
  ⟨sigChainNode s, sigMerkleNode s, s.salt, fun l => (s.ht l).authQuot,
    s.topQuot, fun l => (s.ht l).ctr⟩

def sigFromParts (p : Parts) (valid : Bool) : Sig where
  uPath0 := p.chains 49
  uPath i := p.merkles ⟨i.val, by have := i.isLt; change _ < 36; omega⟩
  bgs0 d := p.chains ⟨d.val, by have := d.isLt; change _ < 136; omega⟩
  bgsHi r d := p.chains ⟨4 + 4 * r.val + d.val, by
    have := r.isLt; have := d.isLt; change _ < 136; omega⟩
  bgs5 :=
    { guard := p.chains 20
      edges := fun d => p.chains ⟨21 + d.val, by have := d.isLt; change _ < 136; omega⟩ }
  bgsLo r d := p.chains ⟨25 + 4 * r.val + d.val, by
    have := r.isLt; have := d.isLt; change _ < 136; omega⟩
  bgsL :=
    { guard := p.chains 45
      edges := fun d => p.chains ⟨46 + d.val, by have := d.isLt; change _ < 136; omega⟩ }
  salt := p.salt
  ht :=
    let mk (l : Fin 4) (cStart aStart : Nat) (hc : cStart + htL l ≤ 136)
        (ha : aStart + authCount l ≤ 36) : HtLayerSig l :=
      { wots := fun c => p.chains ⟨cStart + c.val, by have := c.isLt; change _ < 136; omega⟩
        auth := fun j => p.merkles ⟨aStart + j.val, by have := j.isLt; change _ < 36; omega⟩
        authQuot := p.authQuot l
        ctr := p.ctr l }
    fun l => match l with
      | ⟨0, _⟩ => mk 0 50 4 (by decide) (by decide)
      | ⟨1, _⟩ => mk 1 73 13 (by decide) (by decide)
      | ⟨2, _⟩ => mk 2 95 22 (by decide) (by decide)
      | ⟨3, _⟩ => mk 3 116 30 (by decide) (by decide)
  topQuot := p.topQuot
  validTail := valid

set_option maxHeartbeats 1500000 in
theorem sigParts_sigFromParts (p : Parts) (v : Bool) : sigParts (sigFromParts p v) = p := by
  cases p
  unfold sigParts
  congr 1
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

private theorem htLayer_ext {l : Fin 4} {x y : HtLayerSig l}
    (hw : x.wots = y.wots) (ha : x.auth = y.auth)
    (hq : x.authQuot = y.authQuot) (hc : x.ctr = y.ctr) : x = y := by
  cases x
  cases y
  cases hw
  cases ha
  cases hq
  cases hc
  rfl

set_option maxHeartbeats 1500000 in
theorem sigFromParts_sigParts (s : Sig) : sigFromParts (sigParts s) s.validTail = s := by
  cases s with
  | mk bgs salt ht q valid =>
    cases bgs
    unfold sigParts sigFromParts
    congr 1
    · congr 1
      · funext i
        fin_cases i <;> rfl
      · funext i
        fin_cases i <;> rfl
      · funext i j
        fin_cases i <;> fin_cases j <;> rfl
      · congr 1
        funext i
        fin_cases i <;> rfl
      · funext i j
        fin_cases i <;> fin_cases j <;> rfl
      · congr 1
        funext i
        fin_cases i <;> rfl
    · funext l
      fin_cases l <;> apply htLayer_ext
      all_goals first | rfl | (funext i; fin_cases i <;> rfl)

private def nodeLoC (n : NodeC) : BitVec 120 :=
  BitVec.ofNat 120 (n.1.toNat + 2 ^ 64 * (n.2.1.toNat % 2 ^ 56))

private def nodeLoM (n : NodeM) : BitVec 120 :=
  BitVec.ofNat 120 (n.1.toNat + 2 ^ 64 * n.2.1.toNat)

private def nodeBit (n : NodeC) : BitVec 1 := n.2.1.extractLsb' 56 1

private def fromChain (low : BitVec 120) (hi : BitVec 1) (d : Fin 139) : NodeC :=
  (low.extractLsb' 0 64, BitVec.ofNat 57 (low.toNat / 2 ^ 64 + 2 ^ 56 * hi.toNat), d)

private def fromMerkle (low : BitVec 120) (d : Fin 139) : NodeM :=
  (low.extractLsb' 0 64, low.extractLsb' 64 56, d)

private theorem fromChain_parts (n : NodeC) : fromChain (nodeLoC n) (nodeBit n) n.2.2 = n := by
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_)
    (Prod.ext (BitVec.eq_of_toNat_eq ?_) rfl)
  all_goals
    simp only [fromChain, nodeLoC, nodeBit, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
    have := n.1.isLt
    have := n.2.1.isLt
    omega

private theorem fromMerkle_parts (n : NodeM) : fromMerkle (nodeLoM n) n.2.2 = n := by
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_)
    (Prod.ext (BitVec.eq_of_toNat_eq ?_) rfl)
  all_goals
    simp only [fromMerkle, nodeLoM, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
    have := n.1.isLt
    have := n.2.1.isLt
    omega

private theorem nodeLoC_fromChain (x : BitVec 120) (b : BitVec 1) (d : Fin 139) :
    nodeLoC (fromChain x b d) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [nodeLoC, fromChain, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
  have := x.isLt
  have := b.isLt
  omega

private theorem nodeBit_fromChain (x : BitVec 120) (b : BitVec 1) (d : Fin 139) :
    nodeBit (fromChain x b d) = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [nodeBit, fromChain, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  have := b.isLt
  omega

private theorem nodeLoM_fromMerkle (x : BitVec 120) (d : Fin 139) :
    nodeLoM (fromMerkle x d) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [nodeLoM, fromMerkle, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one]
  have := x.isLt
  omega

private def partDigit (p : Parts) (i : Fin 173) : Fin 139 :=
  if h : i.val < 136 then (p.chains ⟨i.val, h⟩).2.2
  else if h' : i.val < 172 then (p.merkles ⟨i.val - 136, by change _ < 36; omega⟩).2.2
  else p.salt.2.2

private def qHigh (l : Fin 4) (q : Fin (qAuthCap l)) : Fin (hiAuthCap l) :=
  ⟨q.val / 2 ^ 96, by
    have hb := q.isLt
    fin_cases l <;> simp only [hiAuthCap, qAuthCap, M_A, htT] at * <;> omega⟩

private def topHigh (q : Fin qTopCap) : Fin hiTopCap :=
  ⟨q.val / 2 ^ 96, by
    have hb := q.isLt
    simp only [qTopCap, M_TOP, M_A, K_bf, BgsCode.BGS_T_MSG, hiTopCap] at *
    omega⟩

private def qLow (q : Nat) : BitVec 96 := BitVec.ofNat 96 q

private def fullQuot (lo : BitVec 96) (hi : Nat) : Nat := lo.toNat + 2 ^ 96 * hi

private theorem fullQuot_split (x : Nat) : fullQuot (qLow x) (x / 2 ^ 96) = x := by
  simp only [fullQuot, qLow, BitVec.toNat_ofNat]
  exact Nat.mod_add_div x _

private theorem qLow_fullQuot (lo : BitVec 96) (hi : Nat) :
    qLow (fullQuot lo hi) = lo := by
  apply BitVec.eq_of_toNat_eq
  simp only [qLow, fullQuot, BitVec.toNat_ofNat]
  have := lo.isLt
  omega

private theorem fullQuot_high (lo : BitVec 96) (hi : Nat) :
    fullQuot lo hi / 2 ^ 96 = hi := by
  unfold fullQuot
  have := lo.isLt
  omega

private def chunks120 {k : Nat} (x : BitVec (120 * k)) (i : Fin k) : BitVec 120 :=
  x.extractLsb' (120 * i.val) 120

private def lowAuth (p : Parts) (i : Fin 5) : BitVec 96 :=
  if h : i.val < 4 then qLow (p.authQuot ⟨i.val, h⟩).val else qLow p.topQuot.val

private def qOf (q : Simplex4) : Fin 4 → Nat
  | 0 => q.q0
  | 1 => q.q1
  | 2 => q.q2
  | 3 => q.q3

private def remainders (r0 r1 r2 r3 : Nat) : Fin 4 → Nat
  | 0 => r0
  | 1 => r1
  | 2 => r2
  | 3 => r3

private def simplexOf (p : Parts)
    (h : p.ctr 0 / step 0 + p.ctr 1 / step 1 + p.ctr 2 / step 2 + p.ctr 3 / step 3 ≤ Kq) : Simplex4 :=
  ⟨p.ctr 0 / step 0, p.ctr 1 / step 1, p.ctr 2 / step 2, p.ctr 3 / step 3, h⟩

private def encodedTail (p : Parts)
    (h : p.ctr 0 / step 0 + p.ctr 1 / step 1 + p.ctr 2 / step 2 + p.ctr 3 / step 3 ≤ Kq) :
    WireLayout.Tail :=
  let rem (l : Fin 4) : Fin (step l) := ⟨p.ctr l % step l, Nat.mod_lt _ (step_pos l)⟩
  let digits : Fin (139 ^ 173) :=
    ⟨WireLayout.pack139Nat 173 (partDigit p), WireLayout.pack139Nat_lt 173 (partDigit p)⟩
  (digits, (nodeBit p.salt).toFin, qHigh 0 (p.authQuot 0), qHigh 1 (p.authQuot 1),
    qHigh 2 (p.authQuot 2), qHigh 3 (p.authQuot 3), topHigh p.topQuot,
    rem 0, rem 1, rem 2, rem 3, rankSimplex4 (simplexOf p h), ())

private def encodeParts (p : Parts)
    (h : p.ctr 0 / step 0 + p.ctr 1 / step 1 + p.ctr 2 / step 2 + p.ctr 3 / step 3 ≤ Kq) :
    WireLayout.Regions :=
  { chainLo := packChunks 120 136 (fun i => nodeLoC (p.chains i))
    merkleLo := packChunks 120 36 (fun i => nodeLoM (p.merkles i))
    saltLo := nodeLoC p.salt
    chainBit120 := packChunks 1 136 (fun i => nodeBit (p.chains i))
    carriedLo := packChunks 96 5 (lowAuth p)
    tail := WireLayout.packTail (encodedTail p h) }

private def readParts (r : WireLayout.Regions) (tail : WireLayout.Tail) : Option Parts := do
  let (digits, saltBit, hi0, hi1, hi2, hi3, ht, r0, r1, r2, r3, simplex, ()) := tail
  let digit (i : Fin 173) : Fin 139 :=
    ⟨digits.val / 139 ^ i.val % 139, Nat.mod_lt _ (by decide)⟩
  let full (i : Fin 5) (hi : Nat) := fullQuot (r.carriedLo.extractLsb' (96 * i.val) 96) hi
  let q0 := full 0 hi0.val
  let q1 := full 1 hi1.val
  let q2 := full 2 hi2.val
  let q3 := full 3 hi3.val
  let qt := full 4 ht.val
  if h : q0 < qAuthCap 0 ∧ q1 < qAuthCap 1 ∧ q2 < qAuthCap 2 ∧ q3 < qAuthCap 3 ∧ qt < qTopCap then
    let authQuot : (l : Fin 4) → Fin (qAuthCap l)
      | 0 => ⟨q0, h.1⟩
      | 1 => ⟨q1, h.2.1⟩
      | 2 => ⟨q2, h.2.2.1⟩
      | 3 => ⟨q3, h.2.2.2.1⟩
    let q := unrankSimplex4 simplex
    let rem : Fin 4 → Nat := remainders r0.val r1.val r2.val r3.val
    pure
      { chains := fun i => fromChain (chunks120 r.chainLo i) (r.chainBit120.extractLsb' i.val 1)
          (digit ⟨i.val, by have hi : i.val < 136 := i.isLt; omega⟩)
        merkles := fun i => fromMerkle (chunks120 r.merkleLo i)
          (digit ⟨136 + i.val, by have hi : i.val < 36 := i.isLt; omega⟩)
        salt := fromChain r.saltLo (BitVec.ofFin saltBit) (digit 172)
        authQuot
        topQuot := ⟨qt, h.2.2.2.2⟩
        ctr := fun l => qOf q l * step l + rem l }
  else none

private def decodeParts (r : WireLayout.Regions) : Option Parts :=
  (WireLayout.parseTail r.tail).bind (readParts r)

private theorem extractBit_packChunks (f : Fin 136 → BitVec 1) (i : Fin 136) :
    (packChunks 1 136 f).extractLsb' i.val 1 = f i := by
  simpa only [one_mul] using extractChunk_packChunks f i

private theorem readParts_bound (r : WireLayout.Regions) (t : WireLayout.Tail) (p : Parts)
    (h : readParts r t = some p) :
    p.ctr 0 / step 0 + p.ctr 1 / step 1 + p.ctr 2 / step 2 + p.ctr 3 / step 3 ≤ Kq := by
  rcases t with ⟨_, _, _, _, _, _, _, r0, r1, r2, r3, simplex, ⟨⟩⟩
  unfold readParts at h
  dsimp only at h
  split at h
  · have he := Option.some.inj h
    subst p
    have h0 := r0.isLt
    have h1 := r1.isLt
    have h2 := r2.isLt
    have h3 := r3.isLt
    have hq := (unrankSimplex4 simplex).bound
    simp only [qOf, remainders]
    have divEq (q n m : Nat) (hm : 0 < m) (hn : n < m) : (q * m + n) / m = q := by
      rw [Nat.mul_comm q m, Nat.mul_add_div hm, Nat.div_eq_of_lt hn, Nat.add_zero]
    rw [divEq _ _ _ (step_pos 0) h0, divEq _ _ _ (step_pos 1) h1,
      divEq _ _ _ (step_pos 2) h2, divEq _ _ _ (step_pos 3) h3]
    exact hq
  · contradiction

private theorem decodeParts_bound (r : WireLayout.Regions) (p : Parts)
    (h : decodeParts r = some p) :
    p.ctr 0 / step 0 + p.ctr 1 / step 1 + p.ctr 2 / step 2 + p.ctr 3 / step 3 ≤ Kq := by
  unfold decodeParts at h
  cases ht : WireLayout.parseTail r.tail with
  | none => simp [ht] at h
  | some t => exact readParts_bound r t p (by simpa only [ht, Option.bind_some] using h)

set_option maxHeartbeats 1500000 in
private theorem decodeParts_encodeParts (p : Parts)
    (h : p.ctr 0 / step 0 + p.ctr 1 / step 1 + p.ctr 2 / step 2 + p.ctr 3 / step 3 ≤ Kq) :
    decodeParts (encodeParts p h) = some p := by
  have hdigit (i : Fin 173) :
      (⟨WireLayout.pack139Nat 173 (partDigit p) / 139 ^ i.val % 139,
        Nat.mod_lt _ (by decide)⟩ : Fin 139) = partDigit p i :=
    Fin.ext (WireLayout.unpack139_pack139Nat 173 (partDigit p) i)
  have hf (l : Fin 4) :
      fullQuot (lowAuth p ⟨l.val, by omega⟩)
        (qHigh l (p.authQuot l)).val = (p.authQuot l).val := by
    have hl : l.val < 4 := l.isLt
    simp only [lowAuth, hl, ↓reduceDIte, Fin.eta, qHigh, fullQuot_split]
  have htop : fullQuot (lowAuth p 4) (topHigh p.topQuot).val = p.topQuot.val :=
    fullQuot_split _
  have hf0 : fullQuot (lowAuth p 0) (qHigh 0 (p.authQuot 0)).val = (p.authQuot 0).val := hf 0
  have hf1 : fullQuot (lowAuth p 1) (qHigh 1 (p.authQuot 1)).val = (p.authQuot 1).val := hf 1
  have hf2 : fullQuot (lowAuth p 2) (qHigh 2 (p.authQuot 2)).val = (p.authQuot 2).val := hf 2
  have hf3 : fullQuot (lowAuth p 3) (qHigh 3 (p.authQuot 3)).val = (p.authQuot 3).val := hf 3
  have hq (l : Fin 4) :
      qOf (simplexOf p h) l * step l + p.ctr l % step l = p.ctr l := by
    have hD := Nat.div_add_mod (p.ctr l) (step l)
    rw [Nat.mul_comm] at hD
    fin_cases l <;> exact hD
  have hchain (i : Fin N_CHAIN) : partDigit p ⟨i.val, by have : i.val < 136 := i.isLt; omega⟩ =
      (p.chains i).2.2 := by
    have hi : i.val < 136 := i.isLt
    simp [partDigit, hi]
  have hmerkle (i : Fin N_MERKLE) : partDigit p ⟨136 + i.val,
      by have : i.val < 36 := i.isLt; omega⟩ = (p.merkles i).2.2 := by
    have hi : i.val < 36 := i.isLt
    simp [partDigit, show ¬ (136 + i.val < 136) by omega, show 136 + i.val < 172 by omega]
  have hcd (i : Fin 136) : (⟨WireLayout.pack139Nat 173 (partDigit p) / 139 ^ i.val % 139,
      Nat.mod_lt _ (by decide)⟩ : Fin 139) = (p.chains i).2.2 := by
    let j : Fin 173 := ⟨i.val, by have := i.isLt; omega⟩
    exact (hdigit j).trans (hchain i)
  have hmd (i : Fin 36) : (⟨WireLayout.pack139Nat 173 (partDigit p) /
      139 ^ (136 + i.val) % 139, Nat.mod_lt _ (by decide)⟩ : Fin 139) = (p.merkles i).2.2 := by
    let j : Fin 173 := ⟨136 + i.val, by have := i.isLt; omega⟩
    exact (hdigit j).trans (hmerkle i)
  unfold decodeParts
  change (WireLayout.parseTail (WireLayout.packTail (encodedTail p h))).bind (readParts (encodeParts p h)) =
    some p
  rw [WireLayout.parse_packTail, Option.bind_some]
  unfold readParts encodedTail
  dsimp only
  simp only [encodeParts, chunks120, extractChunk_packChunks, extractBit_packChunks]
  simp only [hf0, hf1, hf2, hf3, htop, Fin.isLt, and_self, ↓reduceDIte, Pure.pure,
    unrank_rankSimplex4, hcd, hmd, hdigit, fromChain_parts, fromMerkle_parts]
  apply congrArg some
  cases p
  congr 1
  · exact fromChain_parts _
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> exact hq _

private theorem regions_ext {x y : WireLayout.Regions}
    (hc : x.chainLo = y.chainLo) (hm : x.merkleLo = y.merkleLo) (hs : x.saltLo = y.saltLo)
    (hb : x.chainBit120 = y.chainBit120) (hq : x.carriedLo = y.carriedLo) (ht : x.tail = y.tail) : x = y := by
  cases x
  cases y
  cases hc
  cases hm
  cases hs
  cases hb
  cases hq
  cases ht
  rfl

private theorem encodeParts_readParts (r : WireLayout.Regions) (t : WireLayout.Tail)
    (ht : WireLayout.parseTail r.tail = some t) (p : Parts) (h : readParts r t = some p)
    (hc : p.ctr 0 / step 0 + p.ctr 1 / step 1 + p.ctr 2 / step 2 + p.ctr 3 / step 3 ≤ Kq) :
    encodeParts p hc = r := by
  rcases t with ⟨digits, saltBit, hi0, hi1, hi2, hi3, hiTop, r0, r1, r2, r3, simplex, ⟨⟩⟩
  let digit (i : Fin 173) : Fin 139 := ⟨digits.val / 139 ^ i.val % 139, Nat.mod_lt _ (by decide)⟩
  let b := unrankSimplex4 simplex
  let rem : Fin 4 → Nat := remainders r0.val r1.val r2.val r3.val
  let hi (i : Fin 5) : Nat := ![hi0.val, hi1.val, hi2.val, hi3.val, hiTop.val] i
  let lo (i : Fin 5) := r.carriedLo.extractLsb' (96 * i.val) 96
  let full (i : Fin 5) := fullQuot (lo i) (hi i)
  have hcNode (i : Fin N_CHAIN) : p.chains i =
      fromChain (chunks120 r.chainLo i) (r.chainBit120.extractLsb' i.val 1)
        (digit ⟨i.val, by have hi : i.val < 136 := i.isLt; omega⟩) := by
    unfold readParts at h
    dsimp only at h
    split at h
    · exact congrArg (fun x : Parts => x.chains i) (Option.some.inj h).symm
    · contradiction
  have hmNode (i : Fin N_MERKLE) : p.merkles i = fromMerkle (chunks120 r.merkleLo i)
      (digit ⟨136 + i.val, by have hi : i.val < 36 := i.isLt; omega⟩) := by
    unfold readParts at h
    dsimp only at h
    split at h
    · exact congrArg (fun x : Parts => x.merkles i) (Option.some.inj h).symm
    · contradiction
  have hsNode : p.salt = fromChain r.saltLo (BitVec.ofFin saltBit) (digit 172) := by
    unfold readParts at h
    dsimp only at h
    split at h
    · exact congrArg Parts.salt (Option.some.inj h).symm
    · contradiction
  have hAuth (l : Fin 4) : (p.authQuot l).val = full ⟨l.val, by omega⟩ := by
    unfold readParts at h
    dsimp only at h
    split at h
    · have he := (Option.some.inj h).symm
      rw [he]
      fin_cases l <;> rfl
    · contradiction
  have hTop : p.topQuot.val = full 4 := by
    unfold readParts at h
    dsimp only at h
    split at h
    · exact congrArg (fun x : Parts => x.topQuot.val) (Option.some.inj h).symm
    · contradiction
  have hCtr (l : Fin 4) : p.ctr l = qOf b l * step l + rem l := by
    unfold readParts at h
    dsimp only at h
    split at h
    · exact congrArg (fun x : Parts => x.ctr l) (Option.some.inj h).symm
    · contradiction
  have hRem (l : Fin 4) : rem l < step l := by
    fin_cases l
    · exact r0.isLt
    · exact r1.isLt
    · exact r2.isLt
    · exact r3.isLt
  have hDiv (l : Fin 4) : p.ctr l / step l = qOf b l := by
    rw [hCtr, Nat.mul_comm (qOf b l) (step l), Nat.mul_add_div (step_pos l), Nat.div_eq_of_lt (hRem l), Nat.add_zero]
  have hMod (l : Fin 4) : p.ctr l % step l = rem l := by
    rw [hCtr, Nat.mul_comm (qOf b l) (step l), Nat.mul_add_mod, Nat.mod_eq_of_lt (hRem l)]
  have hsimp : simplexOf p hc = b := by
    simp only [simplexOf, hDiv, qOf]
    try rfl
  have hDigit (i : Fin 173) : partDigit p i = digit i := by
    unfold partDigit
    split
    · rw [hcNode]
      rfl
    · rename_i hnot
      split
      · rw [hmNode]
        change digit ⟨136 + (i.val - 136), _⟩ = digit i
        exact congrArg digit (Fin.ext (by dsimp only; omega))
      · rw [hsNode]
        have hi : i.val < 173 := i.isLt
        change digit 172 = digit i
        exact congrArg digit (Fin.ext (by change 172 = i.val; omega))
  have hPackDigits : (⟨WireLayout.pack139Nat 173 (partDigit p),
      WireLayout.pack139Nat_lt 173 (partDigit p)⟩ : Fin (139 ^ 173)) = digits := by
    apply Fin.ext
    have he : partDigit p = digit := funext hDigit
    rw [he]
    exact WireLayout.pack139Nat_unpack139 173 digits.val digits.isLt
  have hSaltBit : (nodeBit p.salt).toFin = saltBit := by
    rw [hsNode, nodeBit_fromChain]
  have hPackedAuth (i : Fin 5) : lowAuth p i = lo i := by
    unfold lowAuth
    split
    · rw [hAuth]
      exact qLow_fullQuot _ _
    · have hi : i.val < 5 := i.isLt
      have ei : i = 4 := Fin.ext (by change i.val = 4; omega)
      subst i
      rw [hTop]
      exact qLow_fullQuot _ _
  have hQuotHi (l : Fin 4) : (qHigh l (p.authQuot l)).val = hi ⟨l.val, by omega⟩ := by
    change (p.authQuot l).val / 2 ^ 96 = _
    rw [hAuth]
    exact fullQuot_high _ _
  have hTopHi : topHigh p.topQuot = hiTop := by
    apply Fin.ext
    change p.topQuot.val / 2 ^ 96 = hiTop.val
    rw [hTop]
    exact fullQuot_high _ _
  apply regions_ext
  · change packChunks 120 136 (fun i => nodeLoC (p.chains i)) = r.chainLo
    simp only [hcNode, nodeLoC_fromChain, chunks120]
    exact packChunks_extractChunk (by decide) _
  · change packChunks 120 36 (fun i => nodeLoM (p.merkles i)) = r.merkleLo
    simp only [hmNode, nodeLoM_fromMerkle, chunks120]
    exact packChunks_extractChunk (by decide) _
  · change nodeLoC p.salt = r.saltLo
    rw [hsNode, nodeLoC_fromChain]
  · change packChunks 1 136 (fun i => nodeBit (p.chains i)) = r.chainBit120
    have hBits (i : Fin 136) : nodeBit (p.chains i) = r.chainBit120.extractLsb' (1 * i.val) 1 := by
      rw [hcNode, nodeBit_fromChain, one_mul]
    rw [funext hBits]
    exact packChunks_extractChunk (w := 1) (k := 136) (by decide) _
  · change packChunks 96 5 (lowAuth p) = r.carriedLo
    rw [funext hPackedAuth]
    exact packChunks_extractChunk (w := 96) (k := 5) (by decide) _
  · have hTail :
        (encodeParts p hc).tail =
          WireLayout.packTail (digits, saltBit, hi0, hi1, hi2, hi3, hiTop, r0, r1, r2, r3, simplex, ()) := by
      have h0 : qHigh 0 (p.authQuot 0) = hi0 := Fin.ext (hQuotHi 0)
      have h1 : qHigh 1 (p.authQuot 1) = hi1 := Fin.ext (hQuotHi 1)
      have h2 : qHigh 2 (p.authQuot 2) = hi2 := Fin.ext (hQuotHi 2)
      have h3 : qHigh 3 (p.authQuot 3) = hi3 := Fin.ext (hQuotHi 3)
      change WireLayout.packTail _ = _
      apply congrArg WireLayout.packTail
      unfold encodedTail
      simp only [hPackDigits, hSaltBit, h0, h1, h2, h3, hTopHi, hsimp, b, rank_unrankSimplex4]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
          (Prod.ext (Fin.ext (hMod 0)) (Prod.ext (Fin.ext (hMod 1))
            (Prod.ext (Fin.ext (hMod 2)) (Prod.ext (Fin.ext (hMod 3)) rfl))))))))))
    rw [hTail]
    exact WireLayout.pack_parseTail _ _ ht

private def invalidParts : Parts :=
  ⟨fun _ => zeroNodeC, fun _ => zeroNodeM, zeroNodeC,
    fun l => ⟨0, qAuthCap_pos l⟩, ⟨0, by decide⟩, fun _ => 0⟩

def encodeSig (s : Sig) : Bytes SIG_BYTES :=
  if h : CtrInBounds s then WireLayout.packRegions (encodeParts (sigParts s) h) else 0#22768

def decodeSig (raw : Bytes SIG_BYTES) : Sig :=
  match decodeParts (WireLayout.unpackRegions raw) with
  | some p => sigFromParts p true
  | none => sigFromParts invalidParts false

theorem decode_ctr (raw : Bytes SIG_BYTES) : CtrInBounds (decodeSig raw) := by
  unfold decodeSig
  cases h : decodeParts (WireLayout.unpackRegions raw) with
  | none => decide
  | some p => exact decodeParts_bound _ _ h

private theorem encodeSig_of_bounded (s : Sig) (hc : CtrInBounds s) :
    encodeSig s = WireLayout.packRegions (encodeParts (sigParts s) hc) := by
  unfold encodeSig
  exact dif_pos hc

private theorem decodeSig_of_parts (raw : Bytes SIG_BYTES) (p : Parts)
    (h : decodeParts (WireLayout.unpackRegions raw) = some p) :
    decodeSig raw = sigFromParts p true := by
  unfold decodeSig
  rw [h]

theorem decode_encode (s : Sig) (hv : s.validTail = true) (hc : CtrInBounds s) :
    decodeSig (encodeSig s) = s := by
  have henc := encodeSig_of_bounded s hc
  let r := encodeParts (sigParts s) hc
  have hdec : decodeParts (WireLayout.unpackRegions (WireLayout.packRegions r)) = some (sigParts s) := by
    rw [WireLayout.unpack_packRegions]
    exact decodeParts_encodeParts (sigParts s) hc
  calc decodeSig (encodeSig s) = decodeSig (WireLayout.packRegions r) := congrArg decodeSig henc
    _ = sigFromParts (sigParts s) true := decodeSig_of_parts _ _ hdec
    _ = s := hv ▸ sigFromParts_sigParts s

private theorem encodeParts_congr {p q : Parts} (e : p = q)
    (hp : p.ctr 0 / step 0 + p.ctr 1 / step 1 + p.ctr 2 / step 2 + p.ctr 3 / step 3 ≤ Kq)
    (hq : q.ctr 0 / step 0 + q.ctr 1 / step 1 + q.ctr 2 / step 2 + q.ctr 3 / step 3 ≤ Kq) :
    encodeParts p hp = encodeParts q hq := by
  subst q
  rfl

theorem encode_decode (raw : Bytes SIG_BYTES) (hv : (decodeSig raw).validTail = true) :
    encodeSig (decodeSig raw) = raw := by
  unfold decodeSig at hv ⊢
  set r := WireLayout.unpackRegions raw
  cases hd : decodeParts r with
  | none =>
    rw [hd] at hv
    change false = true at hv
    contradiction
  | some p =>
    have hc := decodeParts_bound r p hd
    unfold decodeParts at hd
    cases ht : WireLayout.parseTail r.tail with
    | none => simp [ht] at hd
    | some t =>
      have hr : readParts r t = some p := by simpa only [ht, Option.bind_some] using hd
      have hcs : CtrInBounds (sigFromParts p true) := hc
      change encodeSig (sigFromParts p true) = raw
      unfold encodeSig
      rw [dif_pos hcs]
      have hparts : sigParts (sigFromParts p true) = p := sigParts_sigFromParts p true
      have henc : encodeParts p hc = r := encodeParts_readParts r t ht p hr hc
      have henc' : encodeParts (sigParts (sigFromParts p true)) hcs = r :=
        (encodeParts_congr hparts _ _).trans henc
      rw [henc']
      exact WireLayout.pack_unpackRegions raw

instance : WireCodec where
  encodeSig := encodeSig
  decodeSig := decodeSig
  decode_ctr := decode_ctr
  decode_encode := decode_encode
  encode_decode := encode_decode

end ShrincsGolfCandidate.F139_2846.Wire
