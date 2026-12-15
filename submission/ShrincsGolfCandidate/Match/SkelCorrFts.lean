import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.Match.Bind2Wire
import ShrincsGolfCandidate.S2795.CorrectHt
import ShrincsGolfCandidate.S2795.RedCircuitFts
import ShrincsGolfCandidate.S2795.RedDiscFts
import Mathlib.Data.List.GetD

section E1SkelCorrTree

/-! # The verifier climbs to the matched pair chosen by the signer -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery order evalWithAnswerFn_hQuery)

/-- Nonce range at the end of a route, and the matched bits on the way, lowest first. -/
def bitsOn : Tr → List Bool → Option (Nat × List Nat)
  | .tip r, [] => some (r, [])
  | .join b _ l r, x :: bs => (bitsOn (if x then r else l) bs).map fun q => (q.1, q.2 ++ [b])
  | _, _ => none

theorem route_succ (m i : Nat) : route (m + 1) i = i.testBit m :: route m i := by
  simp [route, List.range_succ]

theorem climb_snoc (h : Hash) (ask : Nat → Nat → Node → Node → Query) (sib : Nat → Node → Node) : ∀ n k idx cur,
    evalWithAnswerFn h (climbM ask sib (n + 1) k idx cur) =
      let x := evalWithAnswerFn h (climbM ask sib n k idx cur)
      let q := order (idx / 2 ^ n) x (sib (k + n) x)
      merkleNodeOf (h (ask (k + n) (idx / 2 ^ (n + 1)) q.1 q.2))
  | 0, k, idx, cur => by
    simp only [climbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, Nat.add_zero]
    rw [show idx / 2 ^ 0 = idx from Nat.div_one idx]; rfl
  | n + 1, k, idx, cur => by
    have e := climb_snoc h ask sib n (k + 1) (idx / 2)
    rw [climbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, climbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have d (a : Nat) : idx / 2 / 2 ^ a = idx / 2 ^ (a + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    dsimp only
    rw [d, d, show k + 1 + n = k + (n + 1) by omega]

theorem order_bit {i j : Nat} {b : Bool} (hb : i = 2 * j + b.toNat) (x y : Node) : order i (if b then y else x) (if b then x else y) = (x, y) := by
  subst hb; cases b <;> simp [order]

theorem bit_div (idx m : Nat) : idx / 2 ^ m = 2 * (idx / 2 ^ (m + 1)) + (idx.testBit m).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
  rcases Nat.mod_two_eq_zero_or_one (idx / 2 ^ m) with e | e <;> simp [e] <;> omega

theorem red_lt {H lo hi e : Nat} (hl : lo < 2 ^ e) (hh : hi < H) : lo + hi * 2 ^ e < H * 2 ^ e :=
  calc _ < 2 ^ e + hi * 2 ^ e := Nat.add_lt_add_right hl _
    _ = (hi + 1) * 2 ^ e := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hh
theorem inMerkle_merkleNodeOf (a : BitVec 256) : InMerkle (merkleNodeOf a) := by
  have e := red_lt (a.extractLsb' 0 120).isLt (Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_A > 0 by decide))
  unfold InMerkle merkleNodeOf; rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans_lt e
theorem inChain_chainNodeOf (a : BitVec 256) : InChain (chainNodeOf a) := by
  have e := red_lt (a.extractLsb' 0 121).isLt (Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_A > 0 by decide))
  unfold InChain chainNodeOf; rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans_lt e
theorem inStep1_step1NodeOf (a : BitVec 256) : InStep1 (step1NodeOf a) := by
  have e := red_lt (a.extractLsb' 0 121).isLt (Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_1 > 0 by decide))
  unfold InStep1 step1NodeOf; rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans_lt e

variable (h : Hash) (c : Ctx)

/-- HT nodes reduce directly, without a guard chain. -/
def Plain : Prop := ∀ k i a, c.finish k i a = pure (merkleNodeOf a, 0)
variable (plain : Plain c)
include plain in
theorem good_in {t : Tr} {k i : Nat} {v : VT} (hv : v.Good h c t k i) : InMerkle v.val := by
  rcases t with _ | _ <;> rcases v with _ | _
  · have he := hv.2
    rw [plain, evalWithAnswerFn_pure] at he
    rw [VT.val, (Prod.mk.inj he).1]; exact inMerkle_merkleNodeOf _
  · exact hv.elim
  · exact hv.elim
  · have he := hv.2.1
    rw [plain, evalWithAnswerFn_pure] at he
    rw [VT.val, (Prod.mk.inj he).1]; exact inMerkle_merkleNodeOf _

/-- What a sibling function must do on a path with siblings `S` and matched bits `B`. -/
def SibOk (sib : Nat → Node → Node) (kk m : Nat) (S : List Node) (B : List Nat) : Prop :=
  ∀ j < m, ∀ cur, agree (B.getD j 0) cur (S.getD j 0) = true → sib (kk + j) cur = S.getD j 0

theorem val_side (s : Bool) (x y : VT) : (if s then x else y).val = if s then x.val else y.val := by cases s <;> rfl
theorem agree_symm {b : Nat} {x y : Node} (e : agree b x y = true) : agree b y x = true := by
  unfold agree at *; rw [beq_iff_eq] at *; exact e.symm
theorem agree_side {b : Nat} {x y : Node} (e : agree b x y = true) (s : Bool) : agree b (if s then y else x) (if s then x else y) = true := by
  cases s
  · exact e
  · exact agree_symm e

theorem sib_init {sib : Nat → Node → Node} {kk m : Nat} {S : List Node} {B : List Nat} {x : Node} {b : Nat} (hS : S.length = m) (hB : B.length = m)
    (hs : SibOk sib kk (m + 1) (S ++ [x]) (B ++ [b])) : SibOk sib kk m S B ∧ ∀ cur, agree b cur x = true → sib (kk + m) cur = x := by
  constructor
  · intro j hj cur ha
    have := hs j (by omega) cur
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)] at this
    exact this ha
  · intro cur ha
    have := hs m (by omega) cur
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hS, hB, Nat.sub_self] at this
    exact this ha

include plain
/-- One subtree. -/
theorem node_fwd {r idx kk : Nat} : ∀ m t i v B, VT.Good h c t (kk + m) i v → bitsOn t (route m idx) = some (r, B) → idx / 2 ^ m = i →
    (v.path (route m idx)).1.length = m ∧ B.length = m ∧ (v.path (route m idx)).2 < r ∧ (∀ x ∈ (v.path (route m idx)).1, InMerkle x) ∧
    ∀ sib, SibOk sib kk m (v.path (route m idx)).1 B →
      evalWithAnswerFn h (climbM (fun k i => c.ask (k + 1) i 0) sib m kk idx
        (merkleNodeOf (h (c.ask kk idx (v.path (route m idx)).2 (c.lv kk idx).1 (c.lv kk idx).2)))) = v.val := by
  intro m
  induction m with
  | zero =>
    intro t i v B hv hb hi
    rw [pow_zero, Nat.div_one] at hi
    subst hi
    rcases t with r' | _
    · rcases v with ⟨x, n, mid⟩ | _
      · cases hb
        have he := hv.2
        rw [plain, evalWithAnswerFn_pure] at he
        exact ⟨rfl, rfl, hv.1, by simp [route, VT.path], fun _ _ => (Prod.mk.inj he).1.symm⟩
      · exact hv.elim
    · cases hb
  | succ m ih =>
    intro t i v B hv hb hi
    rw [route_succ] at hb ⊢
    rcases t with _ | ⟨b, n, tl, tr⟩
    · cases hb
    rcases v with _ | ⟨x, l, r', mid⟩
    · exact hv.elim
    obtain ⟨ag, hx, g1, g2⟩ := hv
    rw [plain, evalWithAnswerFn_pure] at hx
    rw [bitsOn] at hb
    obtain ⟨⟨r0, B0⟩, hb0, e⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hg : VT.Good h c (if idx.testBit m then tr else tl) (kk + m) (idx / 2 ^ m) (if idx.testBit m then r' else l) := by
      rw [bit_div, hi]
      cases idx.testBit m
      · exact g1
      · exact g2
    obtain ⟨p1, p2, p3, p4, p6⟩ := ih _ _ _ _ hg hb0 rfl
    have hv2 : InMerkle (if idx.testBit m then l else r').val := by
      cases idx.testBit m
      · exact good_in h c plain g2
      · exact good_in h c plain g1
    simp only [VT.path]
    refine ⟨by rw [List.length_append, p1]; rfl, by rw [List.length_append, p2]; rfl, p3, ?_, fun sib hs => ?_⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact p4 y hy
      · rw [List.mem_singleton.1 hy]; exact hv2
    · obtain ⟨s1, s2⟩ := sib_init p1 p2 hs
      have hc := p6 sib s1
      rw [climb_snoc]
      dsimp only
      rw [hc, hi]
      have ha := agree_side ag (idx.testBit m)
      rw [val_side] at s2 ⊢
      rw [s2 _ ha, order_bit (bit_div idx m)]
      exact (Prod.mk.inj hx).1.symm

/-- **The whole tree**: `m + 1` siblings above a nonce node at height `kk`. -/
theorem tree_fwd {t : Tr} {r idx kk m : Nat} {p : VT × VT} {B : List Nat} (hp : PairGood h c t (kk + m + 1) p)
    (hb : bitsOn t (route (m + 1) idx) = some (r, B)) (hi : idx < 2 ^ (m + 1)) :
    (openPair p (route (m + 1) idx)).1.length = m + 1 ∧ (openPair p (route (m + 1) idx)).2 < r ∧ (∀ x ∈ (openPair p (route (m + 1) idx)).1, InMerkle x) ∧
    ∀ sib : Nat → Node → Node, (∀ j < m + 1, ∀ cur,
      let x := (openPair p (route (m + 1) idx)).1.getD j 0
      agree (B.getD j 0) cur x = true →
      (j = m → pkSumOf cur x = pkSumOf p.1.val p.2.val) → sib (kk + j) cur = x) →
      ∃ nd, evalWithAnswerFn h (climbM (fun k i => c.ask (k + 1) i 0) sib m kk idx
        (merkleNodeOf (h (c.ask kk idx (openPair p (route (m + 1) idx)).2 (c.lv kk idx).1 (c.lv kk idx).2)))) = nd ∧
        order (idx / 2 ^ m) nd (sib (kk + m) nd) = nodesOf p := by
  rw [route_succ] at hb ⊢
  rcases t with _ | ⟨b, n, tl, tr⟩
  · exact hp.elim
  obtain ⟨ag, g1, g2⟩ := hp
  rw [Nat.add_sub_cancel] at g1 g2
  rw [bitsOn] at hb
  obtain ⟨⟨r0, B0⟩, hb0, e⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have hd := bit_div idx m
  have hg : VT.Good h c (if idx.testBit m then tr else tl) (kk + m) (idx / 2 ^ m) (if idx.testBit m then p.2 else p.1) := by
    rw [hd, Nat.div_eq_of_lt hi]
    cases idx.testBit m
    · exact g1
    · exact g2
  obtain ⟨p1, p2, p3, p4, p6⟩ := node_fwd h c plain _ _ _ _ _ hg hb0 rfl
  have hv2 : InMerkle (if idx.testBit m then p.1 else p.2).val := by
    cases idx.testBit m
    · exact good_in h c plain g2
    · exact good_in h c plain g1
  simp only [openPair]
  refine ⟨by rw [List.length_append, p1]; rfl, p3, ?_, fun sib hs => ?_⟩
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact p4 y hy
    · rw [List.mem_singleton.1 hy]; exact hv2
  · refine ⟨_, p6 sib ?_, ?_⟩
    · intro j hj cur ha
      have e := hs j (by omega) cur
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)] at e
      exact e ha (by intro h; omega)
    have s2 := hs m (by omega)
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), p1, p2, Nat.sub_self] at s2
    have ha := agree_side ag (idx.testBit m)
    rw [val_side] at s2 ⊢
    have hsum : pkSumOf (if idx.testBit m then p.2.val else p.1.val)
        (if idx.testBit m then p.1.val else p.2.val) = pkSumOf p.1.val p.2.val := by
      cases idx.testBit m
      · rfl
      · exact pkSumOf_comm _ _
    rw [s2 _ ha (fun _ => hsum), List.getD_cons_zero, order_bit hd]; rfl

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrTree

section E1SkelCorrBits

/-! # Matched bits along a leaf route agree with the wire format -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme

private def htBitsOK (l lf : Nat) : Prop :=
  bitsOn (htShape l) (leafRoute l lf) =
    some (mNonce l, (List.range (pathLen l lf)).map (layBits l lf))
private instance (l lf : Nat) : Decidable (htBitsOK l lf) := by unfold htBitsOK; infer_instance

theorem bits_ht : ∀ l < 4, ∀ lf < htN l, bitsOn (htShape l) (leafRoute l lf) =
    some (mNonce l, (List.range (pathLen l lf)).map (layBits l lf)) := by
  intro l hl lf hf
  change htBitsOK l lf
  have check : ∀ b : Fin 8, ∀ j < 128, 128 * b.val + j < htN l → htBitsOK l (128 * b.val + j) := by
    interval_cases l <;> intro b <;> fin_cases b <;> decide +kernel
  have : htN l ≤ 1024 := by interval_cases l <;> decide
  have e := check ⟨lf / 128, by omega⟩ (lf % 128) (Nat.mod_lt _ (by decide))
  simp only [Nat.div_add_mod] at e
  exact e hf

private abbrev bitsFtsSpan (s lo len : Nat) : Prop :=
  ∀ k < len, ∀ q < 4,
    bitsOn (ftsShape (4 + s)) (route (4 + s) (lo + k) ++ route 2 q) =
      some (mNonce 4, 0 :: 0 :: (List.range (4 + s)).map (ftsBits (4 + s)))

private theorem bitsFtsSpan_use {s lo len o q : Nat} (h : bitsFtsSpan s lo len) (hlo : lo ≤ o) (hhi : o < lo + len) (hq : q < 4) :
    bitsOn (ftsShape (4 + s)) (route (4 + s) o ++ route 2 q) =
      some (mNonce 4, 0 :: 0 :: (List.range (4 + s)).map (ftsBits (4 + s))) := by
  have h1 := h (o - lo) (by omega) q hq
  rwa [show lo + (o - lo) = o by omega] at h1

private theorem bits_fts_0 : bitsFtsSpan 0 0 16 := by decide +kernel
private theorem bits_fts_1 : bitsFtsSpan 1 0 32 := by decide +kernel
private theorem bits_fts_2a : bitsFtsSpan 2 0 32 := by decide +kernel
private theorem bits_fts_2b : bitsFtsSpan 2 32 32 := by decide +kernel

theorem bits_fts : ∀ s < 3, ∀ o < 2 ^ (4 + s), ∀ q < 4,
    bitsOn (ftsShape (4 + s)) (route (4 + s) o ++ route 2 q) =
      some (mNonce 4, 0 :: 0 :: (List.range (4 + s)).map (ftsBits (4 + s))) := by
  intro s hs o ho q hq
  interval_cases s
  · exact bitsFtsSpan_use bits_fts_0 (by omega) (by omega) hq
  · exact bitsFtsSpan_use bits_fts_1 (by omega) (by omega) hq
  · by_cases h1 : o < 32
    · exact bitsFtsSpan_use bits_fts_2a (by omega) (by omega) hq
    · exact bitsFtsSpan_use bits_fts_2b (by omega) (by omega) hq

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrBits

section E1SkelCorrWire

/-! # Reconstructing path nodes from the bit stream -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Bind2 (offW slotOff_eq slotOff_end slotBits_le)

/-- A number written in pieces of `w j` bits: its size, and each piece. -/
theorem sum_lt {w x : Nat → Nat} (hx : ∀ j, x j < 2 ^ w j) : ∀ n, ((List.range n).map fun j => x j * 2 ^ offW w j).sum < 2 ^ offW w n
  | 0 => by simp [offW]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, offW, Nat.add_comm (offW w n), pow_add]
    exact red_lt (sum_lt hx n) (hx n)
theorem sum_piece {w x : Nat → Nat} (hx : ∀ j, x j < 2 ^ w j) {j : Nat} : ∀ n, j < n → ((List.range n).map fun j => x j * 2 ^ offW w j).sum / 2 ^ offW w j % 2 ^ w j = x j
  | n + 1, hj => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · have hle : ∀ m, j + 1 ≤ m → offW w j + w j ≤ offW w m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => exact le_rfl
        | succ m _ ih => exact ih.trans (Nat.le_add_right _ _)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hle n h)
      rw [hd, show x n * 2 ^ (offW w j + w j + d) = 2 ^ offW w j * (2 ^ w j * (x n * 2 ^ d)) by ring, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
      exact sum_piece hx n h
    · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (sum_lt hx j), Nat.zero_add, Nat.mod_eq_of_lt (hx j)]

theorem piece_lt (p : HTPos) (L : List Node) (j : Nat) : (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 < 2 ^ (120 - (slotBits p).getD j 0) := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [← pow_add, Nat.add_sub_cancel' (slotBits_le p j)]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem stream_toNat (p : HTPos) (L : List Node) : (streamOf p L).toNat = ((List.range N_MERKLE).map fun j =>
    (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ offW (fun j => 120 - (slotBits p).getD j 0) j).sum ∧
    (streamOf p L).toNat < 2 ^ slotOff p N_MERKLE := by
  have e : ((List.range N_MERKLE).map fun j => (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ slotOff p j) = (List.range N_MERKLE).map fun j =>
      (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ offW (fun j => 120 - (slotBits p).getD j 0) j :=
    List.map_congr_left fun j hj => by rw [slotOff_eq p j (List.mem_range.1 hj).le]
  have hlt := sum_lt (piece_lt p L) N_MERKLE
  have hle : slotOff p N_MERKLE ≤ STREAM_BITS := (slotOff_end p).le
  rw [← slotOff_eq p _ le_rfl] at hlt
  have hs : (streamOf p L).toNat = _ := (BitVec.toNat_ofNat _ _).trans (by rw [e, Nat.mod_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by decide) hle))])
  exact ⟨hs, hs ▸ hlt⟩

theorem node_join {b : Nat} (hb : b ≤ 120) (x cur : Node) (ha : agree b cur x = true) :
    BitVec.ofNat 129 (x.toNat / 2 ^ 120 * 2 ^ 120 + x.toNat % 2 ^ 120 / 2 ^ b * 2 ^ b + cur.toNat % 2 ^ b) = x := by
  have e : cur.toNat % 2 ^ b = x.toNat % 2 ^ 120 % 2 ^ b := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb)]; exact beq_iff_eq.1 ha
  rw [e, Nat.add_assoc, Nat.div_add_mod', Nat.div_add_mod', BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A sent path node comes back.** -/
theorem sibAt_fwd {p : HTPos} {sg : ParsedSig} {L : List Node} (h1 : sg.hi = fun j => (L.getD j.val 0).toNat / 2 ^ 120) (h2 : sg.stream = streamOf p L) {j : Nat}
    (hj : j < N_MERKLE) (cur : Node) (ha : agree ((slotBits p).getD j 0) cur (L.getD j 0) = true) : sibAt p sg j cur = L.getD j 0 := by
  have e : (sg.stream.extractLsb' (slotOff p j) (120 - (slotBits p).getD j 0)).toNat = (L.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h2, (stream_toNat p L).1, slotOff_eq p j hj.le]
    exact sum_piece (w := fun j => 120 - (slotBits p).getD j 0) (piece_lt p L) N_MERKLE hj
  unfold sibAt
  dsimp only
  rw [e, dif_pos hj, h1]
  exact node_join (slotBits_le p j) _ _ ha
theorem pad_fwd {p : HTPos} {sg : ParsedSig} {L : List Node} (h2 : sg.stream = streamOf p L) : padOK p sg = true := by
  unfold padOK; rw [h2]; exact decide_eq_true (stream_toNat p L).2

/-! ### Carried nodes -/

theorem auth0_join (l : Nat) {x : Node} (hx : InLeaf l x) : auth0Join l (auth0Strip l x).1 (auth0Strip l x).2 = some x := by
  unfold auth0Join auth0Strip
  dsimp only
  rw [Nat.div_add_mod', if_pos (show x.toNat < LEAF_RADIX l from hx), BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem authTop_join {x : Node} (hx : InMerkle x) :
    authTopJoin (authTopStrip x).1 (authTopStrip x).2 = some (x.toNat / 2 ^ mBit 3 1 / PK_R) :=
  authTopJoinR5_fwd hx

theorem topJoin_fwd {x cur : Node} {pkSum : Nat} (ha : agree (mBit 3 1) cur x = true)
    (hs : pkSum % PK_R = pkSumOf cur x) : topJoin pkSum (x.toNat / 2 ^ mBit 3 1 / PK_R) cur = x :=
  topJoinR5_fwd (beq_iff_eq.1 ha) hs

theorem auth0_rem {l : Nat} (hl : l < 4) {x : Node} (hx : InLeaf l x) : (auth0Strip l x).1 < htAuth0HiRadix l * 2 ^ AUTH0_LO := by
  have h : ∀ l < 4, LEAF_RADIX l ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ AUTH0_LO) := carried_fit.2
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx (h l hl))
theorem authTop_rem {x : Node} (hx : InMerkle x) : (authTopStrip x).1 < AUTH_TOP_HI * 2 ^ 80 :=
  authTopStripR5_rem hx

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrWire

section E1SkelCorrFts

/-!
# The verifier computes the signer's few-time values (`SkelCorrFts.lean`)

The ordinary rounds follow the active owner. Round zero stops at the selected quarter.
-/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireBgsGuard wireBgsMerge wireBgsPrf)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)

variable (h : Hash)

/-- `order` of two entries of a family. -/
theorem order_fam (f : Nat → Node) (i : Nat) : order i (f i) (f (i ^^^ 1)) = (f (2 * (i / 2)), f (2 * (i / 2) + 1)) := S2795.Correct.order_nodes f i

theorem fchain_add (pos r ow d i : Nat) : ∀ a st b x, evalWithAnswerFn h (ftsChainM pos r ow d i st (a + b) x) =
    evalWithAnswerFn h (ftsChainM pos r ow d i (st + a) b (evalWithAnswerFn h (ftsChainM pos r ow d i st a x)))
  | 0, st, b, x => by simp [ftsChainM]
  | a + 1, st, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega, ftsChainM, ftsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, fchain_add pos r ow d i a (st + 1) b,
      show st + 1 + a = st + (a + 1) by omega]

theorem save_fst {pos r ow d i e : Nat} (he : e ≤ cap r d) (x : Node) :
    (evalWithAnswerFn h (ftsChainSaveM pos r ow d i e x)).1 = evalWithAnswerFn h (ftsChainM pos r ow d i 0 (cap r d) x) := by
  have e1 := fchain_add h pos r ow d i (cap r d - e) 0 e x
  rw [Nat.sub_add_cancel he, Nat.zero_add] at e1
  rw [e1]; simp only [ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
theorem save_snd (pos r ow d i e : Nat) (x : Node) : (evalWithAnswerFn h (ftsChainSaveM pos r ow d i e x)).1 =
    evalWithAnswerFn h (ftsChainM pos r ow d i (cap r d - e) e (evalWithAnswerFn h (ftsChainSaveM pos r ow d i e x)).2) := by
  simp only [ftsChainSaveM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem div_lt {r lf d : Nat} (hlf : lf < 2 ^ roundL r) (hd : d + 1 ≤ roundL r) : lf / 2 ^ (roundL r - (d + 1)) < 2 ^ d * 2 := by
  rw [← pow_succ, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show d + 1 + (roundL r - (d + 1)) = roundL r by omega]; exact hlf
theorem idx_lt {r lf d : Nat} (hlf : lf < 2 ^ roundL r) (hd : d + 1 ≤ roundL r) : lf / 2 ^ (roundL r - 1 - d) ^^^ 1 < 2 ^ (d + 1) := by
  have e : lf / 2 ^ (roundL r - 1 - d) < 2 ^ d * 2 := by
    rw [← pow_succ, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show d + 1 + (roundL r - 1 - d) = roundL r by omega]; exact hlf
  rw [S2795.Red.xor_one_eq, pow_succ]; generalize lf / 2 ^ (roundL r - 1 - d) = i at *; split_ifs <;> omega

/-- Level `d` of one owner, as values. -/
def chs (pos r ow d e : Nat) (cur : List Node) (j : Nat) : Node × Node := evalWithAnswerFn h (ftsChainSaveM pos r ow d j e (cur.getD j 0))
def nxt (pos r ow d e : Nat) (cur : List Node) : List Node :=
  if d = 0 then (List.range (2 ^ (d + 1))).map fun j => (chs h pos r ow d e cur j).1
  else (List.range (2 ^ d)).map fun p => evalWithAnswerFn h (ftsNodeM pos r ow d p 0 (chs h pos r ow d e cur (2 * p)).1 (chs h pos r ow d e cur (2 * p + 1)).1)

theorem climb_succ {pos r ow lf d : Nat} (hr : r ≠ 0 ∨ d ≠ 2) (ds : List Nat) (cur : List Node) (hi : lf / 2 ^ (roundL r - 1 - d) ^^^ 1 < 2 ^ (d + 1)) :
    evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur) =
      ((evalWithAnswerFn h (ftsClimbM pos r ow lf ds d (nxt h pos r ow d (ds.getD d 0) cur))).1,
        (evalWithAnswerFn h (ftsClimbM pos r ow lf ds d (nxt h pos r ow d (ds.getD d 0) cur))).2 ++
          [(chs h pos r ow d (ds.getD d 0) cur (lf / 2 ^ (roundL r - 1 - d) ^^^ 1)).2]) := by
  have e1 : evalWithAnswerFn h (seqM (fun j => ftsChainSaveM pos r ow d j (ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0) =
      (List.range (2 ^ (d + 1))).map (chs h pos r ow d (ds.getD d 0) cur) := eval_seqM_range h _ _
  rw [ftsClimbM]
  simp only [evalWithAnswerFn_bind, e1]
  rw [getD_map_range _ _ hi]
  unfold nxt
  simp only [or_iff_left (show ¬(r = 0 ∧ d = 2) by omega)]
  split_ifs with h0
  · subst d; simp only [evalWithAnswerFn_pure, List.map_map]; rfl
  · have e2 : evalWithAnswerFn h (seqM (fun p => ftsNodeM pos r ow d p 0 ((((List.range (2 ^ (d + 1))).map (chs h pos r ow d (ds.getD d 0) cur)).map Prod.fst).getD (2 * p) 0)
        ((((List.range (2 ^ (d + 1))).map (chs h pos r ow d (ds.getD d 0) cur)).map Prod.fst).getD (2 * p + 1) 0)) (2 ^ d) 0) =
        (List.range (2 ^ d)).map fun p => evalWithAnswerFn h (ftsNodeM pos r ow d p 0 (chs h pos r ow d (ds.getD d 0) cur (2 * p)).1
          (chs h pos r ow d (ds.getD d 0) cur (2 * p + 1)).1) := by
      rw [List.map_map, eval_seqM_range]
      refine List.map_congr_left fun p hp => ?_
      have hp := List.mem_range.1 hp
      rw [pow_succ, getD_map_range _ _ (by omega), getD_map_range _ _ (by omega)]; rfl
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, e2]

theorem climb_length {pos r ow lf : Nat} (hr : r ≠ 0) (ds : List Nat) (hlf : lf < 2 ^ roundL r) : ∀ n ≤ roundL r, ∀ cur,
    (evalWithAnswerFn h (ftsClimbM pos r ow lf ds n cur)).2.length = n
  | 0, _, _ => rfl
  | d + 1, hd, cur => by
    rw [climb_succ h (.inl hr) ds cur (idx_lt hlf hd), List.length_append, climb_length hr ds hlf d (by omega)]; rfl

/-- **One owner.** -/
theorem climb_fwd {pos r ow lf : Nat} (hr : r ≠ 0) (nonce : Nat) {ds : List Nat} (hds : ∀ d < roundL r, ds.getD d 0 ≤ cap r d) (hlf : lf < 2 ^ roundL r) (eds : Nat → Node) :
    ∀ d < roundL r, ∀ cur, (∀ j < d + 1, eds j = (evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur)).2.getD j 0) →
      evalWithAnswerFn h (ftsVerifyClimbM pos r ow nonce ds eds (d + 1) (lf / 2 ^ (roundL r - (d + 1))) (cur.getD (lf / 2 ^ (roundL r - (d + 1))) 0)) =
        ((evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur)).1.getD 0 0, (evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) cur)).1.getD 1 0) := by
  intro d
  induction d with
  | zero =>
    intro hd cur he
    have hx := idx_lt hlf hd
    have hs := he 0 (by omega)
    rw [climb_succ h (.inl hr) ds cur hx] at hs ⊢
    rw [show roundL r - 1 - 0 = roundL r - (0 + 1) by omega] at hs hx
    set i := lf / 2 ^ (roundL r - (0 + 1)) with hi
    have hs : eds 0 = (chs h pos r ow 0 (ds.getD 0 0) cur (i ^^^ 1)).2 := hs
    rw [ftsVerifyClimbM]
    simp only [evalWithAnswerFn_bind, if_true, evalWithAnswerFn_pure]
    rw [← save_fst h (hds 0 hd), hs, chs, ← save_snd]
    refine (order_fam (fun j => (chs h pos r ow 0 (ds.getD 0 0) cur j).1) i).trans ?_
    have hi2 : i < 2 := by simpa using div_lt hlf hd
    rw [Nat.div_eq_of_lt hi2]
    simp only [ftsClimbM, evalWithAnswerFn_pure, nxt, if_true]; rfl
  | succ d ih =>
    intro hd cur he
    have hx := idx_lt hlf hd
    have hl := climb_length h (pos := pos) (ow := ow) hr ds hlf (d + 1) (by omega) (nxt h pos r ow (d + 1) (ds.getD (d + 1) 0) cur)
    have hs := he (d + 1) (by omega)
    have ht : ∀ j < d + 1, eds j = (evalWithAnswerFn h (ftsClimbM pos r ow lf ds (d + 1) (nxt h pos r ow (d + 1) (ds.getD (d + 1) 0) cur))).2.getD j 0 := fun j hj => by
      rw [he j (by omega), climb_succ h (.inl hr) ds cur hx, List.getD_append _ _ _ _ (by rw [hl]; exact hj)]
    rw [climb_succ h (.inl hr) ds cur hx] at hs ⊢
    rw [List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self, List.getD_cons_zero] at hs
    have h3 := ih (by omega) _ ht
    rw [show roundL r - 1 - (d + 1) = roundL r - (d + 1 + 1) by omega] at hs hx
    have hdiv : lf / 2 ^ (roundL r - (d + 1)) = lf / 2 ^ (roundL r - (d + 1 + 1)) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, show roundL r - (d + 1 + 1) + 1 = roundL r - (d + 1) by omega]
    rw [hdiv] at h3
    set i := lf / 2 ^ (roundL r - (d + 1 + 1)) with hi
    have hi2 : i / 2 < 2 ^ (d + 1) := by have := div_lt hlf hd; rw [← hi] at this; omega
    rw [ftsVerifyClimbM]
    simp only [evalWithAnswerFn_bind, if_neg (Nat.succ_ne_zero d)]
    rw [← save_fst h (hds (d + 1) hd), hs, chs, ← save_snd]
    have ho := order_fam (fun j => (chs h pos r ow (d + 1) (ds.getD (d + 1) 0) cur j).1) i
    simp only [chs] at ho
    rw [ho]
    have hn : (nxt h pos r ow (d + 1) (ds.getD (d + 1) 0) cur).getD (i / 2) 0 = evalWithAnswerFn h (ftsNodeM pos r ow (d + 1) (i / 2) 0
        (chs h pos r ow (d + 1) (ds.getD (d + 1) 0) cur (2 * (i / 2))).1 (chs h pos r ow (d + 1) (ds.getD (d + 1) 0) cur (2 * (i / 2) + 1)).1) := by
      unfold nxt; rw [if_neg (Nat.succ_ne_zero d), getD_map_range _ _ hi2]
    rw [hn] at h3
    have eq (a b : Node) : ftsNodeM pos r ow (d+1) (i/2) nonce a b =
        ftsNodeM pos r ow (d+1) (i/2) 0 a b := by simp [ftsNodeM, hr]
    rw [eq]
    exact h3

/-! ### Rounds -/

/-- Edges sent before round `n`. -/
def eOff (n : Nat) : Nat := min (ftsEdgeOff n) 46
theorem eOff_eq : ∀ r < 15, ftsEdgeOff r = eOff r := by decide
theorem edgeOff_succ : ∀ r < 15, eOff (r + 1) = eOff r + roundL r := by decide
theorem roundL_pos (r : Nat) : 1 ≤ roundL r := by unfold CodeW.roundL; split_ifs <;> decide
theorem U_pos (p : HTPos) : 0 < p.U := Nat.two_pow_pos _

/-- Round one uses two blocks of 256 owners. Each child has its own octet in each block. -/
theorem group_index {r ow x : Nat} (hr : 1 ≤ r) (hr' : r < 14)
    (ho : ow < 512) (hx : x < 2 ^ roundL r) :
    smLaneAt r ow < 8 ∧ smGroup r ow x % 512 = child r ow x ∧
    smGroup r ow x % 2 ^ roundL r = x ∧ smOwnerAt r (smGroup r ow x) (smLaneAt r ow) = ow := by
  by_cases h1 : r = 1
  · subst r
    change x < 16 at hx
    simp only [smGroup, smLaneAt, smOwnerAt, CodeW.child, if_true, show roundL 1 = 4 from rfl]
    omega
  · have hw : roundL r = 3 := by simp [CodeW.roundL, show ¬r < 2 by omega, hr']
    rw [hw] at hx
    simp only [smGroup, smLaneAt, smOwnerAt, smLane, smOwner, CodeW.child, if_neg h1, hw]
    omega

theorem group_bound (p : HTPos) {r ow x : Nat} (hr : 1 ≤ r) (hr' : r < 14)
    (ho : ow < nOwners p.U r) : smGroup r ow x < smGroups p.U r := by
  have hc : child r ow x < 512 := Nat.mod_lt _ (by decide)
  by_cases h1 : r = 1
  · subst r
    have hu : p.U = 16 ∨ p.U = 32 ∨ p.U = 64 := by
      have h : p.sh < 3 := by
        unfold HTPos.sh
        have := Bind2.shallow_lt 1 p.lf1.val
        have := Bind2.shallow_lt 3 p.lf3.val
        omega
      unfold HTPos.U HTPos.uLog
      generalize p.sh = s at *
      interval_cases s <;> decide
    simp only [smGroup, smGroups, CodeW.nOwners, if_true, Nat.one_ne_zero, if_false] at ho ⊢
    omega
  · simpa [smGroups, smGroup, h1, show 2 ≤ r by omega, hr'] using hc

/-- All shared lanes agree with the verifier on the same pair. -/
theorem group_lane {pos r ow x : Nat} (tp : Node × Node) (hr : 1 ≤ r) (hr' : r < 14)
    (ho : ow < 512) (hx : x < 2 ^ roundL r) :
    (evalWithAnswerFn h (ftsGroupM pos r (smGroup r ow x) tp)).getD (smLaneAt r ow) 0 =
      evalWithAnswerFn h (ftsVerifyMergeM pos r ow x tp) := by
  obtain ⟨hl, hg, hx', ho'⟩ := group_index hr hr' ho hx
  unfold ftsGroupM ftsVerifyMergeM
  simp only [hg, hx']
  by_cases hm : smMasked r (child r ow x) = true
  · rw [if_pos hm, evalWithAnswerFn_bind, S2795.Scheme.eval_seqM, evalWithAnswerFn_pure,
      getD_map_range _ _ hl]
    have read (f : Nat → BitVec 256) (k : Nat) (lo : 3 ≤ k) (hi : k < 8) :
        ((List.range' 3 5).map f).getD (k - 3) 0 = f k := by
      have hk : k - 3 < 5 := by omega
      simp [List.getD_eq_getElem?_getD, hk, Nat.add_sub_of_le lo]
    simp only [smValue, smExtra, hm, Bool.true_and, decide_eq_true_eq,
      evalWithAnswerFn_hQuery]
    split_ifs with hj
    · have bounds : ∀ i : Fin 8, 3 ≤ smFst i.val ∧ smFst i.val < 8 ∧
          3 ≤ smSnd i.val ∧ smSnd i.val < 8 := by decide
      obtain ⟨a, b, c, d⟩ := bounds ⟨_, hl⟩
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_hQuery]
      rw [read _ _ a b, read _ _ c d]
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_hQuery]
      rw [read _ _ (Nat.le_of_not_lt hj) hl, ho']
  · have he : smExtra r ow x = false := by simp [smExtra, hm]
    rw [if_neg hm, eval_seqM_range, getD_map_range _ _ hl]
    simp only [he, Bool.false_eq_true, if_false, evalWithAnswerFn_bind,
      evalWithAnswerFn_map, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, hm, ho']

/-- The selected word only affects where we stop to record a guard. -/
theorem finish_endpoint (pos : Nat) (tops : List (Node × Node)) (a b : Choice)
    (k i : Nat) (x : BitVec 256) :
    (evalWithAnswerFn h ((ftsCtx pos tops (a.digits 0)).finish k i x)).1 =
    (evalWithAnswerFn h ((ftsCtx pos tops (b.digits 0)).finish k i x)).1 := by
  match k with
  | 0 =>
    exact (save_fst h (S2769.digit_le a (r := 0) (by decide) 1) _).trans
      (save_fst h (S2769.digit_le b (r := 0) (by decide) 1) _).symm
  | 1 =>
    exact (save_fst h (S2769.digit_le a (r := 0) (by decide) 0) _).trans
      (save_fst h (S2769.digit_le b (r := 0) (by decide) 0) _).symm
  | _ + 2 => rfl

def lvs (seeds : List Node) (pos U r ow : Nat) (tops : List (Node × Node)) (e : Nat) :
    List (Node × Node) := evalWithAnswerFn h (ftsLeavesM seeds pos r ow tops
      (evalWithAnswerFn h (ftsMergeRowM pos U r tops)) e)

theorem leaf_merge (seeds : List Node) (p : HTPos) {pos r ow x : Nat} (tops : List (Node × Node))
    (e : Nat) (hr : r < 14) (ho : ow < nOwners p.U r) (hx : x < 2 ^ roundL r) :
    (lvs h seeds pos p.U r ow tops e).getD x 0 =
      (evalWithAnswerFn h (ftsVerifyMergeM pos r ow x (tops.getD (child r ow x) 0)), 0) := by
  rw [lvs, ftsLeavesM, if_neg hr.ne]
  by_cases h2 : 1 ≤ r
  · have hb : ow < 512 := by
      unfold CodeW.nOwners at ho; split_ifs at ho <;> omega
    rw [if_pos h2, evalWithAnswerFn_pure, getD_map_range _ _ hx,
      ftsMergeRowM, eval_seqM_range, getD_map_range _ _ (group_bound p h2 hr ho),
      (group_index h2 hr hb hx).2.1, group_lane h _ h2 hr hb hx]
  · have hm : smMasked r (child r ow x) = false := by simp [smMasked, show r = 0 by omega]
    rw [if_neg h2, eval_seqM_range, getD_map_range _ _ hx]
    simp only [ftsVerifyMergeM, smExtra, hm, Bool.false_and, Bool.false_eq_true, if_false,
      evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]

theorem leaf_guard (seeds : List Node) {pos U ow x : Nat} (tops : List (Node × Node)) (e : Nat) (hx : x < 4) :
    ((lvs h seeds pos U 14 ow tops e).getD x 0).1 = evalWithAnswerFn h
      (ftsChainM pos 14 ow 2 x (cap 14 2 - e) e ((lvs h seeds pos U 14 ow tops e).getD x 0).2) := by
  rw [lvs, ftsLeavesM, if_pos rfl, eval_seqM_range, getD_map_range _ _ hx]
  exact save_snd h _ _ _ _ _ _ _

def rowSeeds (seed : BitVec 128) (gd : GoodDigest) (r : Nat) : List Node :=
  evalWithAnswerFn h (if r = 14 then ftsSeedsM seed gd.pos.nat else pure [])

theorem eval_owner (seeds : List Node) (pos U r : Nat) (tops : List (Node × Node)) (lf : Nat)
    (ds : List Nat) (ow : Nat) :
    evalWithAnswerFn h (ftsOwnerM seeds pos r tops (evalWithAnswerFn h (ftsMergeRowM pos U r tops)) lf ds ow) =
      let L := lvs h seeds pos U r ow tops (ds.getD 2 0)
      let c := evalWithAnswerFn h (ftsClimbM pos r ow lf ds (roundL r) (L.map Prod.fst))
      ((List.range (if r = 0 then 4 else 1)).map (fun i => (c.1.getD (2*i) 0, c.1.getD (2*i+1) 0)),
       (L.getD lf 0).2, c.2) := by
  rw [ftsOwnerM]; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]; rfl

/-- The opened owner of round `r`. -/
def own (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) (ow : Nat) : List (Node × Node) × Node × List Node :=
  evalWithAnswerFn h (ftsOwnerM (rowSeeds h seed gd r) gd.pos.nat r tops (evalWithAnswerFn h (ftsMergeRowM gd.pos.nat gd.pos.U r tops)) (gd.ch.leaf r) (gd.ch.digits r) ow)
def nextTops (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) : List (Node × Node) :=
  ((List.range (nOwners gd.pos.U r)).map (own h seed gd r tops)).flatMap Prod.fst

theorem rounds_succ (seed : BitVec 128) (gd : GoodDigest) {r : Nat} (hr : r < 15) (tops : List (Node × Node)) :
    evalWithAnswerFn h (ftsRoundsM seed gd (r + 1) tops) =
      let o := own h seed gd r tops (gd.owner r)
      let R := evalWithAnswerFn h (ftsRoundsM seed gd r (nextTops h seed gd r tops))
      (R.1, if r = 14 then o.2.1 else R.2.1, R.2.2 ++ o.2.2) := by
  have ho : gd.owner r < nOwners gd.pos.U r := S2769.owner_lt_nOwners (U_pos _) gd.ch r hr
  have e : evalWithAnswerFn h (seqM (ftsOwnerM (rowSeeds h seed gd r) gd.pos.nat r tops (evalWithAnswerFn h (ftsMergeRowM gd.pos.nat gd.pos.U r tops)) (gd.ch.leaf r) (gd.ch.digits r)) (nOwners gd.pos.U r) 0) =
      (List.range (nOwners gd.pos.U r)).map (own h seed gd r tops) := eval_seqM_range h _ _
  unfold rowSeeds at e
  rw [ftsRoundsM]
  by_cases hr14 : r = 14
  · rw [if_pos hr14] at e ⊢
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, e, getD_map_range _ _ ho, nextTops]
  · rw [if_neg hr14] at e ⊢
    rw [evalWithAnswerFn_pure] at e
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, e, getD_map_range _ _ ho, nextTops]


theorem quarter_stop (pos ow lf : Nat) (ds : List Nat) (cur : List Node) (hlf : lf < 16) :
    evalWithAnswerFn h (ftsClimbM pos 0 ow lf ds 3 cur) =
      ((List.range 8).map (fun j => (chs h pos 0 ow 2 (ds.getD 2 0) cur j).1),
        [(chs h pos 0 ow 2 (ds.getD 2 0) cur (lf / 2 ^ (roundL 0 - 1 - 2) ^^^ 1)).2]) := by
  have hi := idx_lt (r := 0) (d := 2) hlf (by decide)
  rw [ftsClimbM, evalWithAnswerFn_bind, eval_seqM_range]
  simp only [getD_map_range _ _ hi, List.map_map]
  rfl

theorem own_length (seed : BitVec 128) (gd : GoodDigest) (r : Nat) (tops : List (Node × Node)) (ow : Nat) :
    (own h seed gd r tops ow).2.2.length = roundL r - (if r = 0 then 2 else 0) := by
  rw [own, eval_owner]
  dsimp only
  by_cases hr : r = 0
  · subst r
    rw [show roundL 0 = 3 + 1 from rfl, climb_succ h (d := 3) (.inr (by decide)) _ _
      (idx_lt (S2769.leaf_lt gd.ch 0) (by decide)), quarter_stop h _ _ _ _ _ (S2769.leaf_lt gd.ch 0)]
    rfl
  · rw [if_neg hr, Nat.sub_zero]
    exact climb_length h hr _ (S2769.leaf_lt gd.ch r) _ le_rfl _

theorem rounds_length (seed : BitVec 128) (gd : GoodDigest) : ∀ n ≤ 15, ∀ tops,
    (evalWithAnswerFn h (ftsRoundsM seed gd n tops)).2.2.length = eOff n - 2
  | 0, _, _ => rfl
  | r + 1, hr, tops => by
    rw [rounds_succ h seed gd (by omega), edgeOff_succ r (by omega)]
    dsimp only
    rw [List.length_append, rounds_length seed gd r (by omega), own_length]
    by_cases h0 : r = 0
    · subst r; rfl
    · have h2 : ∀ i < 15, i ≠ 0 → 2 ≤ eOff i := by decide
      have := h2 r hr h0
      rw [if_neg h0]; omega

end ShrincsGolfCandidate.S2769.Corr

end E1SkelCorrFts
