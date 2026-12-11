import ShrincsGolfCandidate.Match.SignerLog
import ShrincsGolfCandidate.Match.Bind2Wire
import ShrincsGolfCandidate.Match.Bind2Ht
import ShrincsGolfCandidate.S2795.CorrectHt

/-! # The verifier climbs to the matched pair that the signer chose (`SkelCorrTree.lean`): `tree_fwd` -/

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

theorem good_in {t : Tr} {k i : Nat} {v : VT} (hv : v.Good h c t k i) : InMerkle v.val := by
  rcases t with _ | _ <;> rcases v with _ | _
  · rw [VT.val, hv.2]; exact inMerkle_merkleNodeOf _
  · exact hv.elim
  · exact hv.elim
  · rw [VT.val, hv.2.1]; exact inMerkle_merkleNodeOf _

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
    · rcases v with ⟨x, n⟩ | _
      · cases hb
        exact ⟨rfl, rfl, hv.1, by simp [route, VT.path], fun _ _ => hv.2.symm⟩
      · exact hv.elim
    · cases hb
  | succ m ih =>
    intro t i v B hv hb hi
    rw [route_succ] at hb ⊢
    rcases t with _ | ⟨b, n, tl, tr⟩
    · cases hb
    rcases v with _ | ⟨x, l, r'⟩
    · exact hv.elim
    obtain ⟨ag, hx, g1, g2⟩ := hv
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
      · exact good_in h c g2
      · exact good_in h c g1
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
      exact hx.symm

/-- **The whole tree**: `m + 1` siblings above a nonce node at height `kk`. -/
theorem tree_fwd {t : Tr} {r idx kk m : Nat} {p : VT × VT} {B : List Nat} (hp : PairGood h c t (kk + m + 1) p)
    (hb : bitsOn t (route (m + 1) idx) = some (r, B)) (hi : idx < 2 ^ (m + 1)) :
    (openPair p (route (m + 1) idx)).1.length = m + 1 ∧ (openPair p (route (m + 1) idx)).2 < r ∧ (∀ x ∈ (openPair p (route (m + 1) idx)).1, InMerkle x) ∧
    ∀ sib, SibOk sib kk (m + 1) (openPair p (route (m + 1) idx)).1 B →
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
  obtain ⟨p1, p2, p3, p4, p6⟩ := node_fwd h c _ _ _ _ _ hg hb0 rfl
  have hv2 : InMerkle (if idx.testBit m then p.1 else p.2).val := by
    cases idx.testBit m
    · exact good_in h c g2
    · exact good_in h c g1
  simp only [openPair]
  refine ⟨by rw [List.length_append, p1]; rfl, p3, ?_, fun sib hs => ?_⟩
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact p4 y hy
    · rw [List.mem_singleton.1 hy]; exact hv2
  · obtain ⟨s1, s2⟩ := sib_init p1 p2 hs
    refine ⟨_, p6 sib s1, ?_⟩
    have ha := agree_side ag (idx.testBit m)
    rw [val_side] at s2 ⊢
    rw [s2 _ ha, order_bit hd]; rfl

end ShrincsGolfCandidate.S2769.Corr
