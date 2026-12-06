import ShrincsGolfCandidate.F139_2846.SecBlindGame
import ShrincsGolfCandidate.F139_2846.CarryFacts
import ShrincsGolfCandidate.F139_2846.BgsCover

/-!
# F139_2846 Forgery Extraction and Exposure Audit

Proves deterministic extraction of every field of an accepting `F139_2846` signature (`uPath0`,
`uPath`, all 12 BGS rounds, and all 4 WOTS+C carry hypertree layers) whenever no collision
occurs on the verifier's hash checks (`Clear`), plus `bgs_covered_of_exposures` connecting
query-level guard/edge exposures to `BgsCover.bgsCoveredList`.
-/

namespace ShrincsGolfCandidate.F139_2846.Extraction

open ShrincsGolf
open Requests Spec Digits DigitsCarry Simplex BgsCode SecCodec SecBlindGame OccOwner OccFirewall BgsCover

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000
set_option backward.isDefEq.respectTransparency false

/-! ### Output-form agreement and collision-free check lists -/

/-- Two 256-bit answers agree in the form the verifier consumes at `q`. -/
def Agree (q : Query) (a b : BitVec 256) : Prop :=
  (outputForm q).label a = (outputForm q).label b

/-- No pair in `checks` collides at the output form consumed by the verifier. -/
def Clear (h : Hash) (checks : List (Query × Query)) : Prop :=
  ∀ p ∈ checks, Agree p.1 (h p.1) (h p.2) → p.1 = p.2

theorem Clear.mono {h : Hash} {a b : List (Query × Query)} (clear : Clear h b)
    (sub : a ⊆ b) : Clear h a :=
  fun p hp => clear p (sub hp)

theorem Clear.append {h : Hash} {a b : List (Query × Query)} (clear : Clear h (a ++ b)) :
    Clear h a ∧ Clear h b :=
  ⟨clear.mono (fun _ hp => List.mem_append_left b hp),
   clear.mono (fun _ hp => List.mem_append_right a hp)⟩

theorem Clear.cons {h : Hash} {p : Query × Query} {ps : List (Query × Query)}
    (clear : Clear h (p :: ps)) :
    (Agree p.1 (h p.1) (h p.2) → p.1 = p.2) ∧ Clear h ps :=
  ⟨clear p (List.mem_cons_self ..), clear.mono (fun _ hq => List.mem_cons_of_mem p hq)⟩

theorem agree_of_eq (q : Query) {a b : BitVec 256} (e : a = b) : Agree q a b := by
  subst e; rfl

theorem agree_chain {q : Query} (form : outputForm q = .chain) {a b : BitVec 256}
    (eq : loNodeC a = loNodeC b) : Agree q a b := by
  unfold Agree
  rw [form]
  exact congrArg BlindCore.Label.chain eq

theorem agree_merkle {q : Query} (form : outputForm q = .merkle) {a b : BitVec 256}
    (eq : loNodeM a = loNodeM b) : Agree q a b := by
  unfold Agree
  rw [form]
  exact congrArg BlindCore.Label.merkle eq

/-! ### Request constructors and output-form classification -/

def mergeRequestM (header : BitVec 64) (tree : BitVec 64) (p : NodeM × NodeM) : Query :=
  qBlock1 header tree (packNodeM p.1).1 (packNodeM p.1).2 (packNodeM p.2).1 (packNodeM p.2).2 0#64 0#64

def mergeRequestC (header : BitVec 64) (tree : BitVec 64) (p : NodeC × NodeC) : Query :=
  let l := nodeCWords p.1
  let r := nodeCWords p.2
  qBlock1 (chainHeader header (nodeCBit120 p.1) (nodeCBit120 p.2)) tree l.1 l.2 r.1 r.2 0#64 0#64

private theorem header_nat (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem outputForm_of_word0 (q : Query) (n : Nat) (hn : n < 2 ^ 64)
    (hw : word0Of q = BitVec.ofNat 64 n) :
    outputForm q =
      let kind := n / 4 % 64
      let a := n / 2 ^ 8 % 16
      let ht := n / 2 ^ 12 % 16
      if [1, 2, 3, 4, 6].contains kind then .chain
      else if kind = 5 ∧ a = 0 then .raw
      else if kind = 8 ∧ ((a = 0 ∧ ht = 10) ∨ (a = 1 ∧ ht = 10) ∨ (a = 2 ∧ ht = 9)) then .raw
      else if kind = 8 ∧ a = 3 ∧ ht = 8 then .low
      else .merkle := by
  have hto : (word0Of q).toNat = n := by rw [hw, header_nat n hn]
  have hkind : kindOf q = n / 4 % 64 := by
    unfold kindOf
    rw [hto]
  simp only [outputForm, wideOutput, firstWotsStep, hkind, hto, decide_eq_true_eq]

theorem htH_lt_16 (l : Fin 4) : htH l < 16 := by fin_cases l <;> decide

theorem form_xmss (l : Fin 4) (ht p : Nat) (tree : BitVec 64) (pr : NodeM × NodeM) (hh : ht < 16) :
    outputForm (mergeRequestM (w0XmssNode l.val ht p) tree pr) =
      if ht = htH l then (if l = 3 then .low else .raw) else .merkle := by
  have hl : l.val < 16 := l.isLt.trans (by decide)
  have hp : p % 4096 < 4096 := Nat.mod_lt p (by decide)
  let n := 32 + 2 ^ 8 * (l.val % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096)
  have hn : n < 2 ^ 64 := by dsimp [n]; omega
  unfold mergeRequestM w0XmssNode
  rw [outputForm_of_word0 _ n hn (word0Of_qBlock1 ..)]
  have hk : n / 4 % 64 = 8 := by dsimp [n]; omega
  have ha : n / 2 ^ 8 % 16 = l.val := by dsimp [n]; rw [Nat.mod_eq_of_lt hl]; omega
  have hht : n / 2 ^ 12 % 16 = ht := by dsimp [n]; rw [Nat.mod_eq_of_lt hh]; omega
  simp only [hk, ha, hht]
  fin_cases l <;> simp [htH]

theorem form_top (lvl p : Nat) (tree : BitVec 64) (pr : NodeM × NodeM) (hl : lvl < 16) :
    outputForm (mergeRequestM (w0BgsTopMerge lvl p) tree pr) =
      if lvl = 0 then .raw else .merkle := by
  have hp : p % 64 < 64 := Nat.mod_lt p (by decide)
  let n := 20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64)
  have hn : n < 2 ^ 64 := by dsimp [n]; omega
  unfold mergeRequestM w0BgsTopMerge
  rw [outputForm_of_word0 _ n hn (word0Of_qBlock1 ..)]
  have hk : n / 4 % 64 = 5 := by dsimp [n]; omega
  have ha : n / 2 ^ 8 % 16 = lvl := by dsimp [n]; rw [Nat.mod_eq_of_lt hl]; omega
  simp only [hk, ha]
  by_cases h0 : lvl = 0 <;> simp [h0]

theorem form_top4 (p : Nat) (tree : BitVec 64) (pr : NodeC × NodeC) :
    outputForm (mergeRequestC (w0BgsTopMerge 4 p) tree pr) = .merkle := by
  change outputForm (reqBgsTopMerge4 p tree pr.1 pr.2) = _
  have hlevel : (word0Of (reqBgsTopMerge4 p tree pr.1 pr.2)).toNat / 256 % 16 = 4 := by
    simp only [reqBgsTopMerge4, word0Of_qBlock1, chainHeader, w0BgsTopMerge, BitVec.toNat_ofNat]
    omega
  simp [outputForm, wideOutput, firstWotsStep, kindOf_reqBgsTopMerge4, hlevel]

theorem form_bgsMerge (ri ow d p : Nat) (tree : BitVec 64) (pr : NodeC × NodeC) :
    outputForm (mergeRequestC (w0BgsMerge ri ow d p) tree pr) = .chain := by
  change outputForm (reqBgsMerge ri ow d p tree pr.1 pr.2) = _
  simp [outputForm, wideOutput, firstWotsStep, kindOf_reqBgsMerge]

theorem form_compress (l : Fin 4) (lf : Nat) (tree : BitVec 64) (ends : Fin (htL l) → NodeC) :
    outputForm (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends) = .merkle := by
  simp [outputForm, wideOutput, firstWotsStep, kindOf_reqWotsCompress]

theorem form_leaf (ri ow lf : Nat) (tree : BitVec 64) (g c : NodeC) :
    outputForm (reqBgsLeaf ri ow lf tree g c) = .chain :=
  by simp [outputForm, wideOutput, firstWotsStep, kindOf_reqBgsLeaf]

/-! ### Chain extraction (`guard`, `edge`, `wots`) -/

def chain (h : Hash) (req : Nat → NodeC → Query) (x : NodeC) (s : Nat) : Nat → NodeC
  | 0 => x
  | n + 1 => chain h req (loNodeC (h (req s x))) (s + 1) n

def chainChecks (h : Hash) (req : Nat → NodeC → Query) (x y : NodeC) (s : Nat) :
    Nat → List (Query × Query)
  | 0 => []
  | n + 1 => (req s x, req s y) ::
      chainChecks h req (loNodeC (h (req s x))) (loNodeC (h (req s y))) (s + 1) n

def chainRequest (header : Nat → BitVec 64) (addr : BitVec 64) (s : Nat) (x : NodeC) : Query :=
  let n := nodeCWords x
  qBlock1 (chainHeader (header s) (nodeCBit120 x) 0) addr n.1 n.2 0#64 0#64 0#64 0#64

theorem chain_add (h : Hash) (req : Nat → NodeC → Query) (x : NodeC) (s m n : Nat) :
    chain h req x s (m + n) = chain h req (chain h req x s m) (s + m) n := by
  induction m generalizing x s with
  | zero => simp [chain]
  | succ m ih =>
    rw [Nat.succ_add, chain, chain, ih]
    simp [Nat.add_assoc, Nat.add_comm 1 m]

theorem guard_form (ri ow lf : Nat) (tree : BitVec 64) (j : Nat) (x : NodeC) :
    outputForm (chainRequest (w0BgsGuard ri ow lf) tree j x) = .chain :=
  by
    change outputForm (reqBgsGuard ri ow lf j tree x) = .chain
    simp [outputForm, wideOutput, firstWotsStep, kindOf_reqBgsGuard]

theorem edge_form (ri ow d idx : Nat) (tree : BitVec 64) (j : Nat) (x : NodeC) :
    outputForm (chainRequest (w0BgsEdge ri ow d idx) tree j x) = .chain :=
  by
    change outputForm (reqBgsEdge ri ow d idx j tree x) = .chain
    simp [outputForm, wideOutput, firstWotsStep, kindOf_reqBgsEdge]

theorem step_form (layer lf ch : Nat) (tree : BitVec 64) (j : Nat) (x : NodeC) :
    outputForm (chainRequest (w0WotsStep layer lf ch) tree j x) = .chain := by
  change outputForm (reqWotsStep layer lf ch j tree x) = _
  apply outputForm_wide
  simp [wideOutput, kindOf_reqWotsStep]

theorem chain_extract (h : Hash) (header : Nat → BitVec 64) (addr : BitVec 64)
    (x y : NodeC) (s n : Nat)
    (form : ∀ j z, outputForm (chainRequest header addr j z) = .chain)
    (clear : Clear h (chainChecks h (chainRequest header addr) x y s n))
    (eq : chain h (chainRequest header addr) x s n = chain h (chainRequest header addr) y s n) :
    x = y := by
  induction n generalizing x y s with
  | zero => exact eq
  | succ n ih =>
    obtain ⟨head, tail⟩ := Clear.cons clear
    have next := ih _ _ (s + 1) tail eq
    have hw := qBlock1_words (head (agree_chain (form s x) next))
    have ht : chainHeader (header s) (nodeCBit120 x) (nodeCBit120 zeroNodeC) =
        chainHeader (header s) (nodeCBit120 y) (nodeCBit120 zeroNodeC) := hw.1
    exact nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) (chainHeader_eq ht).1

theorem chainChecks_first (h : Hash) (req : Nat → NodeC → Query) (x y : NodeC) (s n : Nat)
    (pos : 0 < n) : (req s x, req s y) ∈ chainChecks h req x y s n := by
  cases n with
  | zero => cases pos
  | succ m => exact List.mem_cons_self ..

theorem guard_chain (h : Hash) (r o f : Nat) (t : BitVec 64) (x : NodeC) (s n : Nat) :
    chain h (chainRequest (w0BgsGuard r o f) t) x s n = bgsGuardChainF h r o f t s x n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih => exact ih _ (s + 1)

theorem edge_chain (h : Hash) (r o d i : Nat) (t : BitVec 64) (x : NodeC) (s n : Nat) :
    chain h (chainRequest (w0BgsEdge r o d i) t) x s n = bgsEdgeChainF h r o d i t s x n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih => exact ih _ (s + 1)

theorem wots_chain (h : Hash) (l : Fin 4) (f c : Nat) (t : BitVec 64)
    (x : NodeC) (s n : Nat) :
    chain h (chainRequest (w0WotsStep l.val f c) t) x s n = wotsChainF h l f c t s x n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih => exact ih _ (s + 1)

/-! ### Counter search properties (`findCtrAux` / `findFtsCtrF`) -/

theorem findCtrAux_some (p : Nat → Bool) (fuel start c : Nat)
    (h : findCtrAux p fuel start = some c) :
    start ≤ c ∧ c < start + fuel ∧ p c = true ∧ ∀ j, start ≤ j → j < c → p j = false := by
  induction fuel generalizing start with
  | zero => simp [findCtrAux] at h
  | succ k ih =>
    unfold findCtrAux at h
    cases hp : p start with
    | true =>
      rw [hp, if_pos rfl] at h
      cases h
      exact ⟨le_rfl, by omega, hp, fun j h1 h2 => by omega⟩
    | false =>
      rw [hp, if_neg (by decide)] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (start + 1) h
      refine ⟨by omega, by omega, h3, fun j hlo hhi => ?_⟩
      by_cases hj : j = start
      · subst hj; exact hp
      · exact h4 j (by omega) hhi

theorem findCtrAux_none (p : Nat → Bool) (fuel start : Nat)
    (h : findCtrAux p fuel start = none) :
    ∀ j, start ≤ j → j < start + fuel → p j = false := by
  induction fuel generalizing start with
  | zero => intro j h1 h2; omega
  | succ k ih =>
    unfold findCtrAux at h
    cases hp : p start with
    | true => simp [hp] at h
    | false =>
      rw [hp, if_neg (by decide)] at h
      intro j hlo hhi
      by_cases hj : j = start
      · subst hj; exact hp
      · exact ih (start + 1) h j (by omega) (by omega)

theorem findCtrAux_eq_some (p : Nat → Bool) (fuel start c : Nat)
    (lo : start ≤ c) (hi : c < start + fuel) (good : p c = true)
    (earlier : ∀ j, start ≤ j → j < c → p j = false) :
    findCtrAux p fuel start = some c := by
  cases h : findCtrAux p fuel start with
  | none =>
    have bad := findCtrAux_none p fuel start h c lo hi
    rw [good] at bad
    cases bad
  | some k =>
    obtain ⟨klo, _, kgood, kless⟩ := findCtrAux_some p fuel start k h
    have eq : k = c := by
      rcases lt_trichotomy k c with lt | eq | gt
      · have bad := earlier k klo lt; rw [kgood] at bad; cases bad
      · exact eq
      · have bad := kless c lo gt; rw [good] at bad; cases bad
    rw [eq]

theorem hMsg_accepted_of_signed_counter (h : Hash) (baseSalt : Salt) (m : Message) (c : Nat)
    (t0 t1 : Fin BGS_T_MSG) (found : findFtsCtrF h baseSalt m t0 t1 = some c) :
    hmsgAcceptFor t0 t1 (h (reqHMsgFolded (foldSalt baseSalt c) m)) = true :=
  (findCtrAux_some _ _ _ _ found).2.2.1

theorem hMsg_after_rejected_prefix (h : Hash) (baseSalt : Salt) (m : Message) (c : Nat)
    (t0 t1 : Fin BGS_T_MSG)
    (bound : c < FTS_MAX_CTR + 1)
    (good : hmsgAcceptFor t0 t1 (h (reqHMsgFolded (foldSalt baseSalt c) m)) = true)
    (earlier : ∀ j, j < c → hmsgAcceptFor t0 t1 (h (reqHMsgFolded (foldSalt baseSalt j) m)) = false) :
    findFtsCtrF h baseSalt m t0 t1 = some c :=
  findCtrAux_eq_some _ _ 0 c (Nat.zero_le c) (by omega) good (fun j _ lt => earlier j lt)

/-! ### Ordered binary merge extraction -/

theorem ordered_pair {α : Type} (i : Nat) (a b : α) :
    (if i % 2 = 0 then a else b, if i % 2 = 0 then b else a) = ordered i a b := by
  unfold ordered
  split <;> rfl

theorem ordered_injective {α : Type} (i : Nat) {a b u v : α}
    (eq : ordered i a b = ordered i u v) : a = u ∧ b = v := by
  unfold ordered at eq
  split at eq
  · exact Prod.mk.inj eq
  · exact (Prod.mk.inj eq).symm

theorem ordered_nodes {α : Type} (i : Nat) (node : Nat → α) :
    ordered i (node i) (node (i ^^^ 1)) = (node (2 * (i / 2)), node (2 * (i / 2) + 1)) := by
  obtain ⟨left, right⟩ := child_indices i
  unfold ordered
  split
  next even =>
    simp only [even, if_true] at left right
    exact Prod.ext (congrArg node left) (congrArg node right)
  next odd =>
    simp only [odd, if_false] at left right
    exact Prod.ext (congrArg node left) (congrArg node right)

private theorem pairsM_eq {hdr tree : BitVec 64} {p q : NodeM × NodeM}
    (eq : mergeRequestM hdr tree p = mergeRequestM hdr tree q) : p = q := by
  have hw := qBlock1_words eq
  exact Prod.ext (packNodeM_injective (Prod.ext hw.2.2.1 hw.2.2.2.1))
    (packNodeM_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1))

private theorem pairsC_eq {hdr tree : BitVec 64} {p q : NodeC × NodeC}
    (eq : mergeRequestC hdr tree p = mergeRequestC hdr tree q) : p = q := by
  have hw := qBlock1_words eq
  obtain ⟨hl, hr⟩ := chainHeader_eq hw.1
  exact Prod.ext
    (nodeCWords_bit120_injective (Prod.ext hw.2.2.1 hw.2.2.2.1) hl)
    (nodeCWords_bit120_injective (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1) hr)

theorem merge_extractM (h : Hash) (header : BitVec 64) (tree : BitVec 64) (i : Nat)
    (a b u v : NodeM)
    (clear : Clear h [(mergeRequestM header tree (ordered i a b),
      mergeRequestM header tree (ordered i u v))])
    (eq : Agree (mergeRequestM header tree (ordered i a b))
      (h (mergeRequestM header tree (ordered i a b)))
      (h (mergeRequestM header tree (ordered i u v)))) : a = u ∧ b = v :=
  ordered_injective i (pairsM_eq (clear _ (List.mem_singleton.mpr rfl) eq))

theorem merge_extractC (h : Hash) (header : BitVec 64) (tree : BitVec 64) (i : Nat)
    (a b u v : NodeC)
    (clear : Clear h [(mergeRequestC header tree (ordered i a b),
      mergeRequestC header tree (ordered i u v))])
    (eq : Agree (mergeRequestC header tree (ordered i a b))
      (h (mergeRequestC header tree (ordered i a b)))
      (h (mergeRequestC header tree (ordered i u v)))) : a = u ∧ b = v :=
  ordered_injective i (pairsC_eq (clear _ (List.mem_singleton.mpr rfl) eq))

private theorem div_pow_succ (n k : Nat) : n / 2 ^ (k + 1) = n / 2 ^ k / 2 := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

/-! ### Depth-5 BGS top-tree extraction (`reqBgsTopMerge4` + 4 `reqBgsTopMerge` levels) -/

/-- Recursive Merkle climb above level 4 of the depth-5 BGS top tree. -/
def bgsTopClimbM (h : Hash) (tree : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf0 : NodeC) : Nat → NodeM
  | 0 => loNodeM (h (mergeRequestC (w0BgsTopMerge 4 (u / 2)) tree (ordered u leaf0 uPath0)))
  | k + 1 =>
    let cur := bgsTopClimbM h tree u uPath0 uPath leaf0 k
    if hk : k < 3 then
      let idx := u / 2 ^ (k + 1)
      loNodeM (h (mergeRequestM (w0BgsTopMerge (3 - k) (idx / 2)) tree
        (ordered idx cur (uPath ⟨k, by omega⟩))))
    else cur

theorem bgsVerifyTopClimbF_eq_topClimbM (h : Hash) (tree : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf0 : NodeC) :
    bgsVerifyTopClimbF h tree u uPath0 uPath leaf0 =
      h (mergeRequestM (w0BgsTopMerge 0 0) tree
        (ordered (u / 16) (bgsTopClimbM h tree u uPath0 uPath leaf0 3) (uPath ⟨3, by decide⟩))) := by
  unfold bgsVerifyTopClimbF
  simp only [bgsTopClimbM, show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
    show (2 : Nat) < 3 by decide, ↓reduceDIte]
  simp only [mergeRequestM, mergeRequestC, reqBgsTopMerge, reqBgsTopMerge4, ordered]
  rfl

def topChecks (h : Hash) (sk : Node) (tree : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf0 : NodeC) : List (Query × Query) :=
  let a := bgsTopClimbM h tree u uPath0 uPath leaf0
  let c0 := (mergeRequestC (w0BgsTopMerge 4 (u / 2)) tree (ordered u leaf0 uPath0),
    mergeRequestC (w0BgsTopMerge 4 (u / 2)) tree
      (ordered u (bgsTopLeafC h sk tree u) (bgsTopLeafC h sk tree (u ^^^ 1))))
  let mid := (List.finRange 3).map fun k =>
    let idx := u / 2 ^ (k.val + 1)
    let req := mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
    (req (ordered idx (a k.val) (uPath ⟨k.val, by omega⟩)),
     req (ordered idx (bgsTopNodeM h sk tree k.val idx) (bgsTopNodeM h sk tree k.val (idx ^^^ 1))))
  let top := (mergeRequestM (w0BgsTopMerge 0 0) tree (ordered (u / 16) (a 3) (uPath ⟨3, by decide⟩)),
    mergeRequestM (w0BgsTopMerge 0 0) tree
      (ordered (u / 16) (bgsTopNodeM h sk tree 3 (u / 16)) (bgsTopNodeM h sk tree 3 ((u / 16) ^^^ 1))))
  c0 :: (top :: mid)

theorem top_extract (h : Hash) (sk : Node) (tree : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf0 : NodeC) (hu : u < 32)
    (clear : Clear h (topChecks h sk tree u uPath0 uPath leaf0))
    (root : bgsVerifyTopClimbF h tree u uPath0 uPath leaf0 = bgsRoot256F h sk tree) :
    leaf0 = bgsTopLeafC h sk tree u ∧
      uPath0 = bgsSignUPath0F h sk tree u ∧
      uPath = bgsSignUPathF h sk tree u := by
  let a := bgsTopClimbM h tree u uPath0 uPath leaf0
  obtain ⟨hc0, hrest⟩ := Clear.cons clear
  obtain ⟨htop, hmid⟩ := Clear.cons hrest
  have hdiv4 : u / 16 / 2 = 0 := by omega
  have hrootA : bgsVerifyTopClimbF h tree u uPath0 uPath leaf0 =
      h (mergeRequestM (w0BgsTopMerge 0 0) tree (ordered (u / 16) (a 3) (uPath ⟨3, by decide⟩))) :=
    bgsVerifyTopClimbF_eq_topClimbM h tree u uPath0 uPath leaf0
  have hrootC : bgsRoot256F h sk tree =
      h (mergeRequestM (w0BgsTopMerge 0 0) tree
        (ordered (u / 16) (bgsTopNodeM h sk tree 3 (u / 16)) (bgsTopNodeM h sk tree 3 ((u / 16) ^^^ 1)))) := by
    rw [ordered_nodes (u / 16) (bgsTopNodeM h sk tree 3), hdiv4]
    rfl
  obtain ⟨ha3, hu3⟩ := merge_extractM h (w0BgsTopMerge 0 0) tree (u / 16)
    (a 3) (uPath ⟨3, by decide⟩) (bgsTopNodeM h sk tree 3 (u / 16)) (bgsTopNodeM h sk tree 3 ((u / 16) ^^^ 1))
    (fun p hp => (List.mem_singleton.mp hp) ▸ htop)
    (agree_of_eq _ (hrootA.symm.trans (root.trans hrootC)))
  have pullMid (k : Fin 3)
      (heq : a (k.val + 1) = bgsTopNodeM h sk tree (k.val + 1) (u / 2 ^ (k.val + 2))) :
      a k.val = bgsTopNodeM h sk tree k.val (u / 2 ^ (k.val + 1)) ∧
        uPath ⟨k.val, by omega⟩ = bgsSignUPathF h sk tree u ⟨k.val, by omega⟩ := by
    let idx := u / 2 ^ (k.val + 1)
    have hidx : u / 2 ^ (k.val + 2) = idx / 2 := div_pow_succ u (k.val + 1)
    have hstepA : a (k.val + 1) =
        loNodeM (h (mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
          (ordered idx (a k.val) (uPath ⟨k.val, by omega⟩)))) := by
      simp [a, bgsTopClimbM, k.isLt, idx]
    have hstepC : bgsTopNodeM h sk tree (k.val + 1) (idx / 2) =
        loNodeM (h (mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
          (ordered idx (bgsTopNodeM h sk tree k.val idx) (bgsTopNodeM h sk tree k.val (idx ^^^ 1))))) := by
      rw [ordered_nodes idx (bgsTopNodeM h sk tree k.val), show 3 - k.val = 4 - (k.val + 1) by omega]
      rfl
    rw [hstepA, hidx, hstepC] at heq
    have hmem : (mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
          (ordered idx (a k.val) (uPath ⟨k.val, by omega⟩)),
        mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
          (ordered idx (bgsTopNodeM h sk tree k.val idx) (bgsTopNodeM h sk tree k.val (idx ^^^ 1)))) ∈
        (List.finRange 3).map (fun j : Fin 3 =>
          let i := u / 2 ^ (j.val + 1)
          let req := mergeRequestM (w0BgsTopMerge (3 - j.val) (i / 2)) tree
          (req (ordered i (a j.val) (uPath ⟨j.val, by omega⟩)),
           req (ordered i (bgsTopNodeM h sk tree j.val i) (bgsTopNodeM h sk tree j.val (i ^^^ 1))))) :=
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
    have hform : outputForm (mergeRequestM (w0BgsTopMerge (3 - k.val) (idx / 2)) tree
        (ordered idx (a k.val) (uPath ⟨k.val, by omega⟩))) = .merkle := by
      rw [form_top _ _ _ _ (by omega), if_neg (by omega)]
    exact merge_extractM h _ tree idx _ _ _ _
      (fun p hp => (List.mem_singleton.mp hp) ▸ hmid _ hmem) (agree_merkle hform heq)
  obtain ⟨ha2, hu2⟩ := pullMid ⟨2, by decide⟩ ha3
  obtain ⟨ha1, hu1⟩ := pullMid ⟨1, by decide⟩ ha2
  obtain ⟨ha0, hu0⟩ := pullMid ⟨0, by decide⟩ ha1
  have hstep0A : a 0 = loNodeM (h (mergeRequestC (w0BgsTopMerge 4 (u / 2)) tree (ordered u leaf0 uPath0))) := rfl
  have hstep0C : bgsTopNodeM h sk tree 0 (u / 2) =
      loNodeM (h (mergeRequestC (w0BgsTopMerge 4 (u / 2)) tree
        (ordered u (bgsTopLeafC h sk tree u) (bgsTopLeafC h sk tree (u ^^^ 1))))) := by
    rw [ordered_nodes u (bgsTopLeafC h sk tree)]
    rfl
  rw [show u / 2 ^ (0 + 1) = u / 2 by simp, hstep0A, hstep0C] at ha0
  obtain ⟨hl0, hp0⟩ := merge_extractC h (w0BgsTopMerge 4 (u / 2)) tree u
    leaf0 uPath0 (bgsTopLeafC h sk tree u) (bgsTopLeafC h sk tree (u ^^^ 1))
    (fun p hp => (List.mem_singleton.mp hp) ▸ hc0)
    (agree_merkle (form_top4 ..) ha0)
  refine ⟨hl0, hp0, funext fun j => ?_⟩
  fin_cases j
  · exact hu0
  · exact hu1
  · exact hu2
  · exact hu3

/-! ### Pure power-of-2 XMSS extraction -/

/-- Full 256-bit XMSS top output before conversion to a public key. -/
def xmssClimb256F (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (auth : Fin (htH l) → NodeM) (leaf : NodeM) : BitVec 256 :=
  let h1 := htH l - 1
  let cur := xmssClimbMF h l lf tree auth leaf h1 (Nat.sub_le ..)
  let idx := lf / 2 ^ h1
  let sib := auth ⟨h1, by have := htH_pos l; omega⟩
  h (mergeRequestM (w0XmssNode l.val (htH l) (idx / 2)) tree (ordered idx cur sib))

def xmssCheck (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64) (idx : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) (k : Fin (htH l)) : Query × Query :=
  let i := idx / 2 ^ k.val
  let cur := xmssClimbMF h l idx tree auth leaf k.val (Nat.le_of_lt k.isLt)
  let canon := xmssNodeMF h sk l tree k.val
  let req := mergeRequestM (w0XmssNode l.val (k.val + 1) (i / 2)) tree
  (req (ordered i cur (auth k)), req (ordered i (canon i) (canon (i ^^^ 1))))

def xmssChecks (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64) (idx : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) : List (Query × Query) :=
  (List.finRange (htH l)).map (xmssCheck h sk l tree idx leaf auth)

/-- Agreement at the top of an XMSS layer: full 256 bits on layers `0..2`, low 128 bits on layer `3`. -/
def TopMatch (l : Fin 4) (r r' : BitVec 256) : Prop :=
  if l = 3 then r.extractLsb' 0 128 = r'.extractLsb' 0 128 else r = r'

theorem TopMatch.of_eq (l : Fin 4) {r r' : BitVec 256} (e : r = r') : TopMatch l r r' := by
  subst e
  unfold TopMatch
  split <;> rfl

theorem agree_top {l : Fin 4} {p : Nat} {tree : BitVec 64} {pr : NodeM × NodeM} {r r' : BitVec 256}
    (m : TopMatch l r r') : Agree (mergeRequestM (w0XmssNode l.val (htH l) p) tree pr) r r' := by
  have hh := htH_lt_16 l
  unfold TopMatch at m
  split at m
  next e =>
    unfold Agree
    rw [form_xmss l (htH l) p tree pr hh, if_pos rfl, if_pos e]
    exact congrArg BlindCore.Label.low m
  next =>
    exact agree_of_eq _ m

theorem xmss_prefix_extract (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64) (idx : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM)
    (clear : ∀ j : Fin (htH l), j.val + 1 < htH l → Clear h [xmssCheck h sk l tree idx leaf auth j])
    (k : Nat) (hk : k < htH l)
    (eq : xmssClimbMF h l idx tree auth leaf k (Nat.le_of_lt hk) = xmssNodeMF h sk l tree k (idx / 2 ^ k)) :
    leaf = wotsLeafF h sk l tree idx ∧
      ∀ j : Fin (htH l), j.val < k → auth j = xmssAuthF h sk l tree idx j := by
  let c := xmssNodeMF h sk l tree
  change xmssClimbMF h l idx tree auth leaf k (Nat.le_of_lt hk) = c k (idx / 2 ^ k) at eq
  induction k with
  | zero =>
    exact ⟨by simpa only [xmssClimbMF, c, xmssNodeMF, pow_zero, Nat.div_one] using eq,
      fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
  | succ k ih =>
    have bound : k < htH l := by omega
    let j : Fin (htH l) := ⟨k, bound⟩
    let i := idx / 2 ^ k
    have hc : idx / 2 ^ (k + 1) = i / 2 := div_pow_succ idx k
    let req := mergeRequestM (w0XmssNode l.val (k + 1) (i / 2)) tree
    let cur := xmssClimbMF h l idx tree auth leaf k (Nat.le_of_lt bound)
    have hstepA : xmssClimbMF h l idx tree auth leaf (k + 1) (Nat.le_of_lt hk) =
        loNodeM (h (req (ordered i cur (auth j)))) := by
      unfold xmssClimbMF
      simp only [req, mergeRequestM, reqXmssNode, ordered, i, cur, j]
    have hstepC : c (k + 1) (i / 2) =
        loNodeM (h (req (ordered i (c k i) (c k (i ^^^ 1))))) := by
      rw [ordered_nodes i (c k)]
      rfl
    rw [hstepA, hc, hstepC] at eq
    have merkle : outputForm (req (ordered i cur (auth j))) = .merkle := by
      rw [form_xmss l (k + 1) (i / 2) tree _ (by have := htH_lt_16 l; omega), if_neg (by omega)]
    obtain ⟨hx, hAuth⟩ := merge_extractM h _ tree i cur (auth j) (c k i) (c k (i ^^^ 1))
      (clear j hk) (agree_merkle merkle eq)
    obtain ⟨atLeaf, lower⟩ := ih bound hx
    refine ⟨atLeaf, fun u hu => ?_⟩
    by_cases last : u.val = k
    · exact (Fin.ext last : u = j) ▸ hAuth
    · exact lower u (by omega)

theorem xmss_extract (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64) (idx : Nat)
    (leaf : NodeM) (auth : Fin (htH l) → NodeM) (hi : idx < 2 ^ htH l)
    (clear : Clear h (xmssChecks h sk l tree idx leaf auth))
    (top : TopMatch l (xmssClimb256F h l idx tree auth leaf) (xmssRoot256F h sk l tree)) :
    leaf = wotsLeafF h sk l tree idx ∧ auth = xmssAuthF h sk l tree idx := by
  let c := xmssNodeMF h sk l tree
  have hH := htH_pos l
  have hk0 : htH l - 1 + 1 = htH l := Nat.sub_add_cancel hH
  have hpow : 2 ^ htH l = 2 ^ (htH l - 1) * 2 := by rw [← pow_succ, hk0]
  have hi2 : idx / 2 ^ (htH l - 1) / 2 = 0 := by
    have : idx / 2 ^ (htH l - 1) < 2 := Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hi)
    exact Nat.div_eq_of_lt this
  let h1 := htH l - 1
  let jTop : Fin (htH l) := ⟨h1, by omega⟩
  let iTop := idx / 2 ^ h1
  let curTop := xmssClimbMF h l idx tree auth leaf h1 (Nat.sub_le ..)
  have mem : (mergeRequestM (w0XmssNode l.val (htH l) (iTop / 2)) tree (ordered iTop curTop (auth jTop)),
      mergeRequestM (w0XmssNode l.val (htH l) (iTop / 2)) tree
        (ordered iTop (c h1 iTop) (c h1 (iTop ^^^ 1)))) ∈
      xmssChecks h sk l tree idx leaf auth := by
    unfold xmssChecks
    refine List.mem_map.mpr ⟨jTop, List.mem_finRange jTop, ?_⟩
    have hj : jTop.val + 1 = htH l := hk0
    unfold xmssCheck
    rw [hj]
  have honest : xmssRoot256F h sk l tree =
      h (mergeRequestM (w0XmssNode l.val (htH l) (iTop / 2)) tree
        (ordered iTop (c h1 iTop) (c h1 (iTop ^^^ 1)))) := by
    rw [ordered_nodes iTop (c h1), hi2]
    rfl
  have tm : TopMatch l
      (h (mergeRequestM (w0XmssNode l.val (htH l) (iTop / 2)) tree (ordered iTop curTop (auth jTop))))
      (h (mergeRequestM (w0XmssNode l.val (htH l) (iTop / 2)) tree
        (ordered iTop (c h1 iTop) (c h1 (iTop ^^^ 1))))) := by
    rw [← honest]
    exact top
  obtain ⟨hx, hAuthTop⟩ := merge_extractM h _ tree iTop curTop (auth jTop)
    (c h1 iTop) (c h1 (iTop ^^^ 1))
    (fun p hp => (List.mem_singleton.mp hp) ▸ clear _ mem) (agree_top tm)
  obtain ⟨atLeaf, lower⟩ := xmss_prefix_extract h sk l tree idx leaf auth
    (fun j _ p hp => clear p ((List.mem_singleton.mp hp).symm ▸
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)) h1 (by omega) hx
  refine ⟨atLeaf, funext fun u => ?_⟩
  by_cases last : u.val = h1
  · exact (Fin.ext last : u = jTop) ▸ hAuthTop
  · exact lower u (by omega)

/-! ### BGS 12-round extraction -/

theorem bgsMerge_collision (h : Hash) (ri ow d p i : Nat) (tree : BitVec 64)
    (a b u v : NodeC) (checks : List (Query × Query))
    (clear : Clear h ((mergeRequestC (w0BgsMerge ri ow d p) tree (ordered i a b),
      mergeRequestC (w0BgsMerge ri ow d p) tree (ordered i u v)) :: checks))
    (eq : loNodeC (h (mergeRequestC (w0BgsMerge ri ow d p) tree (ordered i a b))) =
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d p) tree (ordered i u v)))) :
    a = u ∧ b = v :=
  ordered_injective i (pairsC_eq (clear _ (List.mem_cons_self ..)
    (agree_chain (form_bgsMerge ri ow d p tree (ordered i a b)) eq)))

/-- Recursive 4-level climb from a BGS leaf output `leafVal` (shared by rounds `0..10`). -/
def bgsClimb4From (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leafVal : NodeC) : Nat → NodeC
  | 0 => leafVal
  | k + 1 =>
    let cur := bgsClimb4From h tree ri ow lf digs edges leafVal k
    if hk : k < 4 then
      let d := 3 - k
      let i := lf / 2 ^ k
      let sib := i ^^^ 1
      let cap := rowCap ri d
      let dig := digs ⟨d, by omega⟩
      let myEnd := bgsEdgeChainF h ri ow d i tree 0 cur cap
      let sibEnd := bgsEdgeChainF h ri ow d sib tree (cap - dig) (edges ⟨d, by omega⟩) dig
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree (ordered i myEnd sibEnd)))
    else cur

/-- Recursive 3-level climb from a BGS leaf output `leafVal` (round `11`). -/
def bgsClimb3From (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 3 → Nat) (edges : Fin 3 → NodeC) (leafVal : NodeC) : Nat → NodeC
  | 0 => leafVal
  | k + 1 =>
    let cur := bgsClimb3From h tree ow lf digs edges leafVal k
    if hk : k < 3 then
      let d := 2 - k
      let i := lf / 2 ^ k
      let sib := i ^^^ 1
      let cap := capListL d
      let dig := digs ⟨d, by omega⟩
      let myEnd := bgsEdgeChainF h 11 ow d i tree 0 cur cap
      let sibEnd := bgsEdgeChainF h 11 ow d sib tree (cap - dig) (edges ⟨d, by omega⟩) dig
      loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree (ordered i myEnd sibEnd)))
    else cur

theorem bgsClimbGL4C_eq_from (h : Hash) (tree : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (childRoot : NodeC) :
    bgsClimbGL4C h tree ri ow lf digs edges childRoot =
      bgsClimb4From h tree ri ow lf digs edges
        (loNodeC (h (reqBgsLeaf ri ow lf tree zeroNodeC childRoot))) 4 := by
  unfold bgsClimbGL4C
  simp only [bgsClimb4From, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceDIte]
  simp only [mergeRequestC, reqBgsMerge, ordered]
  rfl

theorem bgsClimbG4C_eq_from (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 5 → Nat) (sg : BgsRoundG4Sig) (childRoot : NodeC) :
    bgsClimbG4C h tree ow lf digs sg childRoot =
      bgsClimb4From h tree 5 ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges
        (loNodeC (h (reqBgsLeaf 5 ow lf tree
          (bgsGuardChainF h 5 ow lf tree (capListG 4 - digs ⟨4, by decide⟩) sg.guard (digs ⟨4, by decide⟩))
          childRoot))) 4 := by
  unfold bgsClimbG4C
  simp only [bgsClimb4From, show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
    show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, ↓reduceDIte]
  simp only [mergeRequestC, reqBgsMerge, ordered]
  rfl

theorem bgsClimbG3C_eq_from (h : Hash) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sg : BgsRoundG3Sig) :
    bgsClimbG3C h tree ow lf digs sg =
      bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges
        (loNodeC (h (reqBgsLeaf 11 ow lf tree
          (bgsGuardChainF h 11 ow lf tree (capListL 3 - digs ⟨3, by decide⟩) sg.guard (digs ⟨3, by decide⟩))
          zeroNodeC))) 3 := by
  unfold bgsClimbG3C
  simp only [bgsClimb3From, show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
    show (2 : Nat) < 3 by decide, ↓reduceDIte]
  simp only [mergeRequestC, reqBgsMerge, ordered]
  rfl

/-- Collision checks for one merge level `k : Fin 4` (`d = 3 - k`) of a 4-level BGS round (`ri ≠ 11`). -/
def bgsLevelChecks4 (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC)
    (cur : NodeC) (k : Fin 4) : List (Query × Query) :=
  let d := 3 - k.val
  let cap := rowCap ri d
  let dig := digs ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree ri ow nextRoot k.val
  let rp := chainRequest (w0BgsEdge ri ow d i) tree
  let rs := chainRequest (w0BgsEdge ri ow d sib) tree
  let req := mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
  let v := edges ⟨d, by omega⟩
  let honestStart := chain h rs (raw sib) 0 (cap - dig)
  let pathEnd := chain h rp cur 0 cap
  let sibEnd := chain h rs v (cap - dig) dig
  let honestPathEnd := chain h rp (raw i) 0 cap
  let honestSibEnd := chain h rs (raw sib) 0 cap
  (req (ordered i pathEnd sibEnd), req (ordered i honestPathEnd honestSibEnd)) ::
    (chainChecks h rp cur (raw i) 0 cap ++
      chainChecks h rs v honestStart (cap - dig) dig)

theorem bgs_level_extract4 (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (hri11 : ri ≠ 11) (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat)
    (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val)
    (edges : Fin 4 → NodeC) (cur : NodeC) (k : Fin 4)
    (clear : Clear h (bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges cur k))
    (eq :
      let d := 3 - k.val
      let i := lf / 2 ^ k.val
      let sib := i ^^^ 1
      let cap := rowCap ri d
      let dig := digs ⟨d, by omega⟩
      let myEnd := bgsEdgeChainF h ri ow d i tree 0 cur cap
      let sibEnd := bgsEdgeChainF h ri ow d sib tree (cap - dig) (edges ⟨d, by omega⟩) dig
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree (ordered i myEnd sibEnd))) =
        bgsSubtreeF h sk tree ri ow nextRoot (k.val + 1) (i / 2)) :
    cur = bgsSubtreeF h sk tree ri ow nextRoot k.val (lf / 2 ^ k.val) ∧
      edges ⟨3 - k.val, by omega⟩ =
        bgsEdgeChainF h ri ow (3 - k.val) ((lf / 2 ^ k.val) ^^^ 1) tree 0
          (bgsSubtreeF h sk tree ri ow nextRoot k.val ((lf / 2 ^ k.val) ^^^ 1))
          (rowCap ri (3 - k.val) - digs ⟨3 - k.val, by omega⟩) := by
  let d := 3 - k.val
  let cap := rowCap ri d
  let dig := digs ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree ri ow nextRoot k.val
  let rp := chainRequest (w0BgsEdge ri ow d i) tree
  let rs := chainRequest (w0BgsEdge ri ow d sib) tree
  let v := edges ⟨d, by omega⟩
  have hsub : bgsSubtreeF h sk tree ri ow nextRoot (k.val + 1) (i / 2) =
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
        (ordered i (chain h rp (raw i) 0 cap) (chain h rs (raw sib) 0 cap)))) := by
    rw [ordered_nodes i (fun x => chain h (chainRequest (w0BgsEdge ri ow d x) tree) (raw x) 0 cap)]
    rw [edge_chain, edge_chain]
    unfold bgsSubtreeF
    dsimp only
    have hdd : rowDepth ri - (k.val + 1) = d := by
      have hrd : rowDepth ri = 4 := by simp [rowDepth, hri11]
      omega
    rw [hdd]; rfl
  have hEq' :
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
        (ordered i (chain h rp cur 0 cap) (chain h rs v (cap - dig) dig)))) =
      loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree
        (ordered i (chain h rp (raw i) 0 cap) (chain h rs (raw sib) 0 cap)))) := by
    rw [← hsub]
    dsimp only [rp, rs, cap, dig, v]
    rw [edge_chain, edge_chain]
    exact eq
  obtain ⟨hPathEnd, hSibEnd⟩ := bgsMerge_collision h ri ow d (i / 2) i tree _ _ _ _ _ clear hEq'
  obtain ⟨hPathClear, hSibClear⟩ := (Clear.cons clear).2.append
  have hCur : cur = raw i :=
    chain_extract h (w0BgsEdge ri ow d i) tree cur (raw i) 0 cap
      (edge_form ri ow d i tree) hPathClear hPathEnd
  have hSplit : chain h rs (raw sib) 0 cap =
      chain h rs (chain h rs (raw sib) 0 (cap - dig)) (cap - dig) dig := by
    have hadd := chain_add h rs (raw sib) 0 (cap - dig) dig
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨d, by omega⟩)] at hadd
    exact hadd
  have hSib : v = chain h rs (raw sib) 0 (cap - dig) :=
    chain_extract h (w0BgsEdge ri ow d sib) tree v (chain h rs (raw sib) 0 (cap - dig))
      (cap - dig) dig (edge_form ri ow d sib tree) hSibClear (hSibEnd.trans hSplit)
  exact ⟨hCur, hSib.trans (edge_chain ..)⟩

def bgsLevels4Checks (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leafVal : NodeC) :
    List (Query × Query) :=
  (List.finRange 4).flatMap fun k =>
    bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges
      (bgsClimb4From h tree ri ow lf digs edges leafVal k.val) k

theorem bgs_levels4_extract (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (hri11 : ri ≠ 11) (hlf : lf < 16) (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat)
    (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val)
    (edges : Fin 4 → NodeC) (leafVal : NodeC)
    (clear : Clear h (bgsLevels4Checks h sk tree ri ow lf nextRoot digs edges leafVal))
    (eq : bgsClimb4From h tree ri ow lf digs edges leafVal 4 =
      bgsSubtreeF h sk tree ri ow nextRoot 4 0) :
    leafVal = bgsSubtreeF h sk tree ri ow nextRoot 0 lf ∧
      edges = bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot := by
  have lvlClear (k : Fin 4) :
      Clear h (bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges
        (bgsClimb4From h tree ri ow lf digs edges leafVal k.val) k) :=
    clear.mono (fun p hp => List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hp⟩)
  have step (k : Fin 4)
      (he : bgsClimb4From h tree ri ow lf digs edges leafVal (k.val + 1) =
        bgsSubtreeF h sk tree ri ow nextRoot (k.val + 1) (lf / 2 ^ k.val / 2)) :
      bgsClimb4From h tree ri ow lf digs edges leafVal k.val =
        bgsSubtreeF h sk tree ri ow nextRoot k.val (lf / 2 ^ k.val) ∧
      edges ⟨3 - k.val, by omega⟩ =
        bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot ⟨3 - k.val, by omega⟩ := by
    have he' :
        let d := 3 - k.val
        let i := lf / 2 ^ k.val
        let sib := i ^^^ 1
        let cap := rowCap ri d
        let dig := digs ⟨d, by omega⟩
        let myEnd := bgsEdgeChainF h ri ow d i tree 0
          (bgsClimb4From h tree ri ow lf digs edges leafVal k.val) cap
        let sibEnd := bgsEdgeChainF h ri ow d sib tree (cap - dig) (edges ⟨d, by omega⟩) dig
        loNodeC (h (mergeRequestC (w0BgsMerge ri ow d (i / 2)) tree (ordered i myEnd sibEnd))) =
          bgsSubtreeF h sk tree ri ow nextRoot (k.val + 1) (i / 2) := by
      simpa only [bgsClimb4From, k.isLt, ↓reduceDIte] using he
    obtain ⟨h1, h2⟩ := bgs_level_extract4 h sk tree ri ow lf hri11 nextRoot digs hle edges
      (bgsClimb4From h tree ri ow lf digs edges leafVal k.val) k (lvlClear k) he'
    refine ⟨h1, ?_⟩
    simpa only [bgsSignRoundGL4F, show 3 - (3 - k.val) = k.val by omega] using h2
  have hdiv4 : lf / 2 ^ 3 / 2 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlf
  obtain ⟨hc3, he0⟩ := step ⟨3, by decide⟩ (by simpa only [hdiv4] using eq)
  obtain ⟨hc2, he1⟩ := step ⟨2, by decide⟩ (by simpa only [← div_pow_succ] using hc3)
  obtain ⟨hc1, he2⟩ := step ⟨1, by decide⟩ (by simpa only [← div_pow_succ] using hc2)
  obtain ⟨hc0, he3⟩ := step ⟨0, by decide⟩ (by simpa only [← div_pow_succ] using hc1)
  refine ⟨by simpa only [bgsClimb4From, pow_zero, Nat.div_one] using hc0, funext fun j => ?_⟩
  fin_cases j
  · exact he0
  · exact he1
  · exact he2
  · exact he3

/-- Collision checks for a guardless 4-level BGS round (`ri ∈ {0..4, 6..10}`). -/
def bgsRoundChecksGL4 (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (child : NodeC) :
    List (Query × Query) :=
  let leafQ := reqBgsLeaf ri ow lf tree zeroNodeC child
  let honestLeafQ := reqBgsLeaf ri ow lf tree zeroNodeC (nextRoot lf)
  (leafQ, honestLeafQ) :: bgsLevels4Checks h sk tree ri ow lf nextRoot digs edges (loNodeC (h leafQ))

theorem bgs_round_extractGL4 (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (hri11 : ri ≠ 11) (hri5 : ri ≠ 5) (hlf : lf < 16)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat)
    (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val)
    (edges : Fin 4 → NodeC) (child : NodeC)
    (clear : Clear h (bgsRoundChecksGL4 h sk tree ri ow lf nextRoot digs edges child))
    (eq : bgsClimbGL4C h tree ri ow lf digs edges child =
      bgsSubtreeF h sk tree ri ow nextRoot 4 0) :
    edges = bgsSignRoundGL4F h sk tree ri ow lf digs nextRoot ∧ child = nextRoot lf := by
  obtain ⟨hLeafC, hLvlsC⟩ := Clear.cons clear
  rw [bgsClimbGL4C_eq_from] at eq
  obtain ⟨hLeafEq, hEdges⟩ := bgs_levels4_extract h sk tree ri ow lf hri11 hlf nextRoot digs hle
    edges (loNodeC (h (reqBgsLeaf ri ow lf tree zeroNodeC child))) hLvlsC eq
  have hSub0 : bgsSubtreeF h sk tree ri ow nextRoot 0 lf =
      loNodeC (h (reqBgsLeaf ri ow lf tree zeroNodeC (nextRoot lf))) := by
    unfold bgsSubtreeF
    have hg : rowHasGuard ri = false := by simp [rowHasGuard, hri5, hri11]
    rw [hg]; rfl
  rw [hSub0] at hLeafEq
  have hQEq := hLeafC (agree_chain (form_leaf ri ow lf tree zeroNodeC child) hLeafEq)
  exact ⟨hEdges, (reqBgsLeaf_payload_injective ri ow lf tree hQEq).2⟩

/-- Collision checks for guarded round 5 (`shapeG`, depth 4 + guard). -/
def bgsRoundChecksG4 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 5 → Nat) (sg : BgsRoundG4Sig) (child : NodeC) :
    List (Query × Query) :=
  let gDig := digs ⟨4, by decide⟩
  let gCap := capListG 4
  let rg := chainRequest (w0BgsGuard 5 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 5 ow lf tree sk))
  let gTop := chain h rg sg.guard (gCap - gDig) gDig
  let gHonestTop := chain h rg gSk 0 gCap
  let gHonestStart := chain h rg gSk 0 (gCap - gDig)
  let leafQ := reqBgsLeaf 5 ow lf tree gTop child
  let honestLeafQ := reqBgsLeaf 5 ow lf tree gHonestTop (nextRoot lf)
  (leafQ, honestLeafQ) ::
    (chainChecks h rg sg.guard gHonestStart (gCap - gDig) gDig ++
      bgsLevels4Checks h sk tree 5 ow lf nextRoot (fun d => digs ⟨d.val, by omega⟩) sg.edges
        (loNodeC (h leafQ)))

theorem bgs_round_extractG4 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (hlf : lf < 16) (nextRoot : Nat → NodeC) (digs : Fin 5 → Nat)
    (hle : ∀ j : Fin 5, digs j ≤ capListG j.val)
    (sg : BgsRoundG4Sig) (child : NodeC)
    (clear : Clear h (bgsRoundChecksG4 h sk tree ow lf nextRoot digs sg child))
    (eq : bgsClimbG4C h tree ow lf digs sg child =
      bgsSubtreeF h sk tree 5 ow nextRoot 4 0) :
    sg = bgsSignRoundG4F h sk tree ow lf digs nextRoot ∧ child = nextRoot lf := by
  let gDig := digs ⟨4, by decide⟩
  let gCap := capListG 4
  let rg := chainRequest (w0BgsGuard 5 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 5 ow lf tree sk))
  obtain ⟨hLeafC, hRest⟩ := Clear.cons clear
  obtain ⟨hGuardC, hLvlsC⟩ := hRest.append
  rw [bgsClimbG4C_eq_from] at eq
  have hrc5 : ∀ j : Fin 4, digs ⟨j.val, by omega⟩ ≤ rowCap 5 j.val :=
    fun j => hle ⟨j.val, by omega⟩
  have eq' : bgsClimb4From h tree 5 ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges
      (loNodeC (h (reqBgsLeaf 5 ow lf tree (chain h rg sg.guard (gCap - gDig) gDig) child))) 4 =
      bgsSubtreeF h sk tree 5 ow nextRoot 4 0 := by
    dsimp only [rg, gCap, gDig]
    rw [guard_chain]
    exact eq
  obtain ⟨hLeafEq, hEdges⟩ := bgs_levels4_extract h sk tree 5 ow lf (by decide) hlf nextRoot
    (fun d => digs ⟨d.val, by omega⟩) hrc5 sg.edges
    (loNodeC (h (reqBgsLeaf 5 ow lf tree (chain h rg sg.guard (gCap - gDig) gDig) child)))
    hLvlsC eq'
  have hSub0 : bgsSubtreeF h sk tree 5 ow nextRoot 0 lf =
      loNodeC (h (reqBgsLeaf 5 ow lf tree (chain h rg gSk 0 gCap) (nextRoot lf))) := by
    dsimp only [rg, gCap, gSk]
    rw [guard_chain]
    rfl
  rw [hSub0] at hLeafEq
  have hQEq := hLeafC (agree_chain (form_leaf 5 ow lf tree _ child) hLeafEq)
  obtain ⟨hGTop, hChild⟩ := reqBgsLeaf_payload_injective 5 ow lf tree hQEq
  have hSplit : chain h rg gSk 0 gCap = chain h rg (chain h rg gSk 0 (gCap - gDig)) (gCap - gDig) gDig := by
    have hadd := chain_add h rg gSk 0 (gCap - gDig) gDig
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨4, by decide⟩)] at hadd
    exact hadd
  have hGuard : sg.guard = chain h rg gSk 0 (gCap - gDig) :=
    chain_extract h (w0BgsGuard 5 ow lf) tree sg.guard (chain h rg gSk 0 (gCap - gDig))
      (gCap - gDig) gDig (guard_form 5 ow lf tree) hGuardC (hGTop.trans hSplit)
  refine ⟨?_, hChild⟩
  cases sg
  simp only [bgsSignRoundG4F, BgsRoundG4Sig.mk.injEq]
  refine ⟨hGuard.trans (guard_chain ..), ?_⟩
  exact hEdges

/-- Collision checks for one merge level `k : Fin 3` (`d = 2 - k`) of terminal round `11`. -/
def bgsLevelChecks3 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 3 → Nat) (edges : Fin 3 → NodeC) (cur : NodeC) (k : Fin 3) :
    List (Query × Query) :=
  let d := 2 - k.val
  let cap := capListL d
  let dig := digs ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k.val
  let rp := chainRequest (w0BgsEdge 11 ow d i) tree
  let rs := chainRequest (w0BgsEdge 11 ow d sib) tree
  let req := mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree
  let v := edges ⟨d, by omega⟩
  let honestStart := chain h rs (raw sib) 0 (cap - dig)
  let pathEnd := chain h rp cur 0 cap
  let sibEnd := chain h rs v (cap - dig) dig
  let honestPathEnd := chain h rp (raw i) 0 cap
  let honestSibEnd := chain h rs (raw sib) 0 cap
  (req (ordered i pathEnd sibEnd), req (ordered i honestPathEnd honestSibEnd)) ::
    (chainChecks h rp cur (raw i) 0 cap ++
      chainChecks h rs v honestStart (cap - dig) dig)

theorem bgs_level_extract3 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 3 → Nat) (hle : ∀ j : Fin 3, digs j ≤ capListL j.val)
    (edges : Fin 3 → NodeC) (cur : NodeC) (k : Fin 3)
    (clear : Clear h (bgsLevelChecks3 h sk tree ow lf digs edges cur k))
    (eq :
      let d := 2 - k.val
      let i := lf / 2 ^ k.val
      let sib := i ^^^ 1
      let cap := capListL d
      let dig := digs ⟨d, by omega⟩
      let myEnd := bgsEdgeChainF h 11 ow d i tree 0 cur cap
      let sibEnd := bgsEdgeChainF h 11 ow d sib tree (cap - dig) (edges ⟨d, by omega⟩) dig
      loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree (ordered i myEnd sibEnd))) =
        bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) (k.val + 1) (i / 2)) :
    cur = bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k.val (lf / 2 ^ k.val) ∧
      edges ⟨2 - k.val, by omega⟩ =
        bgsEdgeChainF h 11 ow (2 - k.val) ((lf / 2 ^ k.val) ^^^ 1) tree 0
          (bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k.val ((lf / 2 ^ k.val) ^^^ 1))
          (capListL (2 - k.val) - digs ⟨2 - k.val, by omega⟩) := by
  let d := 2 - k.val
  let cap := capListL d
  let dig := digs ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k.val
  let rp := chainRequest (w0BgsEdge 11 ow d i) tree
  let rs := chainRequest (w0BgsEdge 11 ow d sib) tree
  let v := edges ⟨d, by omega⟩
  have hsub : bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) (k.val + 1) (i / 2) =
      loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree
        (ordered i (chain h rp (raw i) 0 cap) (chain h rs (raw sib) 0 cap)))) := by
    rw [ordered_nodes i (fun x => chain h (chainRequest (w0BgsEdge 11 ow d x) tree) (raw x) 0 cap)]
    rw [edge_chain, edge_chain]
    unfold bgsSubtreeF
    dsimp only
    have hdd : rowDepth 11 - (k.val + 1) = d := by
      have hrd : rowDepth 11 = 3 := rfl
      omega
    have hrc : rowCap 11 = capListL := funext fun _ => rfl
    rw [hdd, hrc]; rfl
  have hEq' :
      loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree
        (ordered i (chain h rp cur 0 cap) (chain h rs v (cap - dig) dig)))) =
      loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree
        (ordered i (chain h rp (raw i) 0 cap) (chain h rs (raw sib) 0 cap)))) := by
    rw [← hsub]
    dsimp only [rp, rs, cap, dig, v]
    rw [edge_chain, edge_chain]
    exact eq
  obtain ⟨hPathEnd, hSibEnd⟩ := bgsMerge_collision h 11 ow d (i / 2) i tree _ _ _ _ _ clear hEq'
  obtain ⟨hPathClear, hSibClear⟩ := (Clear.cons clear).2.append
  have hCur : cur = raw i :=
    chain_extract h (w0BgsEdge 11 ow d i) tree cur (raw i) 0 cap
      (edge_form 11 ow d i tree) hPathClear hPathEnd
  have hSplit : chain h rs (raw sib) 0 cap =
      chain h rs (chain h rs (raw sib) 0 (cap - dig)) (cap - dig) dig := by
    have hadd := chain_add h rs (raw sib) 0 (cap - dig) dig
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨d, by omega⟩)] at hadd
    exact hadd
  have hSib : v = chain h rs (raw sib) 0 (cap - dig) :=
    chain_extract h (w0BgsEdge 11 ow d sib) tree v (chain h rs (raw sib) 0 (cap - dig))
      (cap - dig) dig (edge_form 11 ow d sib tree) hSibClear (hSibEnd.trans hSplit)
  exact ⟨hCur, hSib.trans (edge_chain ..)⟩

def bgsRoundChecksG3 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sg : BgsRoundG3Sig) : List (Query × Query) :=
  let gDig := digs ⟨3, by decide⟩
  let gCap := capListL 3
  let rg := chainRequest (w0BgsGuard 11 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 11 ow lf tree sk))
  let gTop := chain h rg sg.guard (gCap - gDig) gDig
  let gHonestTop := chain h rg gSk 0 gCap
  let gHonestStart := chain h rg gSk 0 (gCap - gDig)
  let leafQ := reqBgsLeaf 11 ow lf tree gTop zeroNodeC
  let honestLeafQ := reqBgsLeaf 11 ow lf tree gHonestTop zeroNodeC
  (leafQ, honestLeafQ) ::
    (chainChecks h rg sg.guard gHonestStart (gCap - gDig) gDig ++
      (List.finRange 3).flatMap fun k =>
        bgsLevelChecks3 h sk tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges
          (bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges (loNodeC (h leafQ)) k.val) k)

theorem bgs_round_extractG3 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (hlf : lf < 8) (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ capListL j.val)
    (sg : BgsRoundG3Sig)
    (clear : Clear h (bgsRoundChecksG3 h sk tree ow lf digs sg))
    (eq : bgsClimbG3C h tree ow lf digs sg = bgsRoundRootC h sk tree 0 ow) :
    sg = bgsSignRoundG3F h sk tree ow lf digs := by
  let gDig := digs ⟨3, by decide⟩
  let gCap := capListL 3
  let rg := chainRequest (w0BgsGuard 11 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 11 ow lf tree sk))
  let leafVal := loNodeC (h (reqBgsLeaf 11 ow lf tree (chain h rg sg.guard (gCap - gDig) gDig) zeroNodeC))
  obtain ⟨hLeafC, hRest⟩ := Clear.cons clear
  obtain ⟨hGuardC, hLvlsC⟩ := hRest.append
  rw [bgsClimbG3C_eq_from] at eq
  have lvlClear (k : Fin 3) :
      Clear h (bgsLevelChecks3 h sk tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges
        (bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal k.val) k) :=
    hLvlsC.mono (fun p hp => List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hp⟩)
  have step (k : Fin 3)
      (he : bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal (k.val + 1) =
        bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) (k.val + 1) (lf / 2 ^ k.val / 2)) :
      bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal k.val =
        bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) k.val (lf / 2 ^ k.val) ∧
      sg.edges ⟨2 - k.val, by omega⟩ =
        (bgsSignRoundG3F h sk tree ow lf digs).edges ⟨2 - k.val, by omega⟩ := by
    have he' :
        let d := 2 - k.val
        let i := lf / 2 ^ k.val
        let sib := i ^^^ 1
        let cap := capListL d
        let dig := digs ⟨d, by omega⟩
        let myEnd := bgsEdgeChainF h 11 ow d i tree 0
          (bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal k.val) cap
        let sibEnd := bgsEdgeChainF h 11 ow d sib tree (cap - dig) (sg.edges ⟨d, by omega⟩) dig
        loNodeC (h (mergeRequestC (w0BgsMerge 11 ow d (i / 2)) tree (ordered i myEnd sibEnd))) =
          bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) (k.val + 1) (i / 2) := by
      simpa only [bgsClimb3From, k.isLt, ↓reduceDIte] using he
    obtain ⟨h1, h2⟩ := bgs_level_extract3 h sk tree ow lf (fun d => digs ⟨d.val, by omega⟩)
      (fun j => hle ⟨j.val, by omega⟩) sg.edges
      (bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal k.val) k
      (lvlClear k) he'
    refine ⟨h1, ?_⟩
    simpa only [bgsSignRoundG3F, show 2 - (2 - k.val) = k.val by omega] using h2
  have hdiv3 : lf / 2 ^ 2 / 2 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlf
  have eq' : bgsClimb3From h tree ow lf (fun d => digs ⟨d.val, by omega⟩) sg.edges leafVal 3 =
      bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) 3 (lf / 2 ^ 2 / 2) := by
    rw [hdiv3]
    dsimp only [leafVal, rg, gCap, gDig]
    rw [guard_chain]
    exact eq
  obtain ⟨hc2, he0⟩ := step ⟨2, by decide⟩ eq'
  obtain ⟨hc1, he1⟩ := step ⟨1, by decide⟩ (by simpa only [← div_pow_succ] using hc2)
  obtain ⟨hc0, he2⟩ := step ⟨0, by decide⟩ (by simpa only [← div_pow_succ] using hc1)
  have hSub0 : bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) 0 lf =
      loNodeC (h (reqBgsLeaf 11 ow lf tree (chain h rg gSk 0 gCap) zeroNodeC)) := by
    dsimp only [rg, gCap, gSk]
    rw [guard_chain]
    rfl
  have hLeafEq : leafVal = loNodeC (h (reqBgsLeaf 11 ow lf tree (chain h rg gSk 0 gCap) zeroNodeC)) := by
    rw [← hSub0]
    simpa only [bgsClimb3From, pow_zero, Nat.div_one] using hc0
  have hQEq := hLeafC (agree_chain (form_leaf 11 ow lf tree _ zeroNodeC) hLeafEq)
  have hGTop := (reqBgsLeaf_payload_injective 11 ow lf tree hQEq).1
  have hSplit : chain h rg gSk 0 gCap = chain h rg (chain h rg gSk 0 (gCap - gDig)) (gCap - gDig) gDig := by
    have hadd := chain_add h rg gSk 0 (gCap - gDig) gDig
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨3, by decide⟩)] at hadd
    exact hadd
  have hGuard : sg.guard = chain h rg gSk 0 (gCap - gDig) :=
    chain_extract h (w0BgsGuard 11 ow lf) tree sg.guard (chain h rg gSk 0 (gCap - gDig))
      (gCap - gDig) gDig (guard_form 11 ow lf tree) hGuardC (hGTop.trans hSplit)
  cases sg
  simp only [bgsSignRoundG3F, BgsRoundG3Sig.mk.injEq]
  refine ⟨hGuard.trans (guard_chain ..), funext fun j => ?_⟩
  fin_cases j
  · exact he0
  · exact he1
  · exact he2

/-! ### Full 12-round BGS verification checks and extraction -/

def bgsTree (d : HMsgDecoded) : BitVec 64 := BitVec.ofNat 64 d.pos.val

/-- Intermediate BGS verifier chain values from round `11` upward:
    `bgsVerifyState h d s 0 = c11`, ..., `bgsVerifyState h d s 11 = leaf0`. -/
def bgsVerifyState (h : Hash) (d : HMsgDecoded)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) : Nat → NodeC
  | 0 => bgsClimbG3C h (bgsTree d) (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val (rlDigit d.rkL) bgsL
  | k + 1 =>
    let prev := bgsVerifyState h d bgs0 bgsHi bgs5 bgsLo bgsL k
    if hk : k < 5 then
      let ri := 10 - k
      bgsClimbGL4C h (bgsTree d) ri (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
        (d.edges11 ⟨ri, by omega⟩).val (rglDigit (d.rkGL ⟨8 - k, by omega⟩))
        (bgsLo ⟨4 - k, by omega⟩) prev
    else if hk5 : k = 5 then
      bgsClimbG4C h (bgsTree d) (bgsOwner d ⟨5, by decide⟩).addr
        (d.edges11 ⟨5, by decide⟩).val (rgDigit d.rkG5) bgs5 prev
    else if hk9 : k < 10 then
      let ri := 10 - k
      bgsClimbGL4C h (bgsTree d) ri (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
        (d.edges11 ⟨ri, by omega⟩).val (rglDigit (d.rkGL ⟨9 - k, by omega⟩))
        (bgsHi ⟨9 - k, by omega⟩) prev
    else if k = 10 then
      bgsClimbGL4C h (bgsTree d) 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
        (r0Digit d.rk0) bgs0 prev
    else prev

theorem bgsVerifyF_eq_state (h : Hash) (d : HMsgDecoded)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) :
    bgsVerifyF h d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL =
      bgsVerifyTopClimbF h (bgsTree d) d.uInit.val uPath0 uPath
        (bgsVerifyState h d bgs0 bgsHi bgs5 bgsLo bgsL 11) := by
  rfl

def honestBgs0 (h : Hash) (sk : Node) (d : HMsgDecoded) : Fin 4 → NodeC :=
  bgsSignRoundGL4F h sk (bgsTree d) 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
    (r0Digit d.rk0) (fun lf => bgsRoundRootC h sk (bgsTree d) 10 ((d.uInit.val % 16) * 16 + lf))

def honestBgsHi (h : Hash) (sk : Node) (d : HMsgDecoded) : Fin 4 → Fin 4 → NodeC :=
  fun r =>
    let ri := r.val + 1
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn : Nat → NodeC := fun x => bgsRoundRootC h sk (bgsTree d) (9 - r.val) ((ow % 16) * 16 + x)
    bgsSignRoundGL4F h sk (bgsTree d) ri ow lf (rglDigit (d.rkGL ⟨r.val, by omega⟩)) nextFn

def honestBgs5 (h : Hash) (sk : Node) (d : HMsgDecoded) : BgsRoundG4Sig :=
  let ow5 := (bgsOwner d ⟨5, by decide⟩).addr
  bgsSignRoundG4F h sk (bgsTree d) ow5 (d.edges11 ⟨5, by decide⟩).val
    (rgDigit d.rkG5) (fun x => bgsRoundRootC h sk (bgsTree d) 5 ((ow5 % 16) * 16 + x))

def honestBgsLo (h : Hash) (sk : Node) (d : HMsgDecoded) : Fin 5 → Fin 4 → NodeC :=
  fun r =>
    let ri := r.val + 6
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn : Nat → NodeC := fun x => bgsRoundRootC h sk (bgsTree d) (4 - r.val) ((ow % 16) * 16 + x)
    bgsSignRoundGL4F h sk (bgsTree d) ri ow lf (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩)) nextFn

def honestBgsL (h : Hash) (sk : Node) (d : HMsgDecoded) : BgsRoundG3Sig :=
  bgsSignRoundG3F h sk (bgsTree d) (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val (rlDigit d.rkL)

def bgsChecks (h : Hash) (sk : Node) (d : HMsgDecoded)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) :
    List (Query × Query) :=
  let tree := bgsTree d
  let st := bgsVerifyState h d bgs0 bgsHi bgs5 bgsLo bgsL
  let cTop := topChecks h sk tree d.uInit.val uPath0 uPath (st 11)
  let c0 := bgsRoundChecksGL4 h sk tree 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
    (fun lf => bgsRoundRootC h sk tree 10 ((d.uInit.val % 16) * 16 + lf))
    (r0Digit d.rk0) bgs0 (st 10)
  let cHi := (List.finRange 4).flatMap fun r =>
    let ri := r.val + 1
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn := fun x => bgsRoundRootC h sk tree (9 - r.val) ((ow % 16) * 16 + x)
    bgsRoundChecksGL4 h sk tree ri ow lf nextFn
      (rglDigit (d.rkGL ⟨r.val, by omega⟩)) (bgsHi r) (st (9 - r.val))
  let ow5 := (bgsOwner d ⟨5, by decide⟩).addr
  let c5 := bgsRoundChecksG4 h sk tree ow5 (d.edges11 ⟨5, by decide⟩).val
    (fun x => bgsRoundRootC h sk tree 5 ((ow5 % 16) * 16 + x))
    (rgDigit d.rkG5) bgs5 (st 5)
  let cLo := (List.finRange 5).flatMap fun r =>
    let ri := r.val + 6
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn := fun x => bgsRoundRootC h sk tree (4 - r.val) ((ow % 16) * 16 + x)
    bgsRoundChecksGL4 h sk tree ri ow lf nextFn
      (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩)) (bgsLo r) (st (4 - r.val))
  let cL := bgsRoundChecksG3 h sk tree (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val
    (rlDigit d.rkL) bgsL
  cTop ++ c0 ++ cHi ++ c5 ++ cLo ++ cL

theorem bgs_extract (h : Hash) (sk : Node) (d : HMsgDecoded)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig)
    (clear : Clear h (bgsChecks h sk d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL))
    (root : bgsVerifyF h d uPath0 uPath bgs0 bgsHi bgs5 bgsLo bgsL = bgsRoot256F h sk (bgsTree d)) :
    uPath0 = bgsSignUPath0F h sk (bgsTree d) d.uInit.val ∧
    uPath = bgsSignUPathF h sk (bgsTree d) d.uInit.val ∧
    bgs0 = honestBgs0 h sk d ∧
    bgsHi = honestBgsHi h sk d ∧
    bgs5 = honestBgs5 h sk d ∧
    bgsLo = honestBgsLo h sk d ∧
    bgsL = honestBgsL h sk d := by
  let tree := bgsTree d
  let st := bgsVerifyState h d bgs0 bgsHi bgs5 bgsLo bgsL
  obtain ⟨hPre5, hCL⟩ := clear.append
  obtain ⟨hPre4, hCLo⟩ := hPre5.append
  obtain ⟨hPre3, hC5⟩ := hPre4.append
  obtain ⟨hPre2, hCHi⟩ := hPre3.append
  obtain ⟨hCTop, hC0⟩ := hPre2.append
  obtain ⟨hSt11, hU0, hU⟩ := top_extract h sk tree d.uInit.val uPath0 uPath (st 11) d.uInit.isLt hCTop root
  have hsh (r : Fin 11) :
      (bgsOwner d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr =
        ((bgsOwner d ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + (d.edges11 r).val := by
    rw [bgsOwner_succ d r, Owner.shift_addr]
  have h0 : bgs0 = honestBgs0 h sk d ∧
      st 10 = bgsRoundRootC h sk tree 10 (bgsOwner d ⟨1, by decide⟩).addr := by
    obtain ⟨hb0, hch⟩ := bgs_round_extractGL4 h sk tree 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val
      (by decide) (by decide) (d.edges11 ⟨0, by decide⟩).isLt
      (fun lf => bgsRoundRootC h sk tree 10 ((d.uInit.val % 16) * 16 + lf))
      (r0Digit d.rk0) (fun j => by
        have := r0Digit_le d.rk0 j; fin_cases j <;> simpa [rowCap, capList0, r0Caps] using this)
      bgs0 (st 10) hC0 hSt11
    refine ⟨hb0, ?_⟩
    rw [hsh ⟨0, by decide⟩, bgsOwner_zero, initOwner_addr]
    exact hch
  have pullHi (r : Fin 4)
      (he : st (10 - r.val) = bgsRoundRootC h sk tree (10 - r.val)
        (bgsOwner d ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr) :
      bgsHi r = honestBgsHi h sk d r ∧
      st (9 - r.val) = bgsRoundRootC h sk tree (9 - r.val)
        (bgsOwner d ⟨r.val + 2, by unfold BGS_ROUNDS; omega⟩).addr := by
    let ri := r.val + 1
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn := fun x => bgsRoundRootC h sk tree (9 - r.val) ((ow % 16) * 16 + x)
    have hClearR : Clear h (bgsRoundChecksGL4 h sk tree ri ow lf nextFn
        (rglDigit (d.rkGL ⟨r.val, by omega⟩)) (bgsHi r) (st (9 - r.val))) :=
      hCHi.mono (fun p hp => List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hp⟩)
    have hStEq : st (10 - r.val) =
        bgsClimbGL4C h tree ri ow lf (rglDigit (d.rkGL ⟨r.val, by omega⟩)) (bgsHi r) (st (9 - r.val)) := by
      fin_cases r <;> rfl
    have hSubEq : bgsRoundRootC h sk tree (10 - r.val) ow =
        bgsSubtreeF h sk tree ri ow nextFn 4 0 := by
      have hk : 10 - r.val = (9 - r.val) + 1 := by omega
      rw [hk]; unfold bgsRoundRootC
      have h11 : 11 - ((9 - r.val) + 1) = ri := by omega
      simp only [h11, nextFn]
    rw [hStEq, hSubEq] at he
    obtain ⟨hb, hch⟩ := bgs_round_extractGL4 h sk tree ri ow lf (by omega) (by omega)
      (d.edges11 ⟨ri, by omega⟩).isLt nextFn (rglDigit (d.rkGL ⟨r.val, by omega⟩))
      (fun j => by
        have := rglDigit_le (d.rkGL ⟨r.val, by omega⟩) j
        unfold rowCap
        simp only [show ri ≠ 0 by omega, show ri ≠ 5 by omega, show ri ≠ 11 by omega, ↓reduceIte]
        fin_cases j <;> simpa [capListGL, rglCaps] using this)
      (bgsHi r) (st (9 - r.val)) hClearR he
    refine ⟨hb, ?_⟩
    rw [hsh ⟨ri, by omega⟩]
    exact hch
  obtain ⟨hHi0, hSt9⟩ := pullHi ⟨0, by decide⟩ h0.2
  obtain ⟨hHi1, hSt8⟩ := pullHi ⟨1, by decide⟩ hSt9
  obtain ⟨hHi2, hSt7⟩ := pullHi ⟨2, by decide⟩ hSt8
  obtain ⟨hHi3, hSt6⟩ := pullHi ⟨3, by decide⟩ hSt7
  have h5 : bgs5 = honestBgs5 h sk d ∧
      st 5 = bgsRoundRootC h sk tree 5 (bgsOwner d ⟨6, by decide⟩).addr := by
    let ow5 := (bgsOwner d ⟨5, by decide⟩).addr
    obtain ⟨hb5, hch⟩ := bgs_round_extractG4 h sk tree ow5 (d.edges11 ⟨5, by decide⟩).val
      (d.edges11 ⟨5, by decide⟩).isLt
      (fun x => bgsRoundRootC h sk tree 5 ((ow5 % 16) * 16 + x))
      (rgDigit d.rkG5) (fun j => by
        have := rgDigit_le d.rkG5 j; fin_cases j <;> simpa [capListG, rgCaps] using this)
      bgs5 (st 5) hC5 hSt6
    refine ⟨hb5, ?_⟩
    rw [hsh ⟨5, by decide⟩]
    exact hch
  have pullLo (r : Fin 5)
      (he : st (5 - r.val) = bgsRoundRootC h sk tree (5 - r.val)
        (bgsOwner d ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr) :
      bgsLo r = honestBgsLo h sk d r ∧
      st (4 - r.val) = bgsRoundRootC h sk tree (4 - r.val)
        (bgsOwner d ⟨r.val + 7, by unfold BGS_ROUNDS; omega⟩).addr := by
    let ri := r.val + 6
    let ow := (bgsOwner d ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (d.edges11 ⟨ri, by omega⟩).val
    let nextFn := fun x => bgsRoundRootC h sk tree (4 - r.val) ((ow % 16) * 16 + x)
    have hClearR : Clear h (bgsRoundChecksGL4 h sk tree ri ow lf nextFn
        (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩)) (bgsLo r) (st (4 - r.val))) :=
      hCLo.mono (fun p hp => List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hp⟩)
    have hStEq : st (5 - r.val) =
        bgsClimbGL4C h tree ri ow lf (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩)) (bgsLo r) (st (4 - r.val)) := by
      fin_cases r <;> rfl
    have hSubEq : bgsRoundRootC h sk tree (5 - r.val) ow =
        bgsSubtreeF h sk tree ri ow nextFn 4 0 := by
      have hk : 5 - r.val = (4 - r.val) + 1 := by omega
      rw [hk]; unfold bgsRoundRootC
      have h11 : 11 - ((4 - r.val) + 1) = ri := by omega
      simp only [h11, nextFn]
    rw [hStEq, hSubEq] at he
    obtain ⟨hb, hch⟩ := bgs_round_extractGL4 h sk tree ri ow lf (by omega) (by omega)
      (d.edges11 ⟨ri, by omega⟩).isLt nextFn (rglDigit (d.rkGL ⟨4 + r.val, by omega⟩))
      (fun j => by
        have := rglDigit_le (d.rkGL ⟨4 + r.val, by omega⟩) j
        unfold rowCap
        simp only [show ri ≠ 0 by omega, show ri ≠ 5 by omega, show ri ≠ 11 by omega, ↓reduceIte]
        fin_cases j <;> simpa [capListGL, rglCaps] using this)
      (bgsLo r) (st (4 - r.val)) hClearR he
    refine ⟨hb, ?_⟩
    rw [hsh ⟨ri, by omega⟩]
    exact hch
  obtain ⟨hLo0, hSt4⟩ := pullLo ⟨0, by decide⟩ h5.2
  obtain ⟨hLo1, hSt3⟩ := pullLo ⟨1, by decide⟩ hSt4
  obtain ⟨hLo2, hSt2⟩ := pullLo ⟨2, by decide⟩ hSt3
  obtain ⟨hLo3, hSt1⟩ := pullLo ⟨3, by decide⟩ hSt2
  obtain ⟨hLo4, hSt0⟩ := pullLo ⟨4, by decide⟩ hSt1
  have hL : bgsL = honestBgsL h sk d :=
    bgs_round_extractG3 h sk tree (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val d.edge11.isLt
      (rlDigit d.rkL) (fun j => by
        have := rlDigit_le d.rkL j; fin_cases j <;> simpa [capListL, rlCaps] using this)
      bgsL hCL hSt0
  refine ⟨hU0, hU, h0.1, funext fun r => ?_, h5.1, funext fun r => ?_, hL⟩
  · fin_cases r; exacts [hHi0, hHi1, hHi2, hHi3]
  · fin_cases r; exacts [hLo0, hLo1, hLo2, hLo3, hLo4]

/-! ### Hypertree WOTS+C carry layer extraction -/

/-- All top trials with an encodable sibling are compared to the same honest root query. -/
def topCandidateChecks (h : Hash) (sk : Node) (pos payload : Nat)
    (q : Fin qTopCap) (cur : NodeM) : List (Query × Query) :=
  let canonical := reqXmssNode 3 8 0 0#64 (topHalfF h sk 0) (topHalfF h sk 1)
  (List.finRange K_bf).filterMap fun b =>
    let full := topCandidateNat q b payload
    if full < M_A then
      let pair := ordered (pos / 2 ^ 36) cur (nodeMOfNat full)
      some (reqXmssNode 3 8 0 0#64 pair.1 pair.2, canonical)
    else none

theorem verifyTopF_extract (h : Hash) (sk : SecretKey) (pos : Fin BGS_POS)
    (payload : Nat) (hp : payload < BGS_T_MSG) (q : Fin qTopCap) (cur : NodeM)
    (clear : Clear h (topCandidateChecks h (skSeedOf sk) pos.val payload q cur))
    (accepted : verifyTopF h (keygenF h sk) pos.val payload q cur = true) :
    let side := pos.val / 2 ^ 36
    let sib := topHalfF h (skSeedOf sk) (side ^^^ 1)
    cur = topHalfF h (skSeedOf sk) side ∧ q = topQuot sib ∧ payload = (topTarget sib).val := by
  dsimp only
  let side := pos.val / 2 ^ 36
  let node := topHalfF h (skSeedOf sk)
  let sib := node (side ^^^ 1)
  change cur = node side ∧ q = topQuot sib ∧ payload = (topTarget sib).val
  have hpos : pos.val < 2 ^ 37 := pos.isLt
  have hside : side / 2 = 0 := by dsimp [side]; omega
  obtain ⟨b, hb, root⟩ := verifyTopF_witness h (keygenF h sk) pos.val payload q cur accepted
  let full := topCandidateNat q b payload
  let read := ordered side cur (nodeMOfNat full)
  let honest := ordered side (node side) sib
  have ho : honest = (node 0, node 1) := by
    change ordered side (node side) (node (side ^^^ 1)) = _
    rw [ordered_nodes, hside]
  let req := mergeRequestM (w0XmssNode 3 8 0) 0#64
  have hm : (req read, req honest) ∈ topCandidateChecks h (skSeedOf sk) pos.val payload q cur := by
    apply List.mem_filterMap.mpr
    refine ⟨b, List.mem_finRange b, ?_⟩
    change (if full < M_A then some (req read, req (node 0, node 1)) else none) = _
    rw [if_pos hb, ho]
  have hroot : loNode (h (req read)) = loNode (h (req honest)) := by
    apply packNode16_injective
    rw [ho]
    exact root
  have hlo : (h (req read)).extractLsb' 0 128 = (h (req honest)).extractLsb' 0 128 := by
    have a := congrArg (fun n : Node => n.1.toNat) hroot
    have b := congrArg (fun n : Node => n.2.toNat) hroot
    apply BitVec.eq_of_toNat_eq
    simp only [loNode, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one] at a b ⊢
    omega
  have ha : Agree (req read) (h (req read)) (h (req honest)) :=
    agree_top (l := 3) (by exact hlo)
  obtain ⟨hcur, hsib⟩ := ordered_injective side (pairsM_eq (clear _ hm ha))
  have hn : full = nodeMToNat sib := by
    rw [← hsib, nodeMToNat_ofNat _ hb]
  refine ⟨hcur, Fin.ext ?_, ?_⟩
  · simp only [topQuot, ← hn, full, topCandidateNat, M_TOP, K_bf, BGS_T_MSG] at *
    have := b.isLt
    omega
  · simp only [topTarget, ← hn, full, topCandidateNat, K_bf, BGS_T_MSG] at *
    omega

theorem htLeafIdx_lt_pow (pos : Nat) (l : Fin 4) : htLeafIdx pos l < 2 ^ htH l :=
  Nat.mod_lt _ (by positivity)

theorem verifyHtPrefixF_open (h : Hash) (pos : Nat) (l : Fin 4) (child : BitVec 256)
    (s : HtLayerSig l) (cur : NodeM) (ok : verifyHtPrefixF h pos l child s = some cur) :
    let lf := htLeafIdx pos l
    let tree := htTreeAddr pos l
    let a := h (reqWotsDigest l.val lf s.ctr tree child)
    let digs := unrankWots l (wotsRank l a)
    let ends := fun c => wotsChainF h l lf c.val tree (htW l - 1 - digs c) (s.wots c) (digs c)
    wotsValidAns l a = true ∧ ∃ auth0,
      carrySplice l s.authQuot (wotsPayload l a) = some auth0 ∧
      xmssClimbMF h l lf tree (authFromFirst l s auth0)
        (loNodeM (h (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends)))
        (htH l - 1) (Nat.sub_le ..) = cur := by
  dsimp only
  unfold verifyHtPrefixF at ok
  dsimp only at ok
  split at ok
  · cases ok
  next hv =>
    have valid : wotsValidAns l
        (h (reqWotsDigest l.val (htLeafIdx pos l) s.ctr (htTreeAddr pos l) child)) = true := by
      simpa using hv
    refine ⟨valid, ?_⟩
    cases hs : carrySplice l s.authQuot
        (wotsPayload l (h (reqWotsDigest l.val (htLeafIdx pos l) s.ctr (htTreeAddr pos l) child))) with
    | none => simp only [hs] at ok; cases ok
    | some node =>
      simp only [hs, Option.bind_some] at ok
      exact ⟨node, rfl, Option.some.inj ok⟩

def wotsDigestNode (h : Hash) (l : Fin 4) (lf ctr : Nat) (tree : BitVec 64) (child : BitVec 256) :
    Node :=
  merkleWords (h (reqWotsDigest l.val lf ctr tree child))

def chainNode (h : Hash) (sk : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (c : Fin (htL l)) (step : Nat) : NodeC :=
  wotsChainF h l lf c.val tree 0 (wotsSeedF h sk l tree lf c.val) step

theorem firstWotsStep_chainRequest (l : Fin 4) (lf c j : Nat) (tree : BitVec 64) (x : NodeC) :
    firstWotsStep (chainRequest (w0WotsStep l.val lf c) tree j x) = decide (j % 256 = 0) := by
  change firstWotsStep (reqWotsStep l.val lf c j tree x) = _
  have hstage : (word0Of (reqWotsStep l.val lf c j tree x)).toNat / 2 ^ 32 % 256 = j % 256 := by
    simp only [reqWotsStep, word0Of_qBlock1, chainHeader, w0WotsStep, BitVec.toNat_ofNat]
    omega
  simp only [firstWotsStep, kindOf_reqWotsStep, hstage, true_and]

def wotsPrefixChecks (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4) (s : HtLayerSig l)
    (child : BitVec 256) (auth0 : NodeM) : List (Query × Query) :=
  let lf := htLeafIdx pos l
  let tree := htTreeAddr pos l
  let a := h (reqWotsDigest l.val lf s.ctr tree child)
  let digits := unrankWots l (wotsRank l a)
  let start := fun c => htW l - 1 - digits c
  let ends := fun c => wotsChainF h l lf c.val tree (start c) (s.wots c) (digits c)
  let compress := reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree
  let front := (List.finRange (htH l - 1)).map fun j =>
    xmssCheck h sk l tree lf (loNodeM (h (compress ends))) (authFromFirst l s auth0)
      ⟨j.val, j.isLt.trans_le (Nat.sub_le ..)⟩
  let chains := (List.finRange (htL l)).flatMap fun c =>
    chainChecks h (chainRequest (w0WotsStep l.val lf c.val) tree)
      (s.wots c) (chainNode h sk l lf tree c (start c)) (start c) (digits c)
  (compress ends, compress (fun c => chainNode h sk l lf tree c (htW l - 1))) :: (front ++ chains)

def WotsPrefixClear (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4)
    (s : HtLayerSig l) (child : BitVec 256) : Prop :=
  ∀ auth0, carrySplice l s.authQuot
      (wotsPayload l (h (reqWotsDigest l.val (htLeafIdx pos l) s.ctr (htTreeAddr pos l) child))) =
        some auth0 →
    Clear h (wotsPrefixChecks h sk pos l s child auth0)

/-- Invert a verifier prefix whose terminal node is the honest XMSS half-root. -/
theorem verifyHtPrefixF_extract (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4)
    (s : HtLayerSig l) (child : BitVec 256)
    (ok : verifyHtPrefixF h pos l child s = some (xmssNodeMF h sk l (htTreeAddr pos l)
      (htH l - 1) (htLeafIdx pos l / 2 ^ (htH l - 1))))
    (audited : WotsPrefixClear h sk pos l s child) :
    let lf := htLeafIdx pos l
    let tree := htTreeAddr pos l
    let a := h (reqWotsDigest l.val lf s.ctr tree child)
    let au := xmssAuthF h sk l tree lf
    wotsValidAns l a = true ∧ wotsPayload l a = carryTarget l (au (authZero l)) ∧
      s.authQuot = carryQuot l (au (authZero l)) ∧
      (∀ j : Fin (authCount l), j.val + 1 < htH l - 1 →
        s.auth j = au ⟨j.val + 1, by have := j.isLt; unfold authCount at this; omega⟩) ∧
      ∀ c, s.wots c = chainNode h sk l lf tree c (htW l - 1 - unrankWots l (wotsRank l a) c) := by
  dsimp only
  let lf := htLeafIdx pos l
  let tree := htTreeAddr pos l
  let a := h (reqWotsDigest l.val lf s.ctr tree child)
  let digits := unrankWots l (wotsRank l a)
  let start := fun c => htW l - 1 - digits c
  let ends := fun c => wotsChainF h l lf c.val tree (start c) (s.wots c) (digits c)
  let compress := reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree
  let canon := fun c => chainNode h sk l lf tree c (htW l - 1)
  let leaf := loNodeM (h (compress ends))
  obtain ⟨valid, auth0, splice, half⟩ := verifyHtPrefixF_open h pos l child s _ ok
  have clear := audited auth0 splice
  obtain ⟨leafCheck, more⟩ := Clear.cons clear
  obtain ⟨front, chains⟩ := Clear.append more
  have hH := htH_pos l
  have hclear (j : Fin (htH l)) (hj : j.val + 1 < htH l) :
      Clear h [xmssCheck h sk l tree lf leaf (authFromFirst l s auth0) j] := by
    intro p hp
    have he := List.mem_singleton.mp hp
    subst p
    exact front _ (List.mem_map.mpr ⟨⟨j.val, by omega⟩, List.mem_finRange _, rfl⟩)
  obtain ⟨hleaf, hauth⟩ := xmss_prefix_extract h sk l tree lf leaf (authFromFirst l s auth0)
    hclear (htH l - 1) (by omega) half
  have h0 := hauth (authZero l) (by
    have hh : 1 < htH l := by fin_cases l <;> decide
    exact Nat.sub_pos_of_lt hh)
  simp only [authFromFirst, authZero, Nat.not_succ_le_zero, false_and, ↓reduceDIte] at h0
  obtain ⟨hq, hp⟩ := carrySplice_fields l s.authQuot (wotsPayload l a) _ (wotsPayload_lt l a)
    (splice.trans (congrArg some h0))
  refine ⟨valid, hp, hq, ?_, ?_⟩
  · intro j hj
    have hj' : j.val + 1 ≤ authCount l := j.isLt
    simpa only [authFromFirst, Nat.le_add_left, hj', and_self, ↓reduceDIte, Nat.add_sub_cancel]
      using hauth ⟨j.val + 1, by omega⟩ hj
  · rw [wotsLeafF_eq] at hleaf
    have he : ends = canon := wotsCompress_payload_injective (htL l) (htL_le_23 l) l.val lf tree
      (leafCheck (agree_merkle (form_compress l lf tree ends) hleaf))
    intro c
    let req := chainRequest (w0WotsStep l.val lf c.val) tree
    let y := chainNode h sk l lf tree c (start c)
    let list := chainChecks h req (s.wots c) y (start c) (digits c)
    let checks := fun j : Fin (htL l) =>
      chainChecks h (chainRequest (w0WotsStep l.val lf j.val) tree)
        (s.wots j) (chainNode h sk l lf tree j (start j)) (start j) (digits j)
    have hx : list ⊆ (List.finRange (htL l)).flatMap checks :=
      fun p hp => List.mem_flatMap.mpr ⟨c, List.mem_finRange c, show p ∈ checks c from hp⟩
    have hd : digits c < htW l := unrankWots_lt l (wotsRank l a) c
    have hab : start c + digits c = htW l - 1 :=
      Nat.sub_add_cancel (Nat.le_pred_of_lt hd)
    apply chain_extract h (w0WotsStep l.val lf c.val) tree (s.wots c) y (start c) (digits c)
      (step_form l.val lf c.val tree) (chains.mono hx)
    rw [wots_chain, wots_chain]
    change ends c = wotsChainF h l lf c.val tree _ y _
    rw [congrFun he c]
    have add := wotsChainF_add h l lf c.val tree 0 (wotsSeedF h sk l tree lf c.val)
      (start c) (digits c)
    rw [Nat.zero_add, hab] at add
    exact add.symm

def WotsExposed (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : BitVec 256) : Prop :=
  let lf := htLeafIdx pos l
  let tree := htTreeAddr pos l
  let a := h (reqWotsDigest l.val lf s.ctr tree claim)
  ∀ c, 0 < unrankWots l (wotsRank l a) c →
    ∃ ctr, findWotsCtrF h l lf tree canonical (htTargetF h sk pos l) ((Kq + 1) * step l) = some ctr ∧
      unrankWots l (wotsRank l a) c ≤ unrankWots l (wotsRank l (h (reqWotsDigest l.val lf ctr tree canonical))) c

def WotsDigestBinding (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : BitVec 256) : Prop :=
  let lf := htLeafIdx pos l
  let tree := htTreeAddr pos l
  let q := reqWotsDigest l.val lf s.ctr tree claim
  ∀ ctr, findWotsCtrF h l lf tree canonical (htTargetF h sk pos l) ((Kq + 1) * step l) = some ctr →
    wotsValidAns l (h q) = true → wotsPayload l (h q) = htTargetF h sk pos l →
    wotsRank l (h q) = wotsRank l (h (reqWotsDigest l.val lf ctr tree canonical)) →
    q = reqWotsDigest l.val lf ctr tree canonical

/-- The layer's first admissible counter is independent of every successful simplex truncation. -/
theorem wots_digest_extract (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : BitVec 256) (bound : s.ctr < 2 ^ 24)
    (valid : wotsValidAns l (h (reqWotsDigest l.val (htLeafIdx pos l) s.ctr (htTreeAddr pos l) claim)) = true)
    (payload : wotsPayload l (h (reqWotsDigest l.val (htLeafIdx pos l) s.ctr (htTreeAddr pos l) claim)) =
      htTargetF h sk pos l)
    (exp : WotsExposed h sk pos l s claim canonical)
    (binds : WotsDigestBinding h sk pos l s claim canonical) :
    claim = canonical ∧ findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) canonical
      (htTargetF h sk pos l) ((Kq + 1) * step l) = some s.ctr := by
  let lf := htLeafIdx pos l
  let tree := htTreeAddr pos l
  let a := h (reqWotsDigest l.val lf s.ctr tree claim)
  have sumPos : 0 < htTargetSum l := by fin_cases l <;> decide
  have active : ∃ c : Fin (htL l), 0 < unrankWots l (wotsRank l a) c := by
    by_contra hn
    have hz : ∀ c : Fin (htL l), unrankWots l (wotsRank l a) c = 0 := by
      intro c
      exact Nat.eq_zero_of_not_pos (fun p => hn ⟨c, p⟩)
    have hs := unrankWots_sum l (wotsRank l a)
    simp only [hz, Finset.sum_const_zero] at hs
    omega
  obtain ⟨c, act⟩ := active
  obtain ⟨ctr, found, _⟩ := exp c act
  let good := h (reqWotsDigest l.val lf ctr tree canonical)
  have le : ∀ j : Fin (htL l), unrankWots l (wotsRank l a) j ≤ unrankWots l (wotsRank l good) j := by
    intro j
    by_cases hj : 0 < unrankWots l (wotsRank l a) j
    · obtain ⟨ctr', found', exposes⟩ := exp j hj
      have same : ctr = ctr' := Option.some.inj (found.symm.trans found')
      subst ctr'
      exact exposes
    · rw [Nat.eq_zero_of_not_pos hj]
      exact Nat.zero_le _
  have rank := wots_incomparableC l le
  have eq := binds ctr found valid payload rank
  have lc : l.val < 16 := l.isLt.trans (by decide)
  have ll : lf < 4096 := by
    exact (Nat.mod_lt _ (by have := htH_pos l; positivity)).trans_le (by fin_cases l <;> decide)
  have hc := (findCtrAux_spec _ _ _ _ found).2.1
  have hm : 0 + (Kq + 1) * step l ≤ 2 ^ 24 := by fin_cases l <;> decide
  obtain ⟨_, _, ctrEq, _, rootEq⟩ := reqWotsDigest_input_injective lc lc ll ll bound (hc.trans_le hm) eq
  exact ⟨rootEq, ctrEq.symm ▸ found⟩

theorem ht_layer_extract (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : BitVec 256) (used : Nat)
    (ctrBound : s.ctr < (Kq + 1 - used) * step l)
    (ok : verifyHtPrefixF h pos l claim s = some (xmssNodeMF h sk l (htTreeAddr pos l)
      (htH l - 1) (htLeafIdx pos l / 2 ^ (htH l - 1))))
    (audit : WotsPrefixClear h sk pos l s claim)
    (last : ∀ j : Fin (authCount l), j.val + 1 = htH l - 1 →
      s.auth j = xmssAuthF h sk l (htTreeAddr pos l) (htLeafIdx pos l)
        ⟨j.val + 1, by have := j.isLt; unfold authCount at this; omega⟩)
    (exp : WotsExposed h sk pos l s claim canonical)
    (binds : WotsDigestBinding h sk pos l s claim canonical) :
    claim = canonical ∧ signHtLayerF h sk pos l canonical used =
      some (s, xmssRoot256F h sk l (htTreeAddr pos l)) := by
  obtain ⟨valid, payload, quot, innerAuth, chains⟩ := verifyHtPrefixF_extract h sk pos l s claim ok audit
  have hlimit : (Kq + 1 - used) * step l ≤ (Kq + 1) * step l :=
    Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have big : (Kq + 1) * step l ≤ 2 ^ 24 := by fin_cases l <;> decide
  obtain ⟨rfl, full⟩ := wots_digest_extract h sk pos l s claim canonical
    ((ctrBound.trans_le hlimit).trans_le big) valid payload exp binds
  let lf := htLeafIdx pos l
  let tree := htTreeAddr pos l
  let predicate := fun c => wotsAcceptAns l (h (reqWotsDigest l.val lf c tree claim)) (htTargetF h sk pos l)
  change findCtrAux predicate ((Kq + 1) * step l) 0 = some s.ctr at full
  obtain ⟨c0, _, good, first⟩ := findCtrAux_spec _ _ _ _ full
  have found : findCtrAux predicate ((Kq + 1 - used) * step l) 0 = some s.ctr :=
    findCtrAux_eq_some _ _ _ _ c0 (by simpa only [Nat.zero_add] using ctrBound) good first
  have ha (j : Fin (authCount l)) : s.auth j = xmssAuthF h sk l tree lf
      ⟨j.val + 1, by have := j.isLt; unfold authCount at this; omega⟩ := by
    have hb : j.val + 1 ≤ htH l - 1 := by
      have := j.isLt
      unfold authCount at this
      omega
    rcases lt_or_eq_of_le hb with hlo | hhi
    · exact innerAuth j hlo
    · exact last j hhi
  have atCtr : signHtAtF h sk pos l claim s.ctr = s := by
    let sign := signHtAtF h sk pos l claim s.ctr
    have hw : sign.wots = s.wots := by
      funext c
      rw [chains c]
      simp only [sign, signHtAtF, chainNode, wotsSeedAt_pairs]
    have hp : sign.auth = s.auth := funext fun j => (ha j).symm
    have hq : sign.authQuot = s.authQuot := quot.symm
    have hc : sign.ctr = s.ctr := rfl
    change sign = s
    clear_value sign
    cases s
    cases sign
    rw [HtLayerSig.mk.injEq]
    exact ⟨hw, hp, hq, hc⟩
  refine ⟨rfl, ?_⟩
  unfold signHtLayerF
  change (findCtrAux predicate ((Kq + 1 - used) * step l) 0).map _ = _
  rw [found, Option.map_some, atCtr]

/-! ### Top-level verification audit and `signing_of_extracted_fields` -/

def decipher (h : Hash) (msg : Message) (sig : Sig) : HMsgDecoded :=
  decodeHMsg (h (reqHMsgFolded sig.salt msg))

def htRoot (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4) : BitVec 256 :=
  xmssRoot256F h sk l (htTreeAddr d.pos.val l)

def htInput (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4) : BitVec 256 :=
  if _hl : l.val = 0 then bgsRoot256F h sk (bgsTree d)
  else htRoot h sk d ⟨l.val - 1, by omega⟩

def VerifyPath (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (r0 r1 r2 : BitVec 256) (cur : NodeM) : Prop :=
  let a := h (reqHMsgFolded s.salt msg)
  let d := decodeHMsg a
  let t := d.pos.val
  let rb := bgsVerifySigF h d s.toBgsSig
  verifyHtLayer256F h t 0 rb (s.ht 0) (by decide) = some r0 ∧
  verifyHtLayer256F h t 1 r0 (s.ht 1) (by decide) = some r1 ∧
  verifyHtLayer256F h t 2 r1 (s.ht 2) (by decide) = some r2 ∧
  verifyHtPrefixF h t 3 r2 (s.ht 3) = some cur ∧
  verifyTopF h (keygenF h sk) t (hmsgPayload a) s.topQuot cur = true

theorem verification_path (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accepted : verifyStructF h (keygenF h sk) msg s = true) :
    s.validTail = true ∧ hmsgValid (h (reqHMsgFolded s.salt msg)) = true ∧
      ∃ r0 r1 r2 cur, VerifyPath h sk msg s r0 r1 r2 cur := by
  let a := h (reqHMsgFolded s.salt msg)
  let d := decodeHMsg a
  let t := d.pos.val
  let rb := bgsVerifySigF h d s.toBgsSig
  unfold verifyStructF at accepted
  change (if !s.validTail then false else if !hmsgValid a then false else _) = true at accepted
  cases validTail : s.validTail
  · simp only [validTail, Bool.not_false, ↓reduceIte] at accepted
    cases accepted
  refine ⟨rfl, ?_⟩
  cases valid : hmsgValid a
  · simp only [validTail, valid, Bool.not_true, Bool.not_false, ↓reduceIte] at accepted
    cases accepted
  refine ⟨rfl, ?_⟩
  simp only [validTail, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
  change (match verifyHtLayer256F h t 0 rb (s.ht 0) (by decide) with
    | some r0 => match verifyHtLayer256F h t 1 r0 (s.ht 1) (by decide) with
      | some r1 => match verifyHtLayer256F h t 2 r1 (s.ht 2) (by decide) with
        | some r2 => match verifyHtPrefixF h t 3 r2 (s.ht 3) with
          | some cur => (pure (verifyTopF h (keygenF h sk) t (hmsgPayload a) s.topQuot cur) : Id Bool)
          | _ => (pure false : Id Bool)
        | _ => (pure false : Id Bool)
      | _ => (pure false : Id Bool)
    | _ => (pure false : Id Bool)) = true at accepted
  cases h0 : verifyHtLayer256F h t 0 rb (s.ht 0) (by decide) with
  | none => rw [h0] at accepted; cases accepted
  | some r0 =>
    rw [h0] at accepted
    dsimp only at accepted
    cases h1 : verifyHtLayer256F h t 1 r0 (s.ht 1) (by decide) with
    | none => rw [h1] at accepted; cases accepted
    | some r1 =>
      rw [h1] at accepted
      dsimp only at accepted
      cases h2 : verifyHtLayer256F h t 2 r1 (s.ht 2) (by decide) with
      | none => rw [h2] at accepted; cases accepted
      | some r2 =>
        rw [h2] at accepted
        dsimp only at accepted
        cases h3 : verifyHtPrefixF h t 3 r2 (s.ht 3) with
        | none => rw [h3] at accepted; cases accepted
        | some cur =>
          rw [h3] at accepted
          exact ⟨r0, r1, r2, cur, h0, h1, h2, h3, accepted⟩

private theorem lastAuthIndex (l : Fin 4) (hl : l ≠ 3) : htH l - 2 < authCount l := by
  fin_cases l <;> first | exact (hl rfl).elim | decide

def lowerTopCheck (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4) (hl : l ≠ 3)
    (s : HtLayerSig l) (cur : NodeM) : Query × Query :=
  let side := htLeafIdx pos l / 2 ^ (htH l - 1)
  let tree := htTreeAddr pos l
  let node := xmssNodeMF h sk l tree (htH l - 1)
  let req := mergeRequestM (w0XmssNode l.val (htH l) 0) tree
  (req (ordered side cur (s.auth ⟨htH l - 2, lastAuthIndex l hl⟩)), req (node 0, node 1))

private theorem lowerRoot_parts (h : Hash) (header tree : BitVec 64) (side : Nat)
    (node : Nat → NodeM) (sibling : NodeM) (p : Option NodeM) (hs : side / 2 = 0)
    (ok : (p >>= fun cur => some (h (mergeRequestM header tree (ordered side cur sibling)))) =
      some (h (mergeRequestM header tree (node 0, node 1))))
    (clear : ∀ cur, p = some cur → Clear h
      [(mergeRequestM header tree (ordered side cur sibling), mergeRequestM header tree (node 0, node 1))]) :
    p = some (node side) ∧ sibling = node (side ^^^ 1) := by
  let request := fun cur => mergeRequestM header tree (ordered side cur sibling)
  let honest := mergeRequestM header tree (node 0, node 1)
  change p.bind (fun cur => some (h (request cur))) = some (h honest) at ok
  obtain ⟨cur, prefixOk, readOk⟩ := Option.bind_eq_some_iff.mp ok
  have check : Clear h [(request cur, honest)] := clear cur prefixOk
  have hq : request cur = honest :=
    (Clear.cons check).1 (agree_of_eq (request cur) (Option.some.inj readOk))
  have hpair := pairsM_eq (hdr := header) (tree := tree) (p := ordered side cur sibling) (q := (node 0, node 1)) hq
  have hsides : ordered side (node side) (node (side ^^^ 1)) = (node 0, node 1) := by
    rw [ordered_nodes, hs]
  obtain ⟨hc, ht⟩ := ordered_injective side (hpair.trans hsides.symm)
  exact ⟨prefixOk.trans (congrArg some hc), ht⟩

private theorem htLeaf_side (pos : Nat) (l : Fin 4) :
    htLeafIdx pos l / 2 ^ (htH l - 1) / 2 = 0 := by
  have hp : 2 ^ htH l = 2 ^ (htH l - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (htH_pos l)]
  have ht : htLeafIdx pos l < 2 ^ htH l := Nat.mod_lt _ (by positivity)
  exact Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul (hp ▸ ht))

theorem lowerTop_extract (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4) (hl : l ≠ 3)
    (s : HtLayerSig l) (child : BitVec 256)
    (ok : verifyHtLayer256F h pos l child s hl = some (xmssRoot256F h sk l (htTreeAddr pos l)))
    (clear : ∀ cur, verifyHtPrefixF h pos l child s = some cur →
      Clear h [lowerTopCheck h sk pos l hl s cur]) :
    verifyHtPrefixF h pos l child s = some (xmssNodeMF h sk l (htTreeAddr pos l)
      (htH l - 1) (htLeafIdx pos l / 2 ^ (htH l - 1))) ∧
    ∀ j : Fin (authCount l), j.val + 1 = htH l - 1 →
      s.auth j = xmssAuthF h sk l (htTreeAddr pos l) (htLeafIdx pos l)
        ⟨j.val + 1, by have := j.isLt; unfold authCount at this; omega⟩ := by
  let lf := htLeafIdx pos l
  let tree := htTreeAddr pos l
  let height := htH l - 1
  let index : Fin (authCount l) := ⟨htH l - 2, lastAuthIndex l hl⟩
  obtain ⟨hc, hs⟩ := lowerRoot_parts h (w0XmssNode l.val (htH l) 0) tree
    (lf / 2 ^ height) (xmssNodeMF h sk l tree height) (s.auth index)
    (verifyHtPrefixF h pos l child s) (htLeaf_side pos l) ok clear
  refine ⟨hc, fun j hj => ?_⟩
  have he : j = index := Fin.ext (by dsimp only [index]; omega)
  calc
    s.auth j = s.auth index := congrArg s.auth he
    _ = xmssNodeMF h sk l tree height ((lf / 2 ^ height) ^^^ 1) := hs
    _ = xmssAuthF h sk l tree lf ⟨j.val + 1, by have := j.isLt; unfold authCount at this; omega⟩ :=
      congrArg (fun k : Nat => xmssNodeMF h sk l tree k ((lf / 2 ^ k) ^^^ 1)) hj.symm

structure LayerAudit (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4)
    (s : HtLayerSig l) (claim : BitVec 256) : Prop where
  inner : WotsPrefixClear h sk d.pos.val l s claim
  lower : ∀ (hl : l ≠ 3) cur, verifyHtPrefixF h d.pos.val l claim s = some cur →
    Clear h [lowerTopCheck h sk d.pos.val l hl s cur]
  exposed : WotsExposed h sk d.pos.val l s claim (htInput h sk d l)
  binding : WotsDigestBinding h sk d.pos.val l s claim (htInput h sk d l)

structure VerificationAudit (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig) : Prop where
  bgs : Clear h (bgsChecks h (skSeedOf sk) (decipher h msg s)
    s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL)
  layers : let d := decipher h msg s
    ∀ a b c cur, VerifyPath h sk msg s a b c cur →
      LayerAudit h (skSeedOf sk) d 0 (s.ht 0) (bgsVerifySigF h d s.toBgsSig) ∧
      LayerAudit h (skSeedOf sk) d 1 (s.ht 1) a ∧
      LayerAudit h (skSeedOf sk) d 2 (s.ht 2) b ∧
      LayerAudit h (skSeedOf sk) d 3 (s.ht 3) c ∧
      Clear h (topCandidateChecks h (skSeedOf sk) d.pos.val (hmsgPayload (h (reqHMsgFolded s.salt msg))) s.topQuot cur)

def usedQuot (s : Sig) (l : Fin 4) : Nat :=
  match l with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (s.ht 0).ctr / step 0
  | ⟨2, _⟩ => (s.ht 0).ctr / step 0 + (s.ht 1).ctr / step 1
  | ⟨3, _⟩ => (s.ht 0).ctr / step 0 + (s.ht 1).ctr / step 1 + (s.ht 2).ctr / step 2

theorem ctr_lt_layerLimit (s : Sig) (bounded : CtrInBounds s) (l : Fin 4) :
    (s.ht l).ctr < (Kq + 1 - usedQuot s l) * step l := by
  apply Nat.lt_of_div_lt_div
  rw [Nat.mul_div_cancel _ (step_pos l)]
  simp only [CtrInBounds] at bounded
  have ltSub (x y : Nat) (h : x + y ≤ Kq) : y < Kq + 1 - x := by
    have h' : y + x < Kq + 1 := Nat.lt_succ_of_le (Nat.add_comm x y ▸ h)
    exact Nat.lt_sub_of_add_lt h'
  fin_cases l
  · change (s.ht 0).ctr / step 0 < Kq + 1 - 0
    apply ltSub 0
    rw [Nat.zero_add]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans bounded))
  · change (s.ht 1).ctr / step 1 < Kq + 1 - (s.ht 0).ctr / step 0
    exact ltSub _ _ ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans bounded))
  · change (s.ht 2).ctr / step 2 < Kq + 1 - ((s.ht 0).ctr / step 0 + (s.ht 1).ctr / step 1)
    exact ltSub _ _ ((Nat.le_add_right _ _).trans bounded)
  · change (s.ht 3).ctr / step 3 < Kq + 1 - ((s.ht 0).ctr / step 0 + (s.ht 1).ctr / step 1 + (s.ht 2).ctr / step 2)
    exact ltSub _ _ bounded

theorem ht_top_tree (d : HMsgDecoded) : htTreeAddr d.pos.val (3 : Fin 4) = 0#64 :=
  htTreeAddr_top_zero d.pos.val d.pos.isLt

private theorem ht_top_side (d : HMsgDecoded) :
    htLeafIdx d.pos.val 3 / 2 ^ (htH 3 - 1) = d.pos.val / 2 ^ 36 := by
  have hp : d.pos.val < 2 ^ 37 := d.pos.isLt
  simp only [htLeafIdx, htShift, htH]
  omega

theorem accepted_fields (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : verifyStructF h (keygenF h sk) msg s = true) (bounded : CtrInBounds s)
    (audit : VerificationAudit h sk msg s) :
    let d := decipher h msg s
    let seed := skSeedOf sk
    let sibling := if d.pos.val / 2 ^ 36 % 2 = 0 then topHalfF h seed 1 else topHalfF h seed 0
    s.validTail = true ∧ s.topQuot = topQuot sibling ∧
    hmsgAcceptFor (topTarget (topHalfF h seed 1)) (topTarget (topHalfF h seed 0))
      (h (reqHMsgFolded s.salt msg)) = true ∧
    s.uPath0 = bgsSignUPath0F h seed (bgsTree d) d.uInit.val ∧
    s.uPath = bgsSignUPathF h seed (bgsTree d) d.uInit.val ∧
    s.bgs0 = honestBgs0 h seed d ∧ s.bgsHi = honestBgsHi h seed d ∧
    s.bgs5 = honestBgs5 h seed d ∧ s.bgsLo = honestBgsLo h seed d ∧ s.bgsL = honestBgsL h seed d ∧
    ∀ l, signHtLayerF h seed d.pos.val l (htInput h seed d l) (usedQuot s l) =
      some (s.ht l, htRoot h seed d l) := by
  dsimp only
  let a := h (reqHMsgFolded s.salt msg)
  let d := decipher h msg s
  let seed := skSeedOf sk
  let rb := bgsVerifySigF h d s.toBgsSig
  let root := htRoot h seed d
  let input := htInput h seed d
  obtain ⟨hvt, hv, r0, r1, r2, cur, path⟩ := verification_path h sk msg s accept
  obtain ⟨a0, a1, a2, a3, ac⟩ := audit.layers r0 r1 r2 cur path
  obtain ⟨p0, p1, p2, p3, pt⟩ := path
  have hp : hmsgPayload a < BGS_T_MSG := Nat.mod_lt _ (by decide)
  obtain ⟨hcur, hq, ht⟩ := verifyTopF_extract h sk d.pos (hmsgPayload a) hp s.topQuot cur ac pt
  change cur = topHalfF h seed (d.pos.val / 2 ^ 36) at hcur
  rw [hcur] at p3
  have pref3 : verifyHtPrefixF h d.pos.val 3 r2 (s.ht 3) = some
      (xmssNodeMF h seed 3 (htTreeAddr d.pos.val 3) (htH 3 - 1)
        (htLeafIdx d.pos.val 3 / 2 ^ (htH 3 - 1))) := by
    rw [ht_top_tree, ht_top_side]
    exact p3
  obtain ⟨e2, s3⟩ := ht_layer_extract h seed d.pos.val 3 (s.ht 3) r2 (input 3) (usedQuot s 3)
    (ctr_lt_layerLimit s bounded 3) pref3 a3.inner (by intro j hj; have hb : j.val < 6 := j.isLt; change j.val + 1 = 7 at hj; omega)
    a3.exposed a3.binding
  have pull (l : Fin 4) (hl : l ≠ 3) (claim : BitVec 256) (layer : LayerAudit h seed d l (s.ht l) claim)
      (ok : verifyHtLayer256F h d.pos.val l claim (s.ht l) hl = some (root l)) :
      claim = input l ∧ signHtLayerF h seed d.pos.val l (input l) (usedQuot s l) = some (s.ht l, root l) := by
    obtain ⟨pref, last⟩ := lowerTop_extract h seed d.pos.val l hl (s.ht l) claim ok (layer.lower hl)
    exact ht_layer_extract h seed d.pos.val l (s.ht l) claim (input l) (usedQuot s l)
      (ctr_lt_layerLimit s bounded l) pref layer.inner last layer.exposed layer.binding
  change r2 = root 2 at e2
  rw [e2] at p2
  obtain ⟨e1, s2⟩ := pull 2 (by decide) r1 a2 p2
  change r1 = root 1 at e1
  rw [e1] at p1
  obtain ⟨e0, s1⟩ := pull 1 (by decide) r0 a1 p1
  change r0 = root 0 at e0
  rw [e0] at p0
  obtain ⟨eb, s0⟩ := pull 0 (by decide) rb a0 p0
  obtain ⟨u0, u, b0, bHi, b5, bLo, bL⟩ := bgs_extract h seed d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5
    s.bgsLo s.bgsL audit.bgs eb
  have same : topHalfF h seed (d.pos.val / 2 ^ 36 ^^^ 1) =
      (if d.pos.val / 2 ^ 36 % 2 = 0 then topHalfF h seed 1 else topHalfF h seed 0) := by
    have hpos : d.pos.val < 2 ^ 37 := d.pos.isLt
    have side : d.pos.val / 2 ^ 36 = 0 ∨ d.pos.val / 2 ^ 36 = 1 := by omega
    rcases side with side | side <;> rw [side] <;> rfl
  have gate : hmsgAcceptFor (topTarget (topHalfF h seed 1)) (topTarget (topHalfF h seed 0)) a = true := by
    rw [hmsgAcceptFor_iff]
    refine ⟨hv, ?_⟩
    change hmsgPayload a = (topTarget (topHalfF h seed (d.pos.val / 2 ^ 36 ^^^ 1))).val at ht
    rw [same] at ht
    change hmsgPayload a = hmsgTarget _ _ d.pos.val
    exact ht.trans (by unfold hmsgTarget; split <;> rfl)
  change s.topQuot = topQuot (topHalfF h seed (d.pos.val / 2 ^ 36 ^^^ 1)) at hq
  rw [same] at hq
  refine ⟨hvt, hq, gate, u0, u, b0, bHi, b5, bLo, bL, fun l => ?_⟩
  fin_cases l
  · exact s0
  · exact s1
  · exact s2
  · exact s3

theorem signing_of_extracted_fields (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : verifyStructF h (keygenF h sk) msg s = true) (bounded : CtrInBounds s)
    (audit : VerificationAudit h sk msg s) (walkIdx : Nat)
    (saltEq : s.salt = foldSalt (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) walkIdx)
    (counter : findFtsCtrF h (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) msg
      (topTarget (topHalfF h (skSeedOf sk) 1)) (topTarget (topHalfF h (skSeedOf sk) 0)) = some walkIdx) :
    signStructF h sk msg = some s := by
  let d := decipher h msg s
  let seed := skSeedOf sk
  let root := htRoot h seed d
  let input := htInput h seed d
  let sibling := if d.pos.val / 2 ^ 36 % 2 = 0 then topHalfF h seed 1 else topHalfF h seed 0
  obtain ⟨valid, top, _, u0, u, b0, bHi, b5, bLo, bL, layers⟩ := accepted_fields h sk msg s accept bounded audit
  have l0 := layers 0
  have l1 := layers 1
  have l2 := layers 2
  have l3 := layers 3
  change signHtLayerF h seed d.pos.val 0 (input 0) 0 = some (s.ht 0, root 0) at l0
  change signHtLayerF h seed d.pos.val 1 (root 0) (usedQuot s 1) = some (s.ht 1, root 1) at l1
  change signHtLayerF h seed d.pos.val 2 (root 1) (usedQuot s 2) = some (s.ht 2, root 2) at l2
  change signHtLayerF h seed d.pos.val 3 (root 2) (usedQuot s 3) = some (s.ht 3, root 3) at l3
  unfold signStructF
  dsimp only
  rw [counter]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [← saltEq]
  change ((signHtLayerF h seed d.pos.val 0 (input 0) 0).bind fun p0 =>
    (signHtLayerF h seed d.pos.val 1 p0.2 (p0.1.ctr / step 0)).bind fun p1 =>
      (signHtLayerF h seed d.pos.val 2 p1.2 (p0.1.ctr / step 0 + p1.1.ctr / step 1)).bind fun p2 =>
        (signHtLayerF h seed d.pos.val 3 p2.2 (p0.1.ctr / step 0 + p1.1.ctr / step 1 + p2.1.ctr / step 2)).bind fun p3 =>
          some ({
            toBgsSig := bgsSignF h seed d
            salt := s.salt
            topQuot := topQuot sibling
            ht := fun l => match l with
              | ⟨0, _⟩ => p0.1
              | ⟨1, _⟩ => p1.1
              | ⟨2, _⟩ => p2.1
              | ⟨3, _⟩ => p3.1 } : Sig)) = some s
  rw [l0]; simp only [Option.bind_some]
  rw [show (s.ht 0).ctr / step 0 = usedQuot s 1 from rfl, l1]; simp only [Option.bind_some]
  rw [show usedQuot s 1 + (s.ht 1).ctr / step 1 = usedQuot s 2 from rfl, l2]
  simp only [Option.bind_some]
  rw [show usedQuot s 2 + (s.ht 2).ctr / step 2 = usedQuot s 3 from rfl, l3]
  simp only [Option.bind_some]
  have he : bgsSignF h seed d = s.toBgsSig := by
    change ({
      uPath0 := bgsSignUPath0F h seed (bgsTree d) d.uInit.val
      uPath := bgsSignUPathF h seed (bgsTree d) d.uInit.val
      bgs0 := honestBgs0 h seed d
      bgsHi := honestBgsHi h seed d
      bgs5 := honestBgs5 h seed d
      bgsLo := honestBgsLo h seed d
      bgsL := honestBgsL h seed d } : BgsSig) = _
    rw [← u0, ← u, ← b0, ← bHi, ← b5, ← bLo, ← bL]
  have htEq : (fun l : Fin 4 => match l with
    | ⟨0, _⟩ => s.ht 0
    | ⟨1, _⟩ => s.ht 1
    | ⟨2, _⟩ => s.ht 2
    | ⟨3, _⟩ => s.ht 3) = s.ht := by
    funext l; fin_cases l <;> rfl
  rw [he, ← top, htEq, ← valid]

/-! ### Query-level exposure witnesses and bridge to `BgsCover.bgsCoveredList` -/

/-- The guard is used as the first chain input, or directly as the leaf input at its cap. -/
def GuardUse (tree : BitVec 64) (ri ow lf step : Nat) (x : NodeC) (q : Query) : Prop :=
  q = reqBgsGuard ri ow lf step tree x ∨
    (step = rowCap ri (rowDepth ri) ∧ ∃ child, q = reqBgsLeaf ri ow lf tree x child)

/-- The sibling edge is used as the first chain input, or directly in the merge at its cap. -/
def EdgeUse (tree : BitVec 64) (ri ow d idx step : Nat) (x : NodeC) (q : Query) : Prop :=
  q = reqBgsEdge ri ow d idx step tree x ∨
    (step = rowCap ri d ∧ ∃ other, q = mergeRequestC (w0BgsMerge ri ow d (idx / 2)) tree
      (ordered idx x other))

private theorem xor_one_div_two (i : Nat) : (i ^^^ 1) / 2 = i / 2 := by
  by_cases hp : i % 2 = 0
  · rw [sibling_even hp]; omega
  · rw [sibling_odd (by omega : i % 2 = 1)]; omega

private theorem ordered_swap (i : Nat) (a b : NodeC) :
    ordered i a b = ordered (i ^^^ 1) b a := by
  by_cases hp : i % 2 = 0
  · rw [sibling_even hp, ordered, ordered, if_pos hp, if_neg (by omega)]
  · rw [sibling_odd (by omega : i % 2 = 1), ordered, ordered, if_neg hp, if_pos (by omega)]

theorem bgs_levels4_edge_use (h : Hash) (sk : Node) (tree : BitVec 64) (ri ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (leafVal : NodeC)
    (d : Fin 4) :
    let k := 3 - d.val
    ∃ p ∈ bgsLevels4Checks h sk tree ri ow lf nextRoot digs edges leafVal,
      EdgeUse tree ri ow d.val ((lf / 2 ^ k) ^^^ 1) (rowCap ri d.val - digs d) (edges d) p.1 := by
  let kf : Fin 4 := ⟨3 - d.val, by omega⟩
  have hd : (⟨3 - kf.val, by omega⟩ : Fin 4) = d := Fin.ext (by dsimp [kf]; omega)
  have hdv : 3 - kf.val = d.val := by dsimp [kf]; omega
  let cap := rowCap ri d.val
  let e := digs d
  let i := lf / 2 ^ kf.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree ri ow nextRoot kf.val
  let rs := chainRequest (w0BgsEdge ri ow d.val sib) tree
  let v := edges d
  let honest := chain h rs (raw sib) 0 (cap - e)
  let cur := bgsClimb4From h tree ri ow lf digs edges leafVal kf.val
  have add {p : Query × Query} (mem : p ∈ bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges cur kf) :
      p ∈ bgsLevels4Checks h sk tree ri ow lf nextRoot digs edges leafVal :=
    List.mem_flatMap.mpr ⟨kf, List.mem_finRange kf, mem⟩
  by_cases he : e = 0
  · let req := mergeRequestC (w0BgsMerge ri ow d.val (i / 2)) tree
    let pathEnd := chain h (chainRequest (w0BgsEdge ri ow d.val i) tree) cur 0 cap
    let honestPathEnd := chain h (chainRequest (w0BgsEdge ri ow d.val i) tree) (raw i) 0 cap
    let honestSibEnd := chain h rs (raw sib) 0 cap
    let p := (req (ordered i pathEnd (chain h rs v (cap - e) e)),
      req (ordered i honestPathEnd honestSibEnd))
    have hmem : p ∈ bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges cur kf := by
      unfold bgsLevelChecks4
      simp only [hdv, hd]
      exact List.mem_cons_self ..
    refine ⟨p, add hmem, Or.inr ⟨by omega, pathEnd, ?_⟩⟩
    dsimp only [p]
    rw [he, chain, ordered_swap, xor_one_div_two]
  · let p := (rs (cap - e) v, rs (cap - e) honest)
    have hmem : p ∈ bgsLevelChecks4 h sk tree ri ow lf nextRoot digs edges cur kf := by
      unfold bgsLevelChecks4
      simp only [hdv, hd]
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (chainChecks_first h rs v honest (cap - e) e (Nat.pos_of_ne_zero he)))
    exact ⟨p, add hmem, Or.inl rfl⟩

theorem bgs_round_guard_use5 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (nextRoot : Nat → NodeC) (digs : Fin 5 → Nat) (sg : BgsRoundG4Sig) (child : NodeC) :
    ∃ p ∈ bgsRoundChecksG4 h sk tree ow lf nextRoot digs sg child,
      GuardUse tree 5 ow lf (capListG 4 - digs ⟨4, by decide⟩) sg.guard p.1 := by
  let e := digs ⟨4, by decide⟩
  let rg := chainRequest (w0BgsGuard 5 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 5 ow lf tree sk))
  let honest := chain h rg gSk 0 (capListG 4 - e)
  by_cases he : e = 0
  · let p := (reqBgsLeaf 5 ow lf tree (chain h rg sg.guard (capListG 4 - e) e) child,
      reqBgsLeaf 5 ow lf tree (chain h rg gSk 0 (capListG 4)) (nextRoot lf))
    refine ⟨p, List.mem_cons_self .., Or.inr ⟨?_, child, ?_⟩⟩
    · change capListG 4 - e = rowCap 5 (rowDepth 5)
      rw [he, Nat.sub_zero]; rfl
    · dsimp only [p]; rw [he]; rfl
  · let p := (rg (capListG 4 - e) sg.guard, rg (capListG 4 - e) honest)
    have mem := chainChecks_first h rg sg.guard honest (capListG 4 - e) e (Nat.pos_of_ne_zero he)
    exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ mem), Or.inl rfl⟩

theorem bgs_round_guard_use11 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sg : BgsRoundG3Sig) :
    ∃ p ∈ bgsRoundChecksG3 h sk tree ow lf digs sg,
      GuardUse tree 11 ow lf (capListL 3 - digs ⟨3, by decide⟩) sg.guard p.1 := by
  let e := digs ⟨3, by decide⟩
  let rg := chainRequest (w0BgsGuard 11 ow lf) tree
  let gSk := loNodeC (h (reqPrfBgs 11 ow lf tree sk))
  let honest := chain h rg gSk 0 (capListL 3 - e)
  by_cases he : e = 0
  · let p := (reqBgsLeaf 11 ow lf tree (chain h rg sg.guard (capListL 3 - e) e) zeroNodeC,
      reqBgsLeaf 11 ow lf tree (chain h rg gSk 0 (capListL 3)) zeroNodeC)
    refine ⟨p, List.mem_cons_self .., Or.inr ⟨?_, zeroNodeC, ?_⟩⟩
    · change capListL 3 - e = rowCap 11 (rowDepth 11)
      rw [he, Nat.sub_zero]; rfl
    · dsimp only [p]; rw [he]; rfl
  · let p := (rg (capListL 3 - e) sg.guard, rg (capListL 3 - e) honest)
    have mem := chainChecks_first h rg sg.guard honest (capListL 3 - e) e (Nat.pos_of_ne_zero he)
    exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ mem), Or.inl rfl⟩

theorem bgs_round_edge_use11 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sg : BgsRoundG3Sig) (d : Fin 3) :
    let k := 2 - d.val
    ∃ p ∈ bgsRoundChecksG3 h sk tree ow lf digs sg,
      EdgeUse tree 11 ow d.val ((lf / 2 ^ k) ^^^ 1) (capListL d.val - digs ⟨d.val, by omega⟩)
        (sg.edges d) p.1 := by
  let kf : Fin 3 := ⟨2 - d.val, by omega⟩
  have hd : (⟨2 - kf.val, by omega⟩ : Fin 3) = d := Fin.ext (by dsimp [kf]; omega)
  have hdv : 2 - kf.val = d.val := by dsimp [kf]; omega
  let cap := capListL d.val
  let e := digs ⟨d.val, by omega⟩
  let i := lf / 2 ^ kf.val
  let sib := i ^^^ 1
  let raw := bgsSubtreeF h sk tree 11 ow (fun _ => zeroNodeC) kf.val
  let rs := chainRequest (w0BgsEdge 11 ow d.val sib) tree
  let v := sg.edges d
  let honest := chain h rs (raw sib) 0 (cap - e)
  let gDig := digs ⟨3, by decide⟩
  let leafVal := loNodeC (h (reqBgsLeaf 11 ow lf tree
    (chain h (chainRequest (w0BgsGuard 11 ow lf) tree) sg.guard (capListL 3 - gDig) gDig) zeroNodeC))
  let cur := bgsClimb3From h tree ow lf (fun j => digs ⟨j.val, by omega⟩) sg.edges leafVal kf.val
  have add {p : Query × Query}
      (mem : p ∈ bgsLevelChecks3 h sk tree ow lf (fun j => digs ⟨j.val, by omega⟩) sg.edges cur kf) :
      p ∈ bgsRoundChecksG3 h sk tree ow lf digs sg :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨kf, List.mem_finRange kf, mem⟩))
  by_cases he : e = 0
  · let req := mergeRequestC (w0BgsMerge 11 ow d.val (i / 2)) tree
    let pathEnd := chain h (chainRequest (w0BgsEdge 11 ow d.val i) tree) cur 0 cap
    let honestPathEnd := chain h (chainRequest (w0BgsEdge 11 ow d.val i) tree) (raw i) 0 cap
    let honestSibEnd := chain h rs (raw sib) 0 cap
    let p := (req (ordered i pathEnd (chain h rs v (cap - e) e)),
      req (ordered i honestPathEnd honestSibEnd))
    have hmem : p ∈ bgsLevelChecks3 h sk tree ow lf (fun j => digs ⟨j.val, by omega⟩) sg.edges cur kf := by
      unfold bgsLevelChecks3
      simp only [hdv, hd]
      exact List.mem_cons_self ..
    refine ⟨p, add hmem, Or.inr ⟨?_, pathEnd, ?_⟩⟩
    · change capListL d.val - e = rowCap 11 d.val
      rw [he, Nat.sub_zero]; rfl
    · dsimp only [p]
      rw [he, chain, ordered_swap, xor_one_div_two]
  · let p := (rs (cap - e) v, rs (cap - e) honest)
    have hmem : p ∈ bgsLevelChecks3 h sk tree ow lf (fun j => digs ⟨j.val, by omega⟩) sg.edges cur kf := by
      unfold bgsLevelChecks3
      simp only [hdv, hd]
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (chainChecks_first h rs v honest (cap - e) e (Nat.pos_of_ne_zero he)))
    exact ⟨p, add hmem, Or.inl rfl⟩

theorem wots_chain_use (h : Hash) (sk : Node) (pos : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim : BitVec 256) (auth0 : NodeM) (c : Fin (htL l))
    (active : let a := h (reqWotsDigest l.val (htLeafIdx pos l) s.ctr (htTreeAddr pos l) claim)
      0 < unrankWots l (wotsRank l a) c) :
    let lf := htLeafIdx pos l
    let tree := htTreeAddr pos l
    let a := h (reqWotsDigest l.val lf s.ctr tree claim)
    let start := htW l - 1 - unrankWots l (wotsRank l a) c
    ∃ p ∈ wotsPrefixChecks h sk pos l s claim auth0,
      p.1 = reqWotsStep l.val lf c.val start tree (s.wots c) := by
  let lf := htLeafIdx pos l
  let tree := htTreeAddr pos l
  let a := h (reqWotsDigest l.val lf s.ctr tree claim)
  let count := unrankWots l (wotsRank l a) c
  let start := htW l - 1 - count
  let req := chainRequest (w0WotsStep l.val lf c.val) tree
  let canon := chainNode h sk l lf tree c start
  have mem := chainChecks_first h req (s.wots c) canon start count active
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, mem⟩)), rfl⟩

/-! ### BGS Exposure Audit -> `BgsCover.bgsCoveredList` -/

def SameOwner (cand src : HMsgDecoded) (ri : Fin BGS_ROUNDS) : Prop :=
  src.pos = cand.pos ∧ bgsOwner src ri = bgsOwner cand ri

def GuardExposure5 (hist : List HMsgDecoded) (cand : HMsgDecoded) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src ⟨5, by decide⟩ ∧
    src.edges11 ⟨5, by decide⟩ = cand.edges11 ⟨5, by decide⟩ ∧
    capListG 4 - rgDigit src.rkG5 ⟨4, by decide⟩ ≤ step

def GuardExposure11 (hist : List HMsgDecoded) (cand : HMsgDecoded) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src ⟨11, by decide⟩ ∧
    src.edge11 = cand.edge11 ∧
    capListL 3 - rlDigit src.rkL ⟨3, by decide⟩ ≤ step

def EdgeExposure5 (hist : List HMsgDecoded) (cand : HMsgDecoded) (d : Fin 4) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src ⟨5, by decide⟩ ∧
    let shift := 2 ^ (3 - d.val)
    ((src.edges11 ⟨5, by decide⟩).val / shift = (cand.edges11 ⟨5, by decide⟩).val / shift ∧
      capListG d.val - rgDigit src.rkG5 ⟨d.val, by omega⟩ ≤ step) ∨
    (src.edges11 ⟨5, by decide⟩).val / shift = ((cand.edges11 ⟨5, by decide⟩).val / shift) ^^^ 1

def EdgeExposure11 (hist : List HMsgDecoded) (cand : HMsgDecoded) (d : Fin 3) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src ⟨11, by decide⟩ ∧
    let shift := 2 ^ (2 - d.val)
    (src.edge11.val / shift = cand.edge11.val / shift ∧
      capListL d.val - rlDigit src.rkL ⟨d.val, by omega⟩ ≤ step) ∨
    src.edge11.val / shift = (cand.edge11.val / shift) ^^^ 1

def EdgeExposureGL (hist : List HMsgDecoded) (cand : HMsgDecoded)
    (r : Fin 11) (hr5 : r.val ≠ 5) (d : Fin 4) (step : Nat) : Prop :=
  let r12 : Fin BGS_ROUNDS := ⟨r.val, by unfold BGS_ROUNDS; omega⟩
  let rNext : Fin BGS_ROUNDS := ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩
  (∃ src ∈ hist, SameOwner cand src r12 ∧
    (inSibBlock d (cand.edges11 r) (src.edges11 r) ∨
      (inSameSubtree d (cand.edges11 r) (src.edges11 r) ∧
        rowCap r.val d.val - bgsWordGL src r hr5 d ≤ step))) ∨
  (∀ x : Fin 16, inSibBlock d (cand.edges11 r) x →
    KnownList hist cand.pos rNext ((bgsOwner cand r12).shift x))

/-- The sibling edge field in `s` for guardless round `r : Fin 11` (`r ≠ 5`), depth `d : Fin 4`. -/
def sigEdgeGL (s : Sig) (r : Fin 11) (_hr5 : r.val ≠ 5) (d : Fin 4) : NodeC :=
  if r.val = 0 then s.bgs0 d
  else if h : r.val < 5 then s.bgsHi ⟨r.val - 1, by omega⟩ d
  else s.bgsLo ⟨r.val - 6, by omega⟩ d

structure BgsExposureAudit (h : Hash) (sk : Node) (hist : List HMsgDecoded)
    (cand : HMsgDecoded) (s : Sig) : Prop where
  guard5 : ∀ p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL,
    let step := capListG 4 - rgDigit cand.rkG5 ⟨4, by decide⟩
    GuardUse (bgsTree cand) 5 (bgsOwner cand ⟨5, by decide⟩).addr
      (cand.edges11 ⟨5, by decide⟩).val step s.bgs5.guard p.1 →
      GuardExposure5 hist cand step
  edge5 : ∀ (d : Fin 4) (p : Query × Query),
    p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL →
    let step := capListG d.val - rgDigit cand.rkG5 ⟨d.val, by omega⟩
    EdgeUse (bgsTree cand) 5 (bgsOwner cand ⟨5, by decide⟩).addr d.val
      (((cand.edges11 ⟨5, by decide⟩).val / 2 ^ (3 - d.val)) ^^^ 1) step (s.bgs5.edges d) p.1 →
      EdgeExposure5 hist cand d step
  guard11 : ∀ p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL,
    let step := capListL 3 - rlDigit cand.rkL ⟨3, by decide⟩
    GuardUse (bgsTree cand) 11 (bgsOwner cand ⟨11, by decide⟩).addr
      cand.edge11.val step s.bgsL.guard p.1 →
      GuardExposure11 hist cand step
  edge11 : ∀ (d : Fin 3) (p : Query × Query),
    p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL →
    let step := capListL d.val - rlDigit cand.rkL ⟨d.val, by omega⟩
    EdgeUse (bgsTree cand) 11 (bgsOwner cand ⟨11, by decide⟩).addr d.val
      ((cand.edge11.val / 2 ^ (2 - d.val)) ^^^ 1) step (s.bgsL.edges d) p.1 →
      EdgeExposure11 hist cand d step
  edgeGL : ∀ (r : Fin 11) (hr5 : r.val ≠ 5) (d : Fin 4) (p : Query × Query),
    p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL →
    let ow := (bgsOwner cand ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr
    let step := rowCap r.val d.val - bgsWordGL cand r hr5 d
    EdgeUse (bgsTree cand) r.val ow d.val
      (((cand.edges11 r).val / 2 ^ (3 - d.val)) ^^^ 1) step (sigEdgeGL s r hr5 d) p.1 →
      EdgeExposureGL hist cand r hr5 d step

theorem bgs_covered_of_exposures (h : Hash) (sk : Node) (hist : List HMsgDecoded)
    (cand : HMsgDecoded) (s : Sig) (audit : BgsExposureAudit h sk hist cand s) :
    bgsCoveredList hist cand := by
  let tree := bgsTree cand
  let st := bgsVerifyState h cand s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL
  refine ⟨?_, ?_, ?_⟩
  · -- Guarded round 5 (`shapeG`)
    intro j
    let ow5 := (bgsOwner cand ⟨5, by decide⟩).addr
    let next5 := fun x => bgsRoundRootC h sk tree 5 ((ow5 % 16) * 16 + x)
    have ext5 {p : Query × Query}
        (hp : p ∈ bgsRoundChecksG4 h sk tree ow5 (cand.edges11 ⟨5, by decide⟩).val next5
          (rgDigit cand.rkG5) s.bgs5 (st 5)) :
        p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL := by
      unfold bgsChecks
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp))
    by_cases hj : j.val = 4
    · have hjEq : j = ⟨4, by decide⟩ := Fin.ext hj
      obtain ⟨p, hp, huse⟩ := bgs_round_guard_use5 h sk tree ow5 (cand.edges11 ⟨5, by decide⟩).val
        next5 (rgDigit cand.rkG5) s.bgs5 (st 5)
      obtain ⟨src, hsrc, hso, hlf, hle⟩ := audit.guard5 p (ext5 hp) huse
      refine ⟨src, hsrc, hso.1, hso.2, ?_⟩
      unfold priorMeets
      simp only [shapeG, hj, ↓reduceIte, hjEq]
      have hcap : rgDigit cand.rkG5 ⟨4, by decide⟩ ≤ capListG 4 := by
        simpa [capListG, rgCaps] using rgDigit_le cand.rkG5 ⟨4, by decide⟩
      have hle' : rgDigit cand.rkG5 ⟨4, by decide⟩ ≤ rgDigit src.rkG5 ⟨4, by decide⟩ := by omega
      rw [rgDigit_eq, rgDigit_eq] at hle'
      exact ⟨hlf, hle'⟩
    · have hjlt : j.val < 4 := by have h := j.isLt; change j.val < 5 at h; omega
      let d : Fin 4 := ⟨j.val, hjlt⟩
      have hjEq : (⟨d.val, by omega⟩ : Fin 5) = j := Fin.ext rfl
      have extLv {p : Query × Query}
          (hp : p ∈ bgsLevels4Checks h sk tree 5 ow5 (cand.edges11 ⟨5, by decide⟩).val next5
            (fun d => rgDigit cand.rkG5 ⟨d.val, by omega⟩) s.bgs5.edges
            (loNodeC (h (reqBgsLeaf 5 ow5 (cand.edges11 ⟨5, by decide⟩).val tree
              (chain h (chainRequest (w0BgsGuard 5 ow5 (cand.edges11 ⟨5, by decide⟩).val) tree)
                s.bgs5.guard (capListG 4 - rgDigit cand.rkG5 ⟨4, by decide⟩) (rgDigit cand.rkG5 ⟨4, by decide⟩))
              (st 5))))) :
          p ∈ bgsRoundChecksG4 h sk tree ow5 (cand.edges11 ⟨5, by decide⟩).val next5
            (rgDigit cand.rkG5) s.bgs5 (st 5) :=
        List.mem_cons_of_mem _ (List.mem_append_right _ hp)
      obtain ⟨p, hp, huse⟩ := bgs_levels4_edge_use h sk tree 5 ow5 (cand.edges11 ⟨5, by decide⟩).val
        next5 (fun d => rgDigit cand.rkG5 ⟨d.val, by omega⟩) s.bgs5.edges _ d
      obtain ⟨src, hsrc, hso, hedge⟩ := audit.edge5 d p (ext5 (extLv hp)) huse
      refine ⟨src, hsrc, hso.1, hso.2, ?_⟩
      unfold priorMeets pathChild
      simp only [shapeG, hj, ↓reduceIte]
      rcases hedge with ⟨hsame, hle⟩ | hsib
      · right
        have hcap : rgDigit cand.rkG5 ⟨d.val, by omega⟩ ≤ capListG d.val := by
          have hall : ∀ x : Fin 4, rgDigit cand.rkG5 ⟨x.val, by omega⟩ ≤ capListG x.val := fun x => by
            fin_cases x <;> simpa [capListG, rgCaps] using rgDigit_le cand.rkG5 _
          exact hall d
        have hle' : rgDigit cand.rkG5 j ≤ rgDigit src.rkG5 j := by rw [← hjEq]; omega
        rw [rgDigit_eq, rgDigit_eq] at hle'
        exact ⟨by simpa [shapeG, d] using hsame, hle'⟩
      · left; simpa [shapeG, d] using hsib
  · -- Guarded terminal round 11 (`shapeL`)
    intro j
    let ow11 := (bgsOwner cand ⟨11, by decide⟩).addr
    have ext11 {p : Query × Query}
        (hp : p ∈ bgsRoundChecksG3 h sk tree ow11 cand.edge11.val (rlDigit cand.rkL) s.bgsL) :
        p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL := by
      unfold bgsChecks
      exact List.mem_append_right _ hp
    by_cases hj : j.val = 3
    · have hjEq : j = ⟨3, by decide⟩ := Fin.ext hj
      obtain ⟨p, hp, huse⟩ := bgs_round_guard_use11 h sk tree ow11 cand.edge11.val (rlDigit cand.rkL) s.bgsL
      obtain ⟨src, hsrc, hso, hlf, hle⟩ := audit.guard11 p (ext11 hp) huse
      refine ⟨src, hsrc, hso.1, hso.2, ?_⟩
      unfold priorMeets
      simp only [shapeL, ↓reduceIte, hjEq]
      have hcap : rlDigit cand.rkL ⟨3, by decide⟩ ≤ capListL 3 := by
        simpa [capListL, rlCaps] using rlDigit_le cand.rkL ⟨3, by decide⟩
      have hle' : rlDigit cand.rkL ⟨3, by decide⟩ ≤ rlDigit src.rkL ⟨3, by decide⟩ := by omega
      rw [rlDigit_eq, rlDigit_eq] at hle'
      exact ⟨hlf, hle'⟩
    · have hjlt : j.val < 3 := by have h := j.isLt; change j.val < 4 at h; omega
      let d : Fin 3 := ⟨j.val, hjlt⟩
      have hjEq : (⟨d.val, by omega⟩ : Fin 4) = j := Fin.ext rfl
      obtain ⟨p, hp, huse⟩ := bgs_round_edge_use11 h sk tree ow11 cand.edge11.val (rlDigit cand.rkL) s.bgsL d
      obtain ⟨src, hsrc, hso, hedge⟩ := audit.edge11 d p (ext11 hp) huse
      refine ⟨src, hsrc, hso.1, hso.2, ?_⟩
      unfold priorMeets pathChild
      simp only [shapeL, hj, ↓reduceIte]
      rcases hedge with ⟨hsame, hle⟩ | hsib
      · right
        have hcap : rlDigit cand.rkL ⟨d.val, by omega⟩ ≤ capListL d.val := by
          have hall : ∀ x : Fin 3, rlDigit cand.rkL ⟨x.val, by omega⟩ ≤ capListL x.val := fun x => by
            fin_cases x <;> simpa [capListL, rlCaps] using rlDigit_le cand.rkL _
          exact hall d
        have hle' : rlDigit cand.rkL j ≤ rlDigit src.rkL j := by rw [← hjEq]; omega
        rw [rlDigit_eq, rlDigit_eq] at hle'
        exact ⟨by simpa [shapeL, d] using hsame, hle'⟩
      · left; simpa [shapeL, d] using hsib
  · -- Guardless rounds `r ∈ {0..4, 6..10}`
    intro r hr5 d
    have hGL_edge : EdgeExposureGL hist cand r hr5 d (rowCap r.val d.val - bgsWordGL cand r hr5 d) := by
      by_cases hr0 : r.val = 0
      · have hrEq : r = ⟨0, by decide⟩ := Fin.ext hr0
        subst hrEq
        have hw : bgsWordGL cand ⟨0, by decide⟩ hr5 = r0Digit cand.rk0 := by
          funext j; simp [bgsWordGL, r0Digit_eq]
        obtain ⟨p, hp, huse⟩ := bgs_levels4_edge_use h sk tree 0 cand.uInit.val
          (cand.edges11 ⟨0, by decide⟩).val
          (fun lf => bgsRoundRootC h sk tree 10 ((cand.uInit.val % 16) * 16 + lf))
          (r0Digit cand.rk0) s.bgs0 _ d
        have hpMem : p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL := by
          unfold bgsChecks
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))))
        have huse' : EdgeUse tree 0 (bgsOwner cand ⟨0, by decide⟩).addr d.val
            (((cand.edges11 ⟨0, by decide⟩).val / 2 ^ (3 - d.val)) ^^^ 1)
            (rowCap 0 d.val - bgsWordGL cand ⟨0, by decide⟩ hr5 d)
            (sigEdgeGL s ⟨0, by decide⟩ hr5 d) p.1 := by
          simpa only [bgsOwner_zero, initOwner_addr, hw, sigEdgeGL, ↓reduceIte] using huse
        exact audit.edgeGL ⟨0, by decide⟩ hr5 d p hpMem huse'
      · by_cases hrlt5 : r.val < 5
        · let rf : Fin 4 := ⟨r.val - 1, by omega⟩
          have hrEq : r.val = rf.val + 1 := by dsimp [rf]; omega
          have hw : bgsWordGL cand r hr5 = rglDigit (cand.rkGL ⟨rf.val, by omega⟩) := by
            funext j; simp [bgsWordGL, hr0, hrlt5, rglDigit_eq, rf]
          let ow := (bgsOwner cand ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr
          let lf := (cand.edges11 r).val
          let nextFn := fun x => bgsRoundRootC h sk tree (9 - rf.val) ((ow % 16) * 16 + x)
          obtain ⟨p, hp, huse⟩ := bgs_levels4_edge_use h sk tree r.val ow lf nextFn
            (rglDigit (cand.rkGL ⟨rf.val, by omega⟩)) (s.bgsHi rf) _ d
          have hpMem : p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL := by
            unfold bgsChecks
            apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
            apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨rf, List.mem_finRange rf, ?_⟩
            unfold bgsRoundChecksGL4
            have hrf1 : (⟨rf.val + 1, by omega⟩ : Fin 11) = r := Fin.ext hrEq.symm
            simpa only [← hrEq, hrf1, ow, lf, nextFn] using List.mem_cons_of_mem _ hp
          have huse' : EdgeUse tree r.val ow d.val
              (((cand.edges11 r).val / 2 ^ (3 - d.val)) ^^^ 1)
              (rowCap r.val d.val - bgsWordGL cand r hr5 d)
              (sigEdgeGL s r hr5 d) p.1 := by
            simpa only [hw, sigEdgeGL, hr0, hrlt5, ↓reduceIte, ↓reduceDIte, rf] using huse
          exact audit.edgeGL r hr5 d p hpMem huse'
        · let rf : Fin 5 := ⟨r.val - 6, by omega⟩
          have hrEq : r.val = rf.val + 6 := by dsimp [rf]; omega
          have h4rf : 4 + rf.val = r.val - 2 := by dsimp [rf]; omega
          have hw : bgsWordGL cand r hr5 = rglDigit (cand.rkGL ⟨4 + rf.val, by omega⟩) := by
            funext j; simp [bgsWordGL, hr0, hrlt5, rglDigit_eq, h4rf]
          let ow := (bgsOwner cand ⟨r.val, by unfold BGS_ROUNDS; omega⟩).addr
          let lf := (cand.edges11 r).val
          let nextFn := fun x => bgsRoundRootC h sk tree (4 - rf.val) ((ow % 16) * 16 + x)
          obtain ⟨p, hp, huse⟩ := bgs_levels4_edge_use h sk tree r.val ow lf nextFn
            (rglDigit (cand.rkGL ⟨4 + rf.val, by omega⟩)) (s.bgsLo rf) _ d
          have hpMem : p ∈ bgsChecks h sk cand s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL := by
            unfold bgsChecks
            apply List.mem_append_left; apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨rf, List.mem_finRange rf, ?_⟩
            unfold bgsRoundChecksGL4
            have hrf6 : (⟨rf.val + 6, by omega⟩ : Fin 11) = r := Fin.ext hrEq.symm
            simpa only [← hrEq, hrf6, ow, lf, nextFn] using List.mem_cons_of_mem _ hp
          have huse' : EdgeUse tree r.val ow d.val
              (((cand.edges11 r).val / 2 ^ (3 - d.val)) ^^^ 1)
              (rowCap r.val d.val - bgsWordGL cand r hr5 d)
              (sigEdgeGL s r hr5 d) p.1 := by
            simpa only [hw, sigEdgeGL, hr0, hrlt5, ↓reduceIte, ↓reduceDIte, rf] using huse
          exact audit.edgeGL r hr5 d p hpMem huse'
    rcases hGL_edge with ⟨src, hsrc, hso, hm⟩ | hbu
    · left
      refine ⟨src, hsrc, hso.1, hso.2, ?_⟩
      rcases hm with hsib | ⟨hsame, hle⟩
      · exact Or.inl hsib
      · right
        have hcap : bgsWordGL cand r hr5 d ≤ rowCap r.val d.val := by
          have hrc : rowCap r.val d.val = if r.val = 0 then capList0 d.val else capListGL d.val := by
            unfold rowCap
            simp [hr5, show r.val ≠ 11 by omega]
          rw [hrc]; unfold bgsWordGL
          split_ifs with h0 hlt5
          · have := r0Digit_le cand.rk0 d; rw [r0Digit_eq] at this
            fin_cases d <;> simpa [capList0, r0Caps] using this
          · have := rglDigit_le (cand.rkGL ⟨r.val - 1, by omega⟩) d; rw [rglDigit_eq] at this
            fin_cases d <;> simpa [capListGL, rglCaps] using this
          · have := rglDigit_le (cand.rkGL ⟨r.val - 2, by omega⟩) d; rw [rglDigit_eq] at this
            fin_cases d <;> simpa [capListGL, rglCaps] using this
        exact ⟨hsame, by omega⟩
    · exact Or.inr hbu

end ShrincsGolfCandidate.F139_2846.Extraction
