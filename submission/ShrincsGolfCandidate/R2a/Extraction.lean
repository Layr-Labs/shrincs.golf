import ShrincsGolfCandidate.R2a.SecCodec
import ShrincsGolfCandidate.R2a.BgsCover
import ShrincsGolfCandidate.R2a.CarryFacts
import ShrincsGolfCandidate.R2a.SecBlindGame

/-!
# R2a extraction

A verifying signature whose verifier queries are `Clear` is the honest signature. `Clear`
compares each verifier query with the canonical query at its address in the form in which the
verifier consumes that output (`SecBlindGame.outputForm`): radix-5 chain nodes, radix-5 Merkle
nodes, the raw 256-bit internal roots, and the raw low 128 bits of the layer-3 root (the public
key). This is V3's extraction with V3's width-aware BGS steps, on the R2a node maps.
-/

namespace ShrincsGolfCandidate.R2a.Extraction

open ShrincsGolf Requests Digits BgsCode BgsOccupancy Spec SecCodec
open SecBlindGame (outputForm wideOutput outputForm_wide)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] qBlock1 qBlock6 qBlock7

/-! ### Consumed forms -/

/-- Two answers agree in the form in which the verifier consumes the output of `q`. -/
def Agree (q : Query) (a b : BitVec 256) : Prop :=
  (outputForm q).label a = (outputForm q).label b

/-- Each pair records a verifier query and the canonical query at its address. -/
def Clear (h : Hash) (checks : List (Query × Query)) : Prop :=
  ∀ p ∈ checks, Agree p.1 (h p.1) (h p.2) → p.1 = p.2

theorem Clear.mono {h : Hash} {a b : List (Query × Query)} (clear : Clear h b)
    (sub : a ⊆ b) : Clear h a :=
  fun p hp he => clear p (sub hp) he

theorem Clear.append {h : Hash} {a b : List (Query × Query)} (clear : Clear h (a ++ b)) :
    Clear h a ∧ Clear h b :=
  ⟨clear.mono (fun _ h => List.mem_append_left _ h),
    clear.mono (fun _ h => List.mem_append_right _ h)⟩

theorem Clear.cons {h : Hash} {p : Query × Query} {ps : List (Query × Query)}
    (clear : Clear h (p :: ps)) :
    (Agree p.1 (h p.1) (h p.2) → p.1 = p.2) ∧ Clear h ps :=
  ⟨clear p (List.mem_cons_self ..), clear.mono (fun _ h => List.mem_cons_of_mem _ h)⟩

theorem agree_of_eq (q : Query) {a b : BitVec 256} (e : a = b) : Agree q a b := by
  subst e
  rfl

theorem agree_chain {q : Query} (form : outputForm q = .chain) {a b : BitVec 256}
    (e : loNode129 a = loNode129 b) : Agree q a b := by
  unfold Agree
  rw [form]
  exact congrArg BlindCore.Label.chain e

theorem agree_merkle {q : Query} (form : outputForm q = .merkle) {a b : BitVec 256}
    (e : loNode a = loNode b) : Agree q a b := by
  unfold Agree
  rw [form]
  exact congrArg BlindCore.Label.merkle e

theorem agree_low {q : Query} (form : outputForm q = .low) {a b : BitVec 256}
    (e : rawNode a = rawNode b) : Agree q a b := by
  unfold Agree
  rw [form]
  exact congrArg BlindCore.Label.low e

def mergeRequest (header : BitVec 64) (tree : BitVec 64) (p : Node × Node) : Query :=
  qBlock1 header tree p.1.1 p.1.2 p.2.1 p.2.2 0#64 0#64

def mergeRequest129 (header : BitVec 64) (tree : BitVec 64)
    (p : Node129 × Node129) : Query :=
  qBlock1 header tree p.1.1 p.1.2.1 p.2.1 p.2.2.1
    (topBit64 p.1.2.2) (topBit64 p.2.2.2)

private theorem header_nat (n : Nat) (h : n < 2 ^ 48) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (h.trans (by decide))

/-- `outputForm` reads only word 0. -/
theorem outputForm_of_word0 (q : Query) (n : Nat) (hn : n < 2 ^ 48)
    (w : word0Of q = BitVec.ofNat 64 n) :
    outputForm q =
      if ([1, 2, 3, 6].contains (n / 4 % 64) ||
          (n / 4 % 64 == 4 && !decide (n / 2 ^ 8 % 16 = 0 ∧ n / 2 ^ 18 % 8 = 0 ∧ n / 2 ^ 21 % 64 = 0)))
      then .chain
      else if n / 4 % 64 = 5 ∧ n / 2 ^ 8 % 16 = 0 then .raw
      else if n / 4 % 64 = 8 ∧ ((n / 2 ^ 8 % 16 = 0 ∧ n / 2 ^ 12 % 16 = 9) ∨
          (n / 2 ^ 8 % 16 = 1 ∧ n / 2 ^ 12 % 16 = 10) ∨ (n / 2 ^ 8 % 16 = 2 ∧ n / 2 ^ 12 % 16 = 9))
      then .raw
      else if n / 4 % 64 = 8 ∧ n / 2 ^ 8 % 16 = 3 ∧ n / 2 ^ 12 % 16 = 9 then .low
      else .merkle := by
  simp only [outputForm, wideOutput, kindOf, w, header_nat n hn]

/-- XMSS merges: Merkle below the top, raw 256 bits at the tops of layers `0..2`, raw low
128 bits at the top of layer 3. -/
theorem form_xmss (l : Fin 4) (ht p : Nat) (tree : BitVec 64) (pr : Node × Node) (hh : ht < 16) :
    outputForm (mergeRequest (w0XmssNode l.val ht p) tree pr) =
      if ht = htH l then (if l.val = 3 then .low else .raw) else .merkle := by
  have hp : p % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have hl : l.val < 4 := l.isLt
  rw [outputForm_of_word0 (mergeRequest (w0XmssNode l.val ht p) tree pr)
    (32 + 2 ^ 8 * (l.val % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096))
    (by omega) (word0Of_qBlock1 _ _ _ _ _ _ _ _)]
  have k8 : (32 + 2 ^ 8 * (l.val % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096)) / 4 % 64 = 8 := by
    omega
  have fa : (32 + 2 ^ 8 * (l.val % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096)) / 2 ^ 8 % 16 =
      l.val := by omega
  have fh : (32 + 2 ^ 8 * (l.val % 16) + 2 ^ 12 * (ht % 16) + 2 ^ 16 * (p % 4096)) / 2 ^ 12 % 16 =
      ht := by omega
  rw [k8, fa, fh]
  fin_cases l <;> simp [htH]

/-- BGS u-tree merges: raw 256 bits at level 0, Merkle above. -/
theorem form_top (lvl p : Nat) (tree : BitVec 64) (pr : Node × Node) (hl : lvl < 16) :
    outputForm (mergeRequest (w0BgsTopMerge lvl p) tree pr) = if lvl = 0 then .raw else .merkle := by
  have hp : p % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [outputForm_of_word0 (mergeRequest (w0BgsTopMerge lvl p) tree pr)
    (20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64)) (by omega) (word0Of_qBlock1 _ _ _ _ _ _ _ _)]
  have k5 : (20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64)) / 4 % 64 = 5 := by omega
  have fa : (20 + 2 ^ 8 * (lvl % 16) + 2 ^ 12 * (p % 64)) / 2 ^ 8 % 16 = lvl := by omega
  rw [k5, fa]
  by_cases e : lvl = 0 <;> simp [e]

/-- BGS owner merges: chain form, except the round-zero owner root (Merkle, via `chainToMerkle`). -/
theorem form_bgsMerge (ri ow d p : Nat) (tree : BitVec 64) (pr : Node129 × Node129) :
    outputForm (mergeRequest129 (w0BgsMerge ri ow d p) tree pr) =
      if ri % 16 = 0 ∧ d % 8 = 0 ∧ p % 64 = 0 then .merkle else .chain := by
  have hr : ri % 16 < 16 := Nat.mod_lt _ (by decide)
  have ho : ow % 64 < 64 := Nat.mod_lt _ (by decide)
  have hd : d % 8 < 8 := Nat.mod_lt _ (by decide)
  have hp : p % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [outputForm_of_word0 (mergeRequest129 (w0BgsMerge ri ow d p) tree pr)
    (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64))
    (by omega) (word0Of_qBlock1 _ _ _ _ _ _ _ _)]
  have k4 : (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64)) /
      4 % 64 = 4 := by omega
  have fr : (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64)) /
      2 ^ 8 % 16 = ri % 16 := by omega
  have fd : (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64)) /
      2 ^ 18 % 8 = d % 8 := by omega
  have fp : (16 + 2 ^ 8 * (ri % 16) + 2 ^ 12 * (ow % 64) + 2 ^ 18 * (d % 8) + 2 ^ 21 * (p % 64)) /
      2 ^ 21 % 64 = p % 64 := by omega
  rw [k4, fr, fd, fp]
  by_cases z : ri % 16 = 0 ∧ d % 8 = 0 ∧ p % 64 = 0
  · simp [z]
  · simp [z]

theorem form_compress (l : Fin 4) (lf : Nat) (tree : BitVec 64) (ends : Fin (htL l) → Node129) :
    outputForm (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends) = .merkle := by
  simp [outputForm, wideOutput, kindOf_reqWotsCompress]

theorem form_leaf (ri ow lf : Nat) (tree : BitVec 64) (g c : Node129) :
    outputForm (reqBgsLeaf ri ow lf tree g c) = .chain :=
  outputForm_wide (by simp [wideOutput, kindOf_reqBgsLeaf])

private theorem nodes_of_qBlock1_eq {hdr addr : BitVec 64} {x y z x' y' z' : Node}
    (eq : qBlock1 hdr addr x.1 x.2 y.1 y.2 z.1 z.2 =
      qBlock1 hdr addr x'.1 x'.2 y'.1 y'.2 z'.1 z'.2) :
    x = x' ∧ y = y' ∧ z = z' := by
  have w := qBlock1_words eq
  exact ⟨Prod.ext w.2.2.1 w.2.2.2.1, Prod.ext w.2.2.2.2.1 w.2.2.2.2.2.1,
    Prod.ext w.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2⟩

/-- An addressed chain evaluates one public hash at each step. -/
def chain (h : Hash) (req : Nat → Node129 → Query) (x : Node129) (s : Nat) : Nat → Node129
  | 0 => x
  | n + 1 => chain h req (loNode129 (h (req s x))) (s + 1) n

def chainChecks (h : Hash) (req : Nat → Node129 → Query) (x y : Node129) (s : Nat) :
    Nat → List (Query × Query)
  | 0 => []
  | n + 1 => (req s x, req s y) ::
      chainChecks h req (loNode129 (h (req s x))) (loNode129 (h (req s y))) (s + 1) n

def chainRequest (header : Nat → BitVec 64) (addr : BitVec 64) (s : Nat) (x : Node129) :
    Query :=
  qBlock1 (header s) addr x.1 x.2.1 0#64 0#64 (topBit64 x.2.2) 0#64

theorem chain_add (h : Hash) (req : Nat → Node129 → Query) (x : Node129) (s m n : Nat) :
    chain h req (chain h req x s m) (s + m) n = chain h req x s (m + n) := by
  induction m generalizing x s with
  | zero => simp [chain]
  | succ m ih =>
    rw [Nat.succ_add, chain, chain, show s + (m + 1) = s + 1 + m by omega]
    exact ih _ _

theorem guard_form (ri ow lf : Nat) (tree : BitVec 64) (j : Nat) (x : Node129) :
    outputForm (chainRequest (w0BgsGuard ri ow lf) tree j x) = .chain :=
  outputForm_wide (by
    change wideOutput (reqBgsGuard ri ow lf j tree x) = true
    simp [wideOutput, kindOf_reqBgsGuard])

theorem edge_form (ri ow d idx : Nat) (tree : BitVec 64) (j : Nat) (x : Node129) :
    outputForm (chainRequest (w0BgsEdge ri ow d idx) tree j x) = .chain :=
  outputForm_wide (by
    change wideOutput (reqBgsEdge ri ow d idx j tree x) = true
    simp [wideOutput, kindOf_reqBgsEdge])

theorem step_form (layer lf ch : Nat) (tree : BitVec 64) (j : Nat) (x : Node129) :
    outputForm (chainRequest (w0WotsStep layer lf ch) tree j x) = .chain :=
  outputForm_wide (by
    change wideOutput (reqWotsStep layer lf ch j tree x) = true
    simp [wideOutput, kindOf_reqWotsStep])

theorem chain_extract (h : Hash) (header : Nat → BitVec 64) (address : BitVec 64)
    (x y : Node129) (s n : Nat)
    (wide : ∀ i node, outputForm (chainRequest header address i node) = .chain)
    (clear : Clear h (chainChecks h (chainRequest header address) x y s n))
    (eq : chain h (chainRequest header address) x s n =
      chain h (chainRequest header address) y s n) : x = y := by
  induction n generalizing x y s with
  | zero => exact eq
  | succ n ih =>
    obtain ⟨head, tail⟩ := Clear.cons clear
    have hn := ih _ _ _ tail (by simpa only [chain] using eq)
    have words := qBlock1_words (head (agree_chain (wide _ _) hn))
    exact Prod.ext words.2.2.1 (Prod.ext words.2.2.2.1
      (topBit64_injective words.2.2.2.2.2.2.1))

theorem chainChecks_first (h : Hash) (req : Nat → Node129 → Query) (x y : Node129) (s n : Nat)
    (hn : 0 < n) : (req s x, req s y) ∈ chainChecks h req x y s n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact List.mem_cons_self ..

theorem guard_chain (h : Hash) (r o f : Nat) (t : BitVec 64) (x : Node129) (s n : Nat) :
    chain h (chainRequest (w0BgsGuard r o f) t) x s n = bgsGuardChainF h r o f t x s n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih => exact ih _ _

theorem edge_chain (h : Hash) (r o d i : Nat) (t : BitVec 64) (x : Node129) (s n : Nat) :
    chain h (chainRequest (w0BgsEdge r o d i) t) x s n = bgsEdgeChainF h r o d i t x s n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih => exact ih _ _

theorem wots_chain (h : Hash) (l : Fin 4) (f c : Nat) (t : BitVec 64)
    (x : Node129) (s n : Nat) :
    chain h (chainRequest (w0WotsStep l.val f c) t) x s n = wotsChainF h l f c t x s n := by
  induction n generalizing x s with
  | zero => rfl
  | succ n ih => exact ih _ _

/-- The selected counter passes, all earlier counters fail, and the counter is in range. -/
theorem findCtrAux_some (p : Nat → Bool) (fuel start c : Nat)
    (h : findCtrAux p fuel start = some c) :
    start ≤ c ∧ c < start + fuel ∧ p c = true ∧
      ∀ j, start ≤ j → j < c → p j = false := by
  induction fuel generalizing start with
  | zero => simp [findCtrAux] at h
  | succ fuel ih =>
    cases hp : p start with
    | true =>
      simp only [findCtrAux, hp, ↓reduceIte, Option.some.injEq] at h
      subst start
      exact ⟨Nat.le_refl _, by omega, hp, fun j hj hj' => by omega⟩
    | false =>
      simp only [findCtrAux, hp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hs, hc, hgood, hbad⟩ := ih (start + 1) h
      refine ⟨by omega, by omega, hgood, fun j hj hj' => ?_⟩
      by_cases he : j = start
      · simpa only [he] using hp
      · exact hbad j (by omega) hj'

theorem findCtrAux_none (p : Nat → Bool) (fuel start : Nat)
    (h : findCtrAux p fuel start = none) :
    ∀ j, start ≤ j → j < start + fuel → p j = false := by
  induction fuel generalizing start with
  | zero => intro j h₁ h₂; omega
  | succ fuel ih =>
    cases hp : p start with
    | true => simp [findCtrAux, hp] at h
    | false =>
      simp only [findCtrAux, hp, Bool.false_eq_true, ↓reduceIte] at h
      intro j hj hj'
      by_cases he : j = start
      · simpa only [he] using hp
      · exact ih (start + 1) h j (by omega) (by omega)

theorem findCtrAux_eq_some (p : Nat → Bool) (fuel start c : Nat)
    (hs : start ≤ c) (hc : c < start + fuel) (hp : p c = true)
    (hf : ∀ j, start ≤ j → j < c → p j = false) :
    findCtrAux p fuel start = some c := by
  cases h : findCtrAux p fuel start with
  | none => rw [findCtrAux_none p fuel start h c hs hc] at hp; contradiction
  | some d =>
    obtain ⟨hd₁, hd₂, hd₃, hd₄⟩ := findCtrAux_some p fuel start d h
    obtain hlt | rfl | hgt := lt_trichotomy c d
    · rw [hd₄ c hs hlt] at hp; contradiction
    · rfl
    · rw [hf d hd₁ hgt] at hd₃; contradiction

theorem hMsg_accepted_of_signed_counter (h : Hash) (r : Node) (f : Nat) (m : Message) (c : Nat)
    (hc : findFtsCtrF h r f m = some c) :
    c < 2 ^ 24 ∧ hmsgAccept (h (reqHMsg f (foldSalt r c) m)) = true ∧
      ∀ j < c, hmsgAccept (h (reqHMsg f (foldSalt r j) m)) = false := by
  obtain ⟨_, hb, ha, hf⟩ := findCtrAux_some _ _ _ _ hc
  exact ⟨lt_of_lt_of_le hb (by decide), ha, fun j hj => hf j (Nat.zero_le _) hj⟩

theorem hMsg_after_rejected_prefix (h : Hash) (r : Node) (f : Nat) (m : Message) (c : Nat)
    (hc : findFtsCtrF h r f m = some c) (j : Nat)
    (accept : hmsgAccept (h (reqHMsg f (foldSalt r j) m)) = true) : c ≤ j := by
  have hf := (hMsg_accepted_of_signed_counter h r f m c hc).2.2
  exact Nat.le_of_not_gt (fun hn => Bool.noConfusion (accept.symm.trans (hf j hn)))

def ordered {α : Type} (i : Nat) (path sibling : α) : α × α :=
  if i % 2 = 0 then (path, sibling) else (sibling, path)

theorem ordered_pair {α : Type} (i : Nat) (a b : α) :
    ordered i a b = (if i % 2 = 0 then a else b, if i % 2 = 0 then b else a) := by
  unfold ordered
  split_ifs <;> rfl

theorem ordered_injective {α : Type} (i : Nat) {a b u v : α}
    (h : ordered i a b = ordered i u v) : a = u ∧ b = v := by
  by_cases hp : i % 2 = 0
  · simpa only [ordered, if_pos hp, Prod.mk.injEq] using h
  · have h' : b = v ∧ a = u := by simpa only [ordered, if_neg hp, Prod.mk.injEq] using h
    exact h'.symm

theorem ordered_nodes {α : Type} (i : Nat) (node : Nat → α) :
    ordered i (node i) (node (i ^^^ 1)) = (node (2 * (i / 2)), node (2 * (i / 2) + 1)) := by
  have ⟨hl, hr⟩ := child_indices i
  by_cases hp : i % 2 = 0 <;>
    simp only [hp, if_true, if_false] at hl hr <;>
    simp only [ordered, hp, if_true, if_false] <;>
    exact Prod.ext (congrArg node hl) (congrArg node hr)

theorem merge_extract (h : Hash) (header : BitVec 64) (tree : BitVec 64) (i : Nat)
    (a b u v : Node)
    (clear : Clear h [(mergeRequest header tree (ordered i a b),
        mergeRequest header tree (ordered i u v))])
    (eq : Agree (mergeRequest header tree (ordered i a b))
      (h (mergeRequest header tree (ordered i a b))) (h (mergeRequest header tree (ordered i u v)))) :
    a = u ∧ b = v := by
  have hp := clear _ (List.mem_cons_self ..) eq
  have hn := nodes_of_qBlock1_eq
    (x := (ordered i a b).1) (y := (ordered i a b).2) (z := (0#64, 0#64))
    (x' := (ordered i u v).1) (y' := (ordered i u v).2) (z' := (0#64, 0#64)) hp
  exact ordered_injective i (Prod.ext hn.1 hn.2.1)

private theorem div_pow_succ (n k : Nat) : n / 2 ^ (k + 1) = n / 2 ^ k / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-- At each level the two paths use the same parent address. -/
def pathChecks (header : Nat → Nat → BitVec 64) (tree : BitVec 64) (idx : Nat)
    (actual sib : Nat → Node) (honest : Nat → Nat → Node) (height : Nat) :
    List (Query × Query) :=
  (List.range height).map fun k =>
    let i := idx / 2 ^ k
    let req := mergeRequest (header k (i / 2)) tree
    (req (ordered i (actual k) (sib k)),
      req (ordered i (honest k i) (honest k (i ^^^ 1))))

theorem path_extract (h : Hash) (header : Nat → Nat → BitVec 64) (tree : BitVec 64) (idx : Nat)
    (actual sib : Nat → Node) (honest : Nat → Nat → Node) (height : Nat)
    (form : ∀ k < height, ∀ pr,
      outputForm (mergeRequest (header k (idx / 2 ^ k / 2)) tree pr) = .merkle)
    (actualStep : ∀ k < height, actual (k + 1) =
      let i := idx / 2 ^ k
      loNode (h (mergeRequest (header k (i / 2)) tree (ordered i (actual k) (sib k)))))
    (honestStep : ∀ k < height, honest (k + 1) (idx / 2 ^ (k + 1)) =
      let i := idx / 2 ^ k
      loNode (h (mergeRequest (header k (i / 2)) tree
        (ordered i (honest k i) (honest k (i ^^^ 1))))))
    (clear : Clear h (pathChecks header tree idx actual sib honest height))
    (root : actual height = honest height (idx / 2 ^ height)) :
    actual 0 = honest 0 idx ∧ ∀ k < height, sib k = honest k ((idx / 2 ^ k) ^^^ 1) := by
  have descend : ∀ k ≤ height, actual k = honest k (idx / 2 ^ k) →
      actual 0 = honest 0 idx ∧ ∀ j < k, sib j = honest j ((idx / 2 ^ j) ^^^ 1) := by
    intro k
    induction k with
    | zero =>
      intro _ he
      simp only [pow_zero, Nat.div_one] at he
      exact ⟨he, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ k ih =>
      intro hk he
      have hk' : k < height := by omega
      rw [actualStep k hk', honestStep k hk'] at he
      have stepClear : Clear h (pathChecks header tree idx actual sib honest (k + 1)) :=
        clear.mono (by
          intro p hp
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
          exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by have := List.mem_range.mp hj; omega), rfl⟩)
      let i := idx / 2 ^ k
      let req := mergeRequest (header k (i / 2)) tree
      have pairClear : Clear h
          [(req (ordered i (actual k) (sib k)), req (ordered i (honest k i) (honest k (i ^^^ 1))))] :=
        stepClear.mono (by
          intro p hp
          rw [List.mem_singleton] at hp
          exact hp ▸ List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩)
      obtain ⟨hp, hs⟩ := merge_extract h _ tree i _ _ _ _ pairClear
        (agree_merkle (form k hk' _) he)
      obtain ⟨h0, hall⟩ := ih (by omega) hp
      refine ⟨h0, fun j hj => ?_⟩
      by_cases hjk : j = k
      · subst j; exact hs
      · exact hall j (by omega)
  exact descend height le_rfl root

def topChecks (h : Hash) (sk : Node) (tree : BitVec 64) (idx : Nat)
    (uPath : Fin 4 → Node) (r0 : Node) : List (Query × Query) :=
  pathChecks (fun k => w0BgsTopMerge (3 - k)) tree idx
    (bgsVerifyTopClimbF h tree idx uPath r0)
    (fun k => if hk : k < 4 then uPath ⟨k, hk⟩ else (0#64, 0#64))
    (fun k => bgsTopNodeF h sk tree (4 - k)) 4

/-- The R2a BGS root from a u-path: three Merkle levels, then the raw top merge. -/
def bgsTopRaw (h : Hash) (tree : BitVec 64) (idx : Nat) (uPath : Fin 4 → Node) (r0 : Node) :
    BitVec 256 :=
  h (mergeRequest (w0BgsTopMerge (3 - 3) (idx / 2 ^ 3 / 2)) tree
    (ordered (idx / 2 ^ 3) (bgsVerifyTopClimbF h tree idx uPath r0 3) (uPath ⟨3, by decide⟩)))

theorem bgsVerifyF_top (h : Hash) (d : HMsgDecoded) (uPath : Fin 4 → Node)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig) :
    bgsVerifyF h d uPath bgs6 bgs7 = bgsTopRaw h (BitVec.ofNat 64 d.treeIdx.val) d.uIdx.val uPath
      (chainToMerkle (bgsVerifyRoundsF h d bgs6 bgs7 8)) := by
  unfold bgsTopRaw
  rw [ordered_pair]
  rfl

theorem top_extract (h : Hash) (sk : Node) (tree : BitVec 64) (idx : Nat)
    (uPath : Fin 4 → Node) (r0 : Node) (hi : idx < 16)
    (clear : Clear h (topChecks h sk tree idx uPath r0))
    (root : bgsTopRaw h tree idx uPath r0 = bgsRootF h sk tree) :
    r0 = chainToMerkle (bgsRoundRootF h sk tree 0 idx) ∧ uPath = bgsSignUPathF h sk tree idx := by
  let a := bgsVerifyTopClimbF h tree idx uPath r0
  let s := fun k => if hk : k < 4 then uPath ⟨k, hk⟩ else (0#64, 0#64)
  let c := fun k => bgsTopNodeF h sk tree (4 - k)
  have hi8 : idx / 2 ^ 3 / 2 = 0 := by omega
  have mem : (mergeRequest (w0BgsTopMerge (3 - 3) (idx / 2 ^ 3 / 2)) tree
        (ordered (idx / 2 ^ 3) (a 3) (s 3)),
      mergeRequest (w0BgsTopMerge (3 - 3) (idx / 2 ^ 3 / 2)) tree
        (ordered (idx / 2 ^ 3) (c 3 (idx / 2 ^ 3)) (c 3 ((idx / 2 ^ 3) ^^^ 1)))) ∈
      topChecks h sk tree idx uPath r0 :=
    List.mem_map.mpr ⟨3, List.mem_range.mpr (by decide), rfl⟩
  have honestTop : bgsRootF h sk tree = h (mergeRequest (w0BgsTopMerge (3 - 3) (idx / 2 ^ 3 / 2)) tree
      (ordered (idx / 2 ^ 3) (c 3 (idx / 2 ^ 3)) (c 3 ((idx / 2 ^ 3) ^^^ 1)))) := by
    rw [ordered_nodes (idx / 2 ^ 3) (c 3), hi8]
    rfl
  have forgerTop : bgsTopRaw h tree idx uPath r0 = h (mergeRequest (w0BgsTopMerge (3 - 3)
      (idx / 2 ^ 3 / 2)) tree (ordered (idx / 2 ^ 3) (a 3) (s 3))) := rfl
  obtain ⟨top3, sib3⟩ := merge_extract h _ tree (idx / 2 ^ 3) (a 3) (s 3) (c 3 (idx / 2 ^ 3))
    (c 3 ((idx / 2 ^ 3) ^^^ 1)) (fun p hp => (List.mem_singleton.mp hp) ▸ clear _ mem)
    (agree_of_eq _ (forgerTop.symm.trans (root.trans honestTop)))
  have stA (k : Nat) (hk : k < 3) : a (k + 1) =
      let i := idx / 2 ^ k
      loNode (h (mergeRequest (w0BgsTopMerge (3 - k) (i / 2)) tree (ordered i (a k) (s k)))) := by
    dsimp only [a, s]
    rw [bgsVerifyTopClimbF, dif_pos (by omega : k < 4), dif_pos (by omega : k < 4)]
    rw [ordered_pair]
    rfl
  have stC (k : Nat) (hk : k < 3) : c (k + 1) (idx / 2 ^ (k + 1)) =
      let i := idx / 2 ^ k
      loNode (h (mergeRequest (w0BgsTopMerge (3 - k) (i / 2)) tree
        (ordered i (c k i) (c k (i ^^^ 1))))) := by
    dsimp only
    rw [ordered_nodes (idx / 2 ^ k) (c k)]
    dsimp only [c]
    rw [show 4 - (k + 1) = 3 - k by omega, div_pow_succ]
    let p := idx / 2 ^ k / 2
    have hn : bgsTopNodeF h sk tree (3 - k) p =
        loNode (h (reqBgsTopMerge (3 - k) p tree
          (bgsTopNodeF h sk tree (4 - k) (2 * p))
          (bgsTopNodeF h sk tree (4 - k) (2 * p + 1)))) := by
      rw [bgsTopNodeF]
      · rw [if_pos (show 3 - k < 4 by omega), show 3 - k + 1 = 4 - k by omega]
      · omega
    exact hn
  have form (k : Nat) (hk : k < 3) (pr : Node × Node) :
      outputForm (mergeRequest (w0BgsTopMerge (3 - k) (idx / 2 ^ k / 2)) tree pr) = .merkle := by
    rw [form_top _ _ _ _ (by omega), if_neg (by omega)]
  have clear3 : Clear h (pathChecks (fun k => w0BgsTopMerge (3 - k)) tree idx a s c 3) :=
    clear.mono (by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by have := List.mem_range.mp hk; omega), rfl⟩)
  obtain ⟨hr, hu⟩ := path_extract h (fun k => w0BgsTopMerge (3 - k)) tree idx a s c 3
    form stA stC clear3 top3
  refine ⟨?_, funext fun k => ?_⟩
  · simpa only [a, c, bgsVerifyTopClimbF, Nat.sub_zero, bgsTopNodeF] using hr
  · by_cases k3 : k.val < 3
    · simpa only [s, k.isLt, ↓reduceDIte, c, bgsSignUPathF, show 3 - k.val + 1 = 4 - k.val by omega]
        using hu k.val k3
    · have hk : k = ⟨3, by decide⟩ := Fin.ext (show k.val = 3 by omega)
      subst hk
      exact sib3

def xmssChecks (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64) (idx : Nat)
    (leaf : Node) (auth : Fin (htH l) → Node) : List (Query × Query) :=
  (List.finRange (htH l)).filterMap fun k =>
    let i := idx / 2 ^ k.val
    if i ^^^ 1 < xmssLevelCount (htN l) k.val then
      (xmssClimbOptF h l tree idx leaf auth k.val).map fun x =>
        let canon := xmssNodeF h sk l tree k.val
        let req := mergeRequest (w0XmssNode l.val (k.val + 1) (i / 2)) tree
        (req (ordered i x (auth k)), req (ordered i (canon i) (canon (i ^^^ 1))))
    else none

private theorem xmss_index_lt {n idx : Nat} (valid : idx < n) (k : Nat) :
    idx / 2 ^ k < xmssLevelCount n k := by
  induction k with
  | zero => simpa [xmssLevelCount] using valid
  | succ k ih =>
    rw [div_pow_succ, xmssLevelCount_succ_right]
    omega

theorem htH_lt_16 (l : Fin 4) : htH l < 16 := by fin_cases l <;> decide

/-- Agreement at the top of a layer: the full 256-bit root below the top layer and its raw low
128 bits (the public key) at the top layer. -/
def TopMatch (l : Fin 4) (r r' : BitVec 256) : Prop :=
  if l.val = 3 then rawNode r = rawNode r' else r = r'

theorem TopMatch.of_eq (l : Fin 4) {r r' : BitVec 256} (e : r = r') : TopMatch l r r' := by
  subst e
  unfold TopMatch
  split <;> rfl

theorem agree_top {l : Fin 4} {p : Nat} {tree : BitVec 64} {pr : Node × Node} {r r' : BitVec 256}
    (m : TopMatch l r r') : Agree (mergeRequest (w0XmssNode l.val (htH l) p) tree pr) r r' := by
  have hh := htH_lt_16 l
  unfold TopMatch at m
  split at m
  next e => exact agree_low (by rw [form_xmss _ _ _ _ _ hh, if_pos rfl, if_pos e]) m
  next => exact agree_of_eq _ m

theorem xmss_extract (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64) (idx : Nat)
    (leaf : Node) (auth : Fin (htH l) → Node) (hi : idx < htN l)
    (clear : Clear h (xmssChecks h sk l tree idx leaf auth)) (r : BitVec 256)
    (root : xmssClimbRootF h l tree idx leaf auth = some r)
    (top : TopMatch l r (xmssRootF h sk l tree)) :
    leaf = wotsLeafRootF h sk l tree idx ∧ auth = xmssAuthF h sk l tree idx := by
  let a := xmssClimbOptF h l tree idx leaf auth
  let c := xmssNodeF h sk l tree
  have hH := htH_pos l
  have descend (k : Nat) (hk : k < htH l)
      (eq : a k = some (c k (idx / 2 ^ k))) :
      leaf = wotsLeafRootF h sk l tree idx ∧
        ∀ j : Fin (htH l), j.val < k → auth j = xmssAuthF h sk l tree idx j := by
    induction k with
    | zero =>
      exact ⟨Option.some.inj (by simpa only [a, c, xmssClimbOptF, xmssNodeF, pow_zero,
        Nat.div_one] using eq), fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ k ih =>
      have bound : k < htH l := by omega
      let j : Fin (htH l) := ⟨k, bound⟩
      let i := idx / 2 ^ k
      let cnt := xmssLevelCount (htN l) k
      have inside : i < cnt := xmss_index_lt hi k
      have hc : idx / 2 ^ (k + 1) = i / 2 := div_pow_succ idx k
      have step : a (k + 1) = _ := eq
      rw [hc] at step
      change xmssClimbOptF h l tree idx leaf auth (k + 1) = _ at step
      rw [xmssClimbOptF] at step
      have reqEq (x y : Node) :
          reqXmssNode l.val (k + 1) (i / 2) tree
              (if i % 2 = 0 then x else y) (if i % 2 = 0 then y else x) =
            mergeRequest (w0XmssNode l.val (k + 1) (i / 2)) tree (ordered i x y) := by
        rw [ordered_pair]
        rfl
      change ((a k).bind fun x =>
        if hk' : k < htH l then
          if i ^^^ 1 < cnt then
            some (loNode (h (reqXmssNode l.val (k + 1) (i / 2) tree
              (if i % 2 = 0 then x else auth ⟨k, hk'⟩)
              (if i % 2 = 0 then auth ⟨k, hk'⟩ else x))))
          else if auth ⟨k, hk'⟩ = (0#64, 0#64) then some x else none
        else some x) = _ at step
      rcases ha : a k with _ | x
      · simp [ha] at step
      simp only [ha, Option.bind, dif_pos bound] at step
      rw [reqEq x (auth j)] at step
      have prevAndAuth : x = c k i ∧ auth j = xmssAuthF h sk l tree idx j := by
        have indices := child_indices i
        by_cases sib : i ^^^ 1 < cnt
        · have pair : 2 * (i / 2) + 1 < cnt := by
            rw [← indices.2]
            split <;> assumption
          let req := mergeRequest (w0XmssNode l.val (k + 1) (i / 2)) tree
          have mem : (req (ordered i x (auth j)),
              req (ordered i (c k i) (c k (i ^^^ 1)))) ∈ xmssChecks h sk l tree idx leaf auth := by
            apply List.mem_filterMap.mpr
            refine ⟨j, List.mem_finRange j, ?_⟩
            have read : xmssClimbOptF h l tree idx leaf auth k = some x := ha
            have active : idx / 2 ^ k ^^^ 1 < xmssLevelCount (htN l) k := sib
            simp only [j, if_pos active, read, Option.map_some]
            rfl
          have eqResult : loNode (h (req (ordered i x (auth j)))) =
              loNode (h (req (ordered i (c k i) (c k (i ^^^ 1))))) := by
            have canon : c (k + 1) (i / 2) =
                loNode (h (req (ordered i (c k i) (c k (i ^^^ 1))))) := by
              rw [ordered_nodes]
              have children : 2 * (i / 2) + 1 < xmssLevelCount (htN l) k := pair
              simp only [c, xmssNodeF, if_pos children, req, mergeRequest, reqXmssNode]
            exact (Option.some.inj (by simpa only [sib, if_pos] using step)).trans canon
          have merkle : outputForm (req (ordered i x (auth j))) = .merkle := by
            rw [form_xmss _ _ _ _ _ (by have := htH_lt_16 l; omega), if_neg (by omega)]
          have out := merge_extract h _ tree i x (auth j) (c k i) (c k (i ^^^ 1))
            (fun p hp => (List.mem_singleton.mp hp) ▸ clear _ mem) (agree_merkle merkle eqResult)
          refine ⟨out.1, ?_⟩
          change auth j = if i ^^^ 1 < cnt then c k (i ^^^ 1) else _
          rw [if_pos sib]
          exact out.2
        · have even : i % 2 = 0 := by
            by_contra odd
            exact sib (by rw [sibling_odd (by omega : i % 2 = 1)]; omega)
          have pair : ¬2 * (i / 2) + 1 < cnt := by
            rw [← indices.2, if_pos even]
            exact sib
          have base : 2 * (i / 2) = i := by
            rw [← indices.1, if_pos even]
          have canon : c (k + 1) (i / 2) = c k i := by
            have missing : ¬2 * (i / 2) + 1 < xmssLevelCount (htN l) k := pair
            change xmssNodeF h sk l tree (k + 1) (i / 2) = _
            rw [xmssNodeF, if_neg missing, base]
          simp only [if_neg sib] at step
          split at step
          next hz =>
            refine ⟨(Option.some.inj step).trans canon, ?_⟩
            change auth j = if i ^^^ 1 < cnt then c k (i ^^^ 1) else _
            rwa [if_neg sib]
          next => cases step
      obtain ⟨hx, hAuth⟩ := prevAndAuth
      obtain ⟨atLeaf, lower⟩ := ih (by omega) (ha.trans (congrArg some hx))
      refine ⟨atLeaf, fun u hu => ?_⟩
      by_cases last : u.val = k
      · exact (Fin.ext last : u = j) ▸ hAuth
      · exact lower u (by omega)
  have hk0 : htH l - 1 + 1 = htH l := Nat.sub_add_cancel hH
  have inside : idx / 2 ^ (htH l - 1) < 2 := by
    have := xmss_index_lt hi (htH l - 1)
    rwa [xmssLevelCount_pre_top] at this
  have hi2 : idx / 2 ^ (htH l - 1) / 2 = 0 := Nat.div_eq_of_lt inside
  have active : idx / 2 ^ (htH l - 1) ^^^ 1 < xmssLevelCount (htN l) (htH l - 1) := by
    rw [xmssLevelCount_pre_top]
    rcases (show idx / 2 ^ (htH l - 1) = 0 ∨ idx / 2 ^ (htH l - 1) = 1 by omega) with e | e <;>
      rw [e] <;> decide
  obtain ⟨x, hx, rx⟩ : ∃ x, xmssClimbOptF h l tree idx leaf auth (htH l - 1) = some x ∧
      h (mergeRequest (w0XmssNode l.val (htH l) (idx / 2 ^ (htH l - 1) / 2)) tree
        (ordered (idx / 2 ^ (htH l - 1)) x (auth ⟨htH l - 1, by omega⟩))) = r := by
    unfold xmssClimbRootF at root
    cases hc : xmssClimbOptF h l tree idx leaf auth (htH l - 1) with
    | none => rw [hc] at root; simp at root
    | some x =>
      rw [hc] at root
      refine ⟨x, rfl, ?_⟩
      rw [ordered_pair]
      exact Option.some.inj root
  have mem : (mergeRequest (w0XmssNode l.val (htH l) (idx / 2 ^ (htH l - 1) / 2)) tree
        (ordered (idx / 2 ^ (htH l - 1)) x (auth ⟨htH l - 1, by omega⟩)),
      mergeRequest (w0XmssNode l.val (htH l) (idx / 2 ^ (htH l - 1) / 2)) tree
        (ordered (idx / 2 ^ (htH l - 1)) (c (htH l - 1) (idx / 2 ^ (htH l - 1)))
          (c (htH l - 1) (idx / 2 ^ (htH l - 1) ^^^ 1)))) ∈
      xmssChecks h sk l tree idx leaf auth := by
    apply List.mem_filterMap.mpr
    refine ⟨⟨htH l - 1, by omega⟩, List.mem_finRange _, ?_⟩
    simp only [if_pos active, hx, Option.map_some]
    rw [hk0]
  have honest : xmssRootF h sk l tree =
      h (mergeRequest (w0XmssNode l.val (htH l) (idx / 2 ^ (htH l - 1) / 2)) tree
        (ordered (idx / 2 ^ (htH l - 1)) (c (htH l - 1) (idx / 2 ^ (htH l - 1)))
          (c (htH l - 1) (idx / 2 ^ (htH l - 1) ^^^ 1)))) := by
    rw [ordered_nodes (idx / 2 ^ (htH l - 1)) (c (htH l - 1)), hi2]
    rfl
  have tm : TopMatch l
      (h (mergeRequest (w0XmssNode l.val (htH l) (idx / 2 ^ (htH l - 1) / 2)) tree
        (ordered (idx / 2 ^ (htH l - 1)) x (auth ⟨htH l - 1, by omega⟩))))
      (h (mergeRequest (w0XmssNode l.val (htH l) (idx / 2 ^ (htH l - 1) / 2)) tree
        (ordered (idx / 2 ^ (htH l - 1)) (c (htH l - 1) (idx / 2 ^ (htH l - 1)))
          (c (htH l - 1) (idx / 2 ^ (htH l - 1) ^^^ 1))))) := by
    rw [rx, ← honest]
    exact top
  have out := merge_extract h _ tree (idx / 2 ^ (htH l - 1)) x (auth ⟨htH l - 1, by omega⟩)
    (c (htH l - 1) (idx / 2 ^ (htH l - 1))) (c (htH l - 1) (idx / 2 ^ (htH l - 1) ^^^ 1))
    (fun p hp => (List.mem_singleton.mp hp) ▸ clear _ mem) (agree_top tm)
  obtain ⟨atLeaf, lower⟩ := descend (htH l - 1) (by omega) (hx.trans (congrArg some out.1))
  refine ⟨atLeaf, funext fun j => ?_⟩
  by_cases last : j.val = htH l - 1
  · have hj : j = ⟨htH l - 1, Nat.sub_lt hH Nat.one_pos⟩ := Fin.ext last
    subst hj
    rw [out.2]
    change _ = if idx / 2 ^ (htH l - 1) ^^^ 1 < xmssLevelCount (htN l) (htH l - 1) then
      xmssNodeF h sk l tree (htH l - 1) (idx / 2 ^ (htH l - 1) ^^^ 1) else (0#64, 0#64)
    rw [if_pos active]
  · exact lower j (by omega)

private theorem pairs129_eq {hdr tree : BitVec 64} {p q : Node129 × Node129}
    (eq : mergeRequest129 hdr tree p = mergeRequest129 hdr tree q) : p = q := by
  have words := qBlock1_words eq
  exact Prod.ext (Prod.ext words.2.2.1 (Prod.ext words.2.2.2.1
      (topBit64_injective words.2.2.2.2.2.2.1)))
    (Prod.ext words.2.2.2.2.1 (Prod.ext words.2.2.2.2.2.1
      (topBit64_injective words.2.2.2.2.2.2.2)))

/-- Agreement of a BGS owner merge in its consumed form: Merkle (`chainToMerkle`) at the
round-zero owner root, the full chain node elsewhere. -/
def BgsMergeEq (ri d p : Nat) (x y : Node129) : Prop :=
  if ri % 16 = 0 ∧ d % 8 = 0 ∧ p % 64 = 0 then chainToMerkle x = chainToMerkle y else x = y

theorem BgsMergeEq.of_eq (ri d p : Nat) {x y : Node129} (eq : x = y) :
    BgsMergeEq ri d p x y := by
  subst y
  unfold BgsMergeEq
  split <;> rfl

theorem bgsMerge_collision (h : Hash) (ri ow d p i : Nat) (tree : BitVec 64)
    (a b u v : Node129) (checks : List (Query × Query))
    (clear : Clear h ((mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i a b),
      mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i u v)) :: checks))
    (eq : BgsMergeEq ri d p
      (loNode129 (h (mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i a b))))
      (loNode129 (h (mergeRequest129 (w0BgsMerge ri ow d p) tree (ordered i u v))))) :
    a = u ∧ b = v := by
  apply ordered_injective i
  apply pairs129_eq (hdr := w0BgsMerge ri ow d p) (tree := tree)
  apply clear _ (List.mem_cons_self ..)
  have form := form_bgsMerge ri ow d p tree (ordered i a b)
  by_cases narrow : ri % 16 = 0 ∧ d % 8 = 0 ∧ p % 64 = 0
  · rw [BgsMergeEq, if_pos narrow, chainToMerkle_loNode129, chainToMerkle_loNode129] at eq
    rw [if_pos narrow] at form
    exact agree_merkle form eq
  · rw [BgsMergeEq, if_neg narrow] at eq
    rw [if_neg narrow] at form
    exact agree_chain form eq

private theorem owner_branch (h : Hash) (sk : Node) (tree : BitVec 64)
    (ri ow : Nat) (nr : Nat → Node129) (d i : Nat) (hd : d < bgsDepth ri) :
    bgsOwnerNodeF h sk tree ri ow nr d (i / 2) =
      let raw := bgsOwnerNodeF h sk tree ri ow nr (d + 1)
      let finish := fun j => bgsEdgeChainF h ri ow d j tree (raw j) 0 (bgsCAt ri d)
      loNode129 (h (mergeRequest129 (w0BgsMerge ri ow d (i / 2)) tree
        (ordered i (finish i) (finish (i ^^^ 1))))) := by
  dsimp only
  rw [ordered_nodes i (fun j => bgsEdgeChainF h ri ow d j tree
    (bgsOwnerNodeF h sk tree ri ow nr (d + 1) j) 0 (bgsCAt ri d))]
  rw [bgsOwnerNodeF]
  rw [dif_neg (show d ≠ bgsDepth ri by omega), dif_pos hd]
  rfl

private theorem owner_leaf (h : Hash) (sk : Node) (tree : BitVec 64)
    (ri ow lf : Nat) (nr : Nat → Node129) :
    bgsOwnerNodeF h sk tree ri ow nr (bgsDepth ri) lf =
      loNode129 (h (reqBgsLeaf ri ow lf tree
        (bgsGuardChainF h ri ow lf tree (bgsSkLeafF h sk tree ri ow lf) 0 (bgsCAt ri (bgsDepth ri)))
        (nr lf))) := by
  rw [bgsOwnerNodeF, dif_pos rfl]

private theorem bgsDepth_six (ri : Fin 7) : bgsDepth ri.val = 6 := by
  have ne : ri.val ≠ 7 := Nat.ne_of_lt ri.isLt
  simp only [bgsDepth, if_neg ne]

private theorem bgsCAt_six (ri : Fin 7) (d : Fin 7) : bgsCAt ri.val d.val = bgsC6 d := by
  have ne : ri.val ≠ 7 := Nat.ne_of_lt ri.isLt
  simp only [bgsCAt, if_neg ne, dif_pos d.isLt]

private theorem bgsDepth_five : bgsDepth 7 = 5 := rfl

private theorem bgsCAt_five (d : Fin 6) : bgsCAt 7 d.val = bgsC5 d := by
  unfold bgsCAt
  rw [if_pos (rfl : (7 : Nat) = 7), dif_pos d.isLt]

/-- The merge and both edge chains at one level of a BGS owner tree. -/
def bgsLevelChecks6 (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 7640) (sig : BgsRound6Sig) (cur : Node129) (k : Fin 6) :
    List (Query × Query) :=
  let nr := bgsNextRootsF h sk tree ri
  let d := 5 - k.val
  let c := bgsC6 ⟨d, by omega⟩
  let e := unrankCw6 cw ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsOwnerNodeF h sk tree ri.val ow nr (d + 1)
  let pathReq := chainRequest (w0BgsEdge ri.val ow d i) tree
  let sibReq := chainRequest (w0BgsEdge ri.val ow d sib) tree
  let sibStart := chain h sibReq (raw sib) 0 (c - e)
  let req := mergeRequest129 (w0BgsMerge ri.val ow d (i / 2)) tree
  (req (ordered i (chain h pathReq cur 0 c) (chain h sibReq (sig.edges k) (c - e) e)),
      req (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c))) ::
    (chainChecks h pathReq cur (raw i) 0 c ++
      chainChecks h sibReq (sig.edges k) sibStart (c - e) e)

theorem bgs_level_extract6 (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 7640) (sg : BgsRound6Sig) (leaf : Node129) (k : Fin 6)
    (clear : Clear h (bgsLevelChecks6 h sk tree ri ow lf cw sg
      (bgsVerifyClimbEdge6F h tree ri ow lf (unrankCw6 cw) sg leaf k.val) k))
    (eq : BgsMergeEq ri.val (6 - (k.val + 1)) (lf / 2 ^ (k.val + 1))
      (bgsVerifyClimbEdge6F h tree ri ow lf (unrankCw6 cw) sg leaf (k.val + 1))
      (bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) (6 - (k.val + 1))
        (lf / 2 ^ (k.val + 1)))) :
    bgsVerifyClimbEdge6F h tree ri ow lf (unrankCw6 cw) sg leaf k.val =
      bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) (6 - k.val) (lf / 2 ^ k.val) ∧
    sg.edges k = (bgsSignRound6F h sk tree ri ow lf cw).edges k := by
  let d := 5 - k.val
  let c := bgsC6 ⟨d, by omega⟩
  let e := unrankCw6 cw ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) (d + 1)
  let cur := bgsVerifyClimbEdge6F h tree ri ow lf (unrankCw6 cw) sg leaf k.val
  let pathReq := chainRequest (w0BgsEdge ri.val ow d i) tree
  let sibReq := chainRequest (w0BgsEdge ri.val ow d sib) tree
  let sibStart := chain h sibReq (raw sib) 0 (c - e)
  let hdr := w0BgsMerge ri.val ow d (i / 2)
  have hec : e ≤ c := unrankCw6_bounds _ _
  have hk := k.isLt
  have hc : BgsMergeEq ri.val d (i / 2) (loNode129 (h (mergeRequest129 hdr tree
      (ordered i (chain h pathReq cur 0 c) (chain h sibReq (sg.edges k) (c - e) e)))))
      (loNode129 (h (mergeRequest129 hdr tree
        (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c))))) := by
    have left : bgsVerifyClimbEdge6F h tree ri ow lf (unrankCw6 cw) sg leaf (k.val + 1) =
        loNode129 (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq cur 0 c) (chain h sibReq (sg.edges k) (c - e) e)))) := by
      rw [bgsVerifyClimbEdge6F, dif_pos hk]
      dsimp only
      rw [ordered_pair]
      unfold pathReq sibReq
      rw [edge_chain, edge_chain]
      rfl
    have right : bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) (6 - (k.val + 1))
        (lf / 2 ^ (k.val + 1)) =
        loNode129 (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c)))) := by
      rw [show 6 - (k.val + 1) = d by dsimp [d]; omega, div_pow_succ]
      unfold pathReq sibReq
      rw [edge_chain, edge_chain]
      have depth : d < bgsDepth ri.val := by rw [bgsDepth_six ri]; dsimp [d]; omega
      have branch := owner_branch h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) d i depth
      have cap : bgsCAt ri.val d = c := bgsCAt_six ri ⟨d, by dsimp [d]; omega⟩
      rw [cap] at branch
      exact branch
    rw [left, right, show 6 - (k.val + 1) = d by dsimp [d]; omega, div_pow_succ] at eq
    exact eq
  obtain ⟨pathEq, sibEq⟩ := bgsMerge_collision h ri.val ow d (i / 2) i tree _ _ _ _ _ clear hc
  have tail : Clear h (chainChecks h pathReq cur (raw i) 0 c ++
      chainChecks h sibReq (sg.edges k) sibStart (c - e) e) := clear.mono (fun _ hp => List.mem_cons_of_mem _ hp)
  have pathNode := chain_extract h _ tree cur (raw i) 0 c (edge_form ri.val ow d i tree) tail.append.1 pathEq
  have sibFull : chain h sibReq sibStart (c - e) e = chain h sibReq (raw sib) 0 c := by
    simpa only [sibStart, Nat.zero_add, Nat.sub_add_cancel hec] using
      chain_add h sibReq (raw sib) 0 (c - e) e
  have sibNode := chain_extract h _ tree (sg.edges k) sibStart (c - e) e
    (edge_form ri.val ow d sib tree) tail.append.2
    (sibEq.trans sibFull.symm)
  constructor
  · simpa only [raw, d, show 5 - k.val + 1 = 6 - k.val by omega] using pathNode
  · unfold sibStart sibReq at sibNode
    rw [edge_chain] at sibNode
    simpa only [bgsSignRound6F, d, c, e, raw, sib, i, show 5 - (5 - k.val) = k.val by omega] using sibNode

def bgsRoundChecks6 (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 7640) (sg : BgsRound6Sig) (child : Node129) : List (Query × Query) :=
  let e := unrankCw6 cw ⟨6, by decide⟩
  let req := chainRequest (w0BgsGuard ri.val ow lf) tree
  let start := bgsSkLeafF h sk tree ri.val ow lf
  let honest := chain h req start 0 (11 - e)
  let leaf := reqBgsLeaf ri.val ow lf tree (chain h req sg.guard (11 - e) e) child
  let leaf' := reqBgsLeaf ri.val ow lf tree (chain h req start 0 11)
    (bgsNextRootsF h sk tree ri.val lf)
  (leaf, leaf') :: (chainChecks h req sg.guard honest (11 - e) e ++
    (List.finRange 6).flatMap fun k => bgsLevelChecks6 h sk tree ri ow lf cw sg
      (bgsVerifyClimbEdge6F h tree ri ow lf (unrankCw6 cw) sg (loNode129 (h leaf)) k.val) k)

theorem bgs_round_extract6 (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 7640) (sg : BgsRound6Sig) (child : Node129) (hf : lf < 64)
    (clear : Clear h (bgsRoundChecks6 h sk tree ri ow lf cw sg child))
    (eq : BgsMergeEq ri.val 0 0 (bgsVerifyRound6F h tree ri ow lf cw sg child) (bgsRoundRootF h sk tree ri.val ow)) :
    sg = bgsSignRound6F h sk tree ri ow lf cw ∧ child = bgsNextRootsF h sk tree ri.val lf := by
  let e := unrankCw6 cw ⟨6, by decide⟩
  let req := chainRequest (w0BgsGuard ri.val ow lf) tree
  let start := bgsSkLeafF h sk tree ri.val ow lf
  let honest := chain h req start 0 (11 - e)
  let leaf := reqBgsLeaf ri.val ow lf tree (chain h req sg.guard (11 - e) e) child
  let leaf' := reqBgsLeaf ri.val ow lf tree (chain h req start 0 11) (bgsNextRootsF h sk tree ri.val lf)
  let climb := bgsVerifyClimbEdge6F h tree ri ow lf (unrankCw6 cw) sg (loNode129 (h leaf))
  let raw := bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val)
  have descent : ∀ k ≤ 6, BgsMergeEq ri.val (6 - k) (lf / 2 ^ k) (climb k) (raw (6 - k) (lf / 2 ^ k)) →
      loNode129 (h leaf) = raw 6 lf ∧
        ∀ j : Fin 6, j.val < k → sg.edges j = (bgsSignRound6F h sk tree ri ow lf cw).edges j := by
    intro k
    induction k with
    | zero =>
      intro _ he
      simp only [climb, bgsVerifyClimbEdge6F, BgsMergeEq, Nat.sub_zero, pow_zero, Nat.div_one] at he
      simp only [show 6 % 8 = 6 by decide, show ¬ 6 = 0 by decide, false_and, and_false, if_false] at he
      exact ⟨he, fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ k ih =>
      intro hk he
      let j : Fin 6 := ⟨k, by omega⟩
      have level : Clear h (bgsLevelChecks6 h sk tree ri ow lf cw sg (climb k) j) :=
        clear.mono (by
          intro p hp
          exact List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hp⟩)))
      obtain ⟨prev, sibling⟩ := bgs_level_extract6 h sk tree ri ow lf cw sg
        (loNode129 (h leaf)) j level he
      obtain ⟨h0, ha⟩ := ih (by omega) (BgsMergeEq.of_eq _ _ _ prev)
      refine ⟨h0, fun u hu => ?_⟩
      by_cases hh : u = j
      · subst u; exact sibling
      · exact ha u (by have hn : u.val ≠ k := fun he => hh (Fin.ext he); omega)
  have hf' : lf / 2 ^ 6 = 0 := Nat.div_eq_of_lt hf
  have root : BgsMergeEq ri.val (6 - 6) (lf / 2 ^ 6) (climb 6) (raw (6 - 6) (lf / 2 ^ 6)) := by
    rw [hf', Nat.sub_self]
    rw [bgsRoundRootF_eq] at eq
    unfold climb leaf req
    rw [guard_chain]
    exact eq
  obtain ⟨bottom, edgeEq⟩ := descent 6 le_rfl root
  have leafEq : loNode129 (h leaf) = loNode129 (h leaf') := by
    unfold leaf' req
    rw [guard_chain]
    have dep : bgsDepth ri.val = 6 := bgsDepth_six ri
    have cap : bgsCAt ri.val (bgsDepth ri.val) = 11 := by
      rw [dep]
      exact bgsCAt_six ri ⟨6, by decide⟩
    have canonical := owner_leaf h sk tree ri.val ow lf (bgsNextRootsF h sk tree ri.val)
    rw [cap, dep] at canonical
    exact bottom.trans canonical
  have leafReq : leaf = leaf' := clear _ (List.mem_cons_self ..)
    (agree_chain (form_leaf _ _ _ _ _ _) leafEq)
  have hp := pairs129_eq (p := (_, child)) (q := (_, bgsNextRootsF h sk tree ri.val lf))
    (hdr := w0BgsLeaf ri.val ow lf) (tree := tree) leafReq
  have he : e ≤ 11 := unrankCw6_bounds cw ⟨6, by decide⟩
  have hfull : chain h req honest (11 - e) e = chain h req start 0 11 := by
    simpa only [honest, Nat.zero_add, Nat.sub_add_cancel he] using chain_add h req start 0 (11 - e) e
  have guardClear : Clear h (chainChecks h req sg.guard honest (11 - e) e) :=
    clear.mono (fun _ hm => List.mem_cons_of_mem _ (List.mem_append_left _ hm))
  have hg := chain_extract h _ tree sg.guard honest (11 - e) e (guard_form ri.val ow lf tree) guardClear ((congrArg Prod.fst hp).trans hfull.symm)
  refine ⟨?_, congrArg Prod.snd hp⟩
  cases sg
  congr
  · unfold honest req at hg
    rw [guard_chain] at hg
    exact hg
  · exact funext fun j => edgeEq j j.isLt

/-- The merge and both edge chains at one level of a BGS owner tree. -/
def bgsLevelChecks5 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3150) (sig : BgsRound5Sig) (cur : Node129) (k : Fin 5) :
    List (Query × Query) :=
  let nr := bgsNextRootsF h sk tree 7
  let d := 4 - k.val
  let c := bgsC5 ⟨d, by omega⟩
  let e := unrankCw5 cw ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsOwnerNodeF h sk tree 7 ow nr (d + 1)
  let pathReq := chainRequest (w0BgsEdge 7 ow d i) tree
  let sibReq := chainRequest (w0BgsEdge 7 ow d sib) tree
  let sibStart := chain h sibReq (raw sib) 0 (c - e)
  let req := mergeRequest129 (w0BgsMerge 7 ow d (i / 2)) tree
  (req (ordered i (chain h pathReq cur 0 c) (chain h sibReq (sig.edges k) (c - e) e)),
      req (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c))) ::
    (chainChecks h pathReq cur (raw i) 0 c ++
      chainChecks h sibReq (sig.edges k) sibStart (c - e) e)

theorem bgs_level_extract5 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3150) (sg : BgsRound5Sig) (leaf : Node129) (k : Fin 5)
    (clear : Clear h (bgsLevelChecks5 h sk tree ow lf cw sg
      (bgsVerifyClimbEdge5F h tree ow lf (unrankCw5 cw) sg leaf k.val) k))
    (eq : BgsMergeEq 7 (5 - (k.val + 1)) (lf / 2 ^ (k.val + 1))
      (bgsVerifyClimbEdge5F h tree ow lf (unrankCw5 cw) sg leaf (k.val + 1))
      (bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7) (5 - (k.val + 1))
        (lf / 2 ^ (k.val + 1)))) :
    bgsVerifyClimbEdge5F h tree ow lf (unrankCw5 cw) sg leaf k.val =
      bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7) (5 - k.val) (lf / 2 ^ k.val) ∧
    sg.edges k = (bgsSignRound5F h sk tree ow lf cw).edges k := by
  let d := 4 - k.val
  let c := bgsC5 ⟨d, by omega⟩
  let e := unrankCw5 cw ⟨d, by omega⟩
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7) (d + 1)
  let cur := bgsVerifyClimbEdge5F h tree ow lf (unrankCw5 cw) sg leaf k.val
  let pathReq := chainRequest (w0BgsEdge 7 ow d i) tree
  let sibReq := chainRequest (w0BgsEdge 7 ow d sib) tree
  let sibStart := chain h sibReq (raw sib) 0 (c - e)
  let hdr := w0BgsMerge 7 ow d (i / 2)
  have hec : e ≤ c := unrankCw5_bounds _ _
  have hk := k.isLt
  have hc : BgsMergeEq 7 d (i / 2) (loNode129 (h (mergeRequest129 hdr tree
      (ordered i (chain h pathReq cur 0 c) (chain h sibReq (sg.edges k) (c - e) e)))))
      (loNode129 (h (mergeRequest129 hdr tree
        (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c))))) := by
    have left : bgsVerifyClimbEdge5F h tree ow lf (unrankCw5 cw) sg leaf (k.val + 1) =
        loNode129 (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq cur 0 c) (chain h sibReq (sg.edges k) (c - e) e)))) := by
      rw [bgsVerifyClimbEdge5F, dif_pos hk]
      dsimp only
      rw [ordered_pair]
      unfold pathReq sibReq
      rw [edge_chain, edge_chain]
      rfl
    have right : bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7) (5 - (k.val + 1))
        (lf / 2 ^ (k.val + 1)) =
        loNode129 (h (mergeRequest129 hdr tree
          (ordered i (chain h pathReq (raw i) 0 c) (chain h sibReq (raw sib) 0 c)))) := by
      rw [show 5 - (k.val + 1) = d by dsimp [d]; omega, div_pow_succ]
      unfold pathReq sibReq
      rw [edge_chain, edge_chain]
      have depth : d < bgsDepth 7 := by rw [bgsDepth_five]; dsimp [d]; omega
      have branch := owner_branch h sk tree 7 ow (bgsNextRootsF h sk tree 7) d i depth
      have cap : bgsCAt 7 d = c := bgsCAt_five ⟨d, by dsimp [d]; omega⟩
      rw [cap] at branch
      exact branch
    rw [left, right, show 5 - (k.val + 1) = d by dsimp [d]; omega, div_pow_succ] at eq
    exact eq
  obtain ⟨pathEq, sibEq⟩ := bgsMerge_collision h 7 ow d (i / 2) i tree _ _ _ _ _ clear hc
  have tail : Clear h (chainChecks h pathReq cur (raw i) 0 c ++
      chainChecks h sibReq (sg.edges k) sibStart (c - e) e) := clear.mono (fun _ hp => List.mem_cons_of_mem _ hp)
  have pathNode := chain_extract h _ tree cur (raw i) 0 c (edge_form 7 ow d i tree) tail.append.1 pathEq
  have sibFull : chain h sibReq sibStart (c - e) e = chain h sibReq (raw sib) 0 c := by
    simpa only [sibStart, Nat.zero_add, Nat.sub_add_cancel hec] using
      chain_add h sibReq (raw sib) 0 (c - e) e
  have sibNode := chain_extract h _ tree (sg.edges k) sibStart (c - e) e
    (edge_form 7 ow d sib tree) tail.append.2
    (sibEq.trans sibFull.symm)
  constructor
  · simpa only [raw, d, show 4 - k.val + 1 = 5 - k.val by omega] using pathNode
  · unfold sibStart sibReq at sibNode
    rw [edge_chain] at sibNode
    simpa only [bgsSignRound5F, d, c, e, raw, sib, i, show 4 - (4 - k.val) = k.val by omega] using sibNode

def bgsRoundChecks5 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3150) (sg : BgsRound5Sig) (child : Node129) : List (Query × Query) :=
  let e := unrankCw5 cw ⟨5, by decide⟩
  let req := chainRequest (w0BgsGuard 7 ow lf) tree
  let start := bgsSkLeafF h sk tree 7 ow lf
  let honest := chain h req start 0 (13 - e)
  let leaf := reqBgsLeaf 7 ow lf tree (chain h req sg.guard (13 - e) e) child
  let leaf' := reqBgsLeaf 7 ow lf tree (chain h req start 0 13)
    (bgsNextRootsF h sk tree 7 lf)
  (leaf, leaf') :: (chainChecks h req sg.guard honest (13 - e) e ++
    (List.finRange 5).flatMap fun k => bgsLevelChecks5 h sk tree ow lf cw sg
      (bgsVerifyClimbEdge5F h tree ow lf (unrankCw5 cw) sg (loNode129 (h leaf)) k.val) k)

theorem bgs_round_extract5 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3150) (sg : BgsRound5Sig) (child : Node129) (hf : lf < 32)
    (clear : Clear h (bgsRoundChecks5 h sk tree ow lf cw sg child))
    (eq : BgsMergeEq 7 0 0 (bgsVerifyRound5F h tree ow lf cw sg child) (bgsRoundRootF h sk tree 7 ow)) :
    sg = bgsSignRound5F h sk tree ow lf cw ∧ child = bgsNextRootsF h sk tree 7 lf := by
  let e := unrankCw5 cw ⟨5, by decide⟩
  let req := chainRequest (w0BgsGuard 7 ow lf) tree
  let start := bgsSkLeafF h sk tree 7 ow lf
  let honest := chain h req start 0 (13 - e)
  let leaf := reqBgsLeaf 7 ow lf tree (chain h req sg.guard (13 - e) e) child
  let leaf' := reqBgsLeaf 7 ow lf tree (chain h req start 0 13) (bgsNextRootsF h sk tree 7 lf)
  let climb := bgsVerifyClimbEdge5F h tree ow lf (unrankCw5 cw) sg (loNode129 (h leaf))
  let raw := bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7)
  have descent : ∀ k ≤ 5, BgsMergeEq 7 (5 - k) (lf / 2 ^ k) (climb k) (raw (5 - k) (lf / 2 ^ k)) →
      loNode129 (h leaf) = raw 5 lf ∧
        ∀ j : Fin 5, j.val < k → sg.edges j = (bgsSignRound5F h sk tree ow lf cw).edges j := by
    intro k
    induction k with
    | zero =>
      intro _ he
      simp only [climb, bgsVerifyClimbEdge5F, BgsMergeEq, Nat.sub_zero, pow_zero, Nat.div_one] at he
      simp only [show 5 % 8 = 5 by decide, show ¬ 5 = 0 by decide, false_and, and_false, if_false] at he
      exact ⟨he, fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ k ih =>
      intro hk he
      let j : Fin 5 := ⟨k, by omega⟩
      have level : Clear h (bgsLevelChecks5 h sk tree ow lf cw sg (climb k) j) :=
        clear.mono (by
          intro p hp
          exact List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hp⟩)))
      obtain ⟨prev, sibling⟩ := bgs_level_extract5 h sk tree ow lf cw sg
        (loNode129 (h leaf)) j level he
      obtain ⟨h0, ha⟩ := ih (by omega) (BgsMergeEq.of_eq _ _ _ prev)
      refine ⟨h0, fun u hu => ?_⟩
      by_cases hh : u = j
      · subst u; exact sibling
      · exact ha u (by have hn : u.val ≠ k := fun he => hh (Fin.ext he); omega)
  have hf' : lf / 2 ^ 5 = 0 := Nat.div_eq_of_lt hf
  have root : BgsMergeEq 7 (5 - 5) (lf / 2 ^ 5) (climb 5) (raw (5 - 5) (lf / 2 ^ 5)) := by
    rw [hf', Nat.sub_self]
    rw [bgsRoundRootF_eq] at eq
    unfold climb leaf req
    rw [guard_chain]
    exact eq
  obtain ⟨bottom, edgeEq⟩ := descent 5 le_rfl root
  have leafEq : loNode129 (h leaf) = loNode129 (h leaf') := by
    unfold leaf' req
    rw [guard_chain]
    have dep : bgsDepth 7 = 5 := bgsDepth_five
    have cap : bgsCAt 7 (bgsDepth 7) = 13 := by
      rw [dep]
      exact bgsCAt_five ⟨5, by decide⟩
    have canonical := owner_leaf h sk tree 7 ow lf (bgsNextRootsF h sk tree 7)
    rw [cap, dep] at canonical
    exact bottom.trans canonical
  have leafReq : leaf = leaf' := clear _ (List.mem_cons_self ..)
    (agree_chain (form_leaf _ _ _ _ _ _) leafEq)
  have hp := pairs129_eq (p := (_, child)) (q := (_, bgsNextRootsF h sk tree 7 lf))
    (hdr := w0BgsLeaf 7 ow lf) (tree := tree) leafReq
  have he : e ≤ 13 := unrankCw5_bounds cw ⟨5, by decide⟩
  have hfull : chain h req honest (13 - e) e = chain h req start 0 13 := by
    simpa only [honest, Nat.zero_add, Nat.sub_add_cancel he] using chain_add h req start 0 (13 - e) e
  have guardClear : Clear h (chainChecks h req sg.guard honest (13 - e) e) :=
    clear.mono (fun _ hm => List.mem_cons_of_mem _ (List.mem_append_left _ hm))
  have hg := chain_extract h _ tree sg.guard honest (13 - e) e (guard_form 7 ow lf tree) guardClear ((congrArg Prod.fst hp).trans hfull.symm)
  refine ⟨?_, congrArg Prod.snd hp⟩
  cases sg
  congr
  · unfold honest req at hg
    rw [guard_chain] at hg
    exact hg
  · exact funext fun j => edgeEq j j.isLt

def bgsTree (d : HMsgDecoded) : BitVec 64 := BitVec.ofNat 64 d.treeIdx.val

def roundOwner (d : HMsgDecoded) (ri : Fin 7) : Nat :=
  if h : ri.val = 0 then d.uIdx.val else (d.leaves6 ⟨ri.val - 1, by omega⟩).val

def honestRound6 (h : Hash) (sk : Node) (d : HMsgDecoded) (ri : Fin 7) : BgsRound6Sig :=
  bgsSignRound6F h sk (bgsTree d) ri (roundOwner d ri) (d.leaves6 ri).val (d.cws6 ri)

def honestRound5 (h : Hash) (sk : Node) (d : HMsgDecoded) : BgsRound5Sig :=
  bgsSignRound5F h sk (bgsTree d) (d.leaves6 6).val d.leaf7.val d.cw7

def bgsChecks (h : Hash) (sk : Node) (d : HMsgDecoded) (uPath : Fin 4 → Node)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig) : List (Query × Query) :=
  let v := bgsVerifyRoundsF h d bgs6 bgs7
  topChecks h sk (bgsTree d) d.uIdx.val uPath (chainToMerkle (v 8)) ++
    (bgsRoundChecks5 h sk (bgsTree d) (d.leaves6 6).val d.leaf7.val d.cw7 bgs7 (v 0) ++
      (List.finRange 7).flatMap fun ri =>
        bgsRoundChecks6 h sk (bgsTree d) ri (roundOwner d ri) (d.leaves6 ri).val (d.cws6 ri)
          (bgs6 ri) (v (7 - ri.val)))

private theorem bgs_rounds_step6 (h : Hash) (d : HMsgDecoded) (bgs6 : Fin 7 → BgsRound6Sig)
    (bgs7 : BgsRound5Sig) (k : Nat) (positive : 0 < k) (hk : k < 8) :
    bgsVerifyRoundsF h d bgs6 bgs7 (k + 1) =
      let ri : Fin 7 := ⟨7 - k, by omega⟩
      bgsVerifyRound6F h (bgsTree d) ri (roundOwner d ri) (d.leaves6 ri).val (d.cws6 ri)
        (bgs6 ri) (bgsVerifyRoundsF h d bgs6 bgs7 k) := by
  rw [bgsVerifyRoundsF, dif_neg (Nat.ne_of_gt positive), dif_pos hk]
  rfl

theorem bgs_extract (h : Hash) (sk : Node) (d : HMsgDecoded) (uPath : Fin 4 → Node)
    (bgs6 : Fin 7 → BgsRound6Sig) (bgs7 : BgsRound5Sig)
    (clear : Clear h (bgsChecks h sk d uPath bgs6 bgs7))
    (eq : bgsVerifyF h d uPath bgs6 bgs7 = bgsRootF h sk (bgsTree d)) :
    uPath = bgsSignUPathF h sk (bgsTree d) d.uIdx.val ∧
      bgs6 = honestRound6 h sk d ∧ bgs7 = honestRound5 h sk d := by
  let tree := bgsTree d
  let v := bgsVerifyRoundsF h d bgs6 bgs7
  obtain ⟨first, hu⟩ := top_extract h sk tree d.uIdx.val uPath (chainToMerkle (v 8))
    d.uIdx.isLt clear.append.1 ((bgsVerifyF_top h d uPath bgs6 bgs7).symm.trans eq)
  have descend (k : Nat) (hk : k < 8) :
      BgsMergeEq (7 - k) 0 0 (v (k + 1)) (bgsRoundRootF h sk tree (7 - k)
        (if hp : 0 < k then roundOwner d ⟨7 - k, by omega⟩ else (d.leaves6 6).val)) →
      (∀ j : Fin 7, 7 - k ≤ j.val → bgs6 j = honestRound6 h sk d j) ∧
        bgs7 = honestRound5 h sk d := by
    induction k with
    | zero =>
      intro he
      have root : BgsMergeEq 7 0 0 (bgsVerifyRound5F h tree (d.leaves6 6).val
          d.leaf7.val d.cw7 bgs7 (v 0)) (bgsRoundRootF h sk tree 7 (d.leaves6 6).val) := he
      exact ⟨fun j hj => (Nat.not_le_of_lt j.isLt hj).elim,
        (bgs_round_extract5 h sk tree (d.leaves6 6).val d.leaf7.val d.cw7 bgs7 (v 0)
          d.leaf7.isLt clear.append.2.append.1 root).1⟩
    | succ k ih =>
      intro he
      let i : Fin 7 := ⟨7 - (k + 1), by omega⟩
      have back : 7 - i.val = k + 1 := by dsimp [i]; omega
      have cs : Clear h (bgsRoundChecks6 h sk tree i (roundOwner d i)
          (d.leaves6 i).val (d.cws6 i) (bgs6 i) (v (k + 1))) :=
        clear.append.2.append.2.mono (by
          intro p hp
          exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by rw [back]; exact hp⟩)
      change BgsMergeEq i.val 0 0 (bgsVerifyRoundsF h d bgs6 bgs7 (k + 1 + 1)) _ at he
      rw [bgs_rounds_step6 h d bgs6 bgs7 _ (by omega) hk, dif_pos (by omega : 0 < k + 1)] at he
      obtain ⟨sg, child⟩ := bgs_round_extract6 h sk tree i (roundOwner d i)
        (d.leaves6 i).val (d.cws6 i) (bgs6 i) (v (k + 1)) (d.leaves6 i).isLt cs he
      have next : i.val + 1 = 7 - k := by dsimp [i]; omega
      have owner :
          (if hp : 0 < k then roundOwner d ⟨7 - k, by omega⟩ else (d.leaves6 6).val) =
            (d.leaves6 i).val := by
        by_cases hp : 0 < k
        · rw [dif_pos hp, roundOwner, dif_neg (by dsimp only; omega)]
          rfl
        · have hz : k = 0 := by omega
          subst k
          rfl
      rw [bgsNextRootsF, if_pos i.isLt, next, ← owner] at child
      obtain ⟨rest, last⟩ := ih (by omega) (BgsMergeEq.of_eq _ _ _ child)
      refine ⟨fun j hj => ?_, last⟩
      by_cases same : j = i
      · exact same ▸ sg
      · apply rest
        have different : j.val ≠ i.val := fun e => same (Fin.ext e)
        dsimp only [i] at different
        omega
  have root : chainToMerkle (v (7 + 1)) =
      chainToMerkle (bgsRoundRootF h sk tree (7 - 7)
        (if hp : 0 < 7 then roundOwner d ⟨7 - 7, by decide⟩ else (d.leaves6 6).val)) := first
  obtain ⟨all, last⟩ := descend 7 (by decide) root
  exact ⟨hu, funext fun j => all j (Nat.zero_le _), last⟩

def wotsDigestNode (h : Hash) (l : Fin 4) (lf ctr : Nat) (tree : BitVec 64) (child : BitVec 256) :
    Node :=
  loNode (h (reqWotsDigest l.val lf ctr tree child))

def chainNode (h : Hash) (sk : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (c : Fin (htL l)) (step : Nat) : Node129 :=
  wotsChainF h l lf c.val tree (wotsSkF h sk l tree lf c.val) 0 step

def wotsEnds (h : Hash) (l : Fin 4) (lf : Nat) (tree : BitVec 64)
    (s : HtLayerSig l) (dig : Node) (c : Fin (htL l)) : Node129 :=
  let step := extractDigitC l dig.1 dig.2 c
  wotsChainF h l lf c.val tree (s.wots c) step (htW l - 1 - step)

def htLayerChecks (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (child : BitVec 256) : List (Query × Query) :=
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree child
  let comp := reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree
  let read := comp (wotsEnds h l lf tree s dig)
  let canon := comp (fun c => chainNode h sk l lf tree c (htW l - 1))
  (read, canon) :: (xmssChecks h sk l tree lf (loNode (h read)) (splicedAuth l s dig) ++
    (List.finRange (htL l)).flatMap fun c =>
      let step := extractDigitC l dig.1 dig.2 c
      chainChecks h (chainRequest (w0WotsStep l.val lf c.val) tree) (s.wots c)
        (chainNode h sk l lf tree c step) step (htW l - 1 - step))

theorem wots_chain_fields (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (child : BitVec 256) (within : t < HT_TOTAL_TREES)
    (clear : Clear h (htLayerChecks h sk t l s child)) (r : BitVec 256)
    (ok : v3VerifyHtLayerF h t l s child = some r)
    (top : TopMatch l r (xmssRootF h sk l (htTreeAddr t l))) :
    let lf := htLeafIdx t l
    let tree := htTreeAddr t l
    let dig := wotsDigestNode h l lf s.ctr.toNat tree child
    wotsValidC l dig.1 dig.2 = true ∧ splicedAuth l s dig = xmssAuthF h sk l tree lf ∧
      ∀ c, s.wots c = chainNode h sk l lf tree c (extractDigitC l dig.1 dig.2 c) := by
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree child
  let comp := reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree
  let read := comp (wotsEnds h l lf tree s dig)
  let canonEnds := fun c => chainNode h sk l lf tree c (htW l - 1)
  have he : v3VerifyHtLayerF h t l s child =
      if wotsValidC l dig.1 dig.2 then
        xmssClimbRootF h l tree lf (loNode (h read)) (splicedAuth l s dig)
      else none := by
    unfold v3VerifyHtLayerF
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    change (if !wotsValidC l dig.1 dig.2 then none
      else xmssClimbRootF h l tree lf (loNode (h read)) (splicedAuth l s dig)) = _
    cases wotsValidC l dig.1 dig.2 <;> rfl
  rw [he] at ok
  split at ok
  next accept =>
    have hc : lf < htN l := htLeafIdx_lt_htN ⟨t, within⟩ l
    have ta : Clear h (xmssChecks h sk l tree lf (loNode (h read)) (splicedAuth l s dig)) :=
      (Clear.cons clear).2.append.1
    obtain ⟨hl, ha⟩ := xmss_extract h sk l tree lf _ _ hc ta r ok top
    have leafEq : loNode (h read) = loNode (h (comp canonEnds)) := hl
    have ends := wotsCompress_payload_injective _ _ _ _ _ ((Clear.cons clear).1
      (agree_merkle (form_compress l lf tree _) leafEq))
    refine ⟨accept, ha, fun c => ?_⟩
    let d := extractDigitC l dig.1 dig.2 c
    let req := chainRequest (w0WotsStep l.val lf c.val) tree
    let x := chainNode h sk l lf tree c d
    let n := htW l - 1 - d
    have hd : d ≤ htW l - 1 := by have := extractDigitC_lt l dig.1 dig.2 accept c; omega
    have ep : chain h req x d n = canonEnds c := by
      unfold req
      rw [wots_chain]
      unfold x canonEnds chainNode
      simpa only [Nat.zero_add, n, Nat.add_sub_cancel' hd] using
        wotsChainF_add h l lf c.val tree (wotsSkF h sk l tree lf c.val) 0 d n
    have eq : chain h req (s.wots c) d n = canonEnds c := by
      unfold req
      rw [wots_chain]
      exact congrFun ends c
    have cb : Clear h (chainChecks h req (s.wots c) x d n) :=
      (Clear.cons clear).2.append.2.mono
        (fun p hp => List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hp⟩)
    exact chain_extract h _ tree (s.wots c) x d n (step_form l.val lf c.val tree) cb (eq.trans ep.symm)
  next =>
    cases ok

private theorem wots_digest_input {l : Fin 4} {lf a b : Nat} {tree : BitVec 64} {x y : BitVec 256}
    (h : reqWotsDigest l.val lf a tree x = reqWotsDigest l.val lf b tree y)
    (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) : a = b ∧ x = y := by
  have hw := qBlock1_words h
  have header := congrArg BitVec.toNat hw.1
  let base := 36 + 2 ^ 8 * (l.val % 16) + 2 ^ 12 * (lf % 4096)
  have hs : base < 2 ^ 24 := by
    have hl := Nat.mod_lt l.val (by decide : 0 < 16)
    have hf := Nat.mod_lt lf (by decide : 0 < 4096)
    dsimp [base]
    omega
  have bound (z : Nat) (hz : z < 2 ^ 24) : base + 2 ^ 24 * z < 2 ^ 64 := by
    have hsmall : base + 2 ^ 24 * z < 2 ^ 48 := by omega
    exact hsmall.trans (Nat.pow_lt_pow_right (by decide) (by decide))
  change (BitVec.ofNat 64 (base + 2 ^ 24 * (a % 2 ^ 24))).toNat =
    (BitVec.ofNat 64 (base + 2 ^ 24 * (b % 2 ^ 24))).toNat at header
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (bound a ha), Nat.mod_eq_of_lt (bound b hb)] at header
  exact ⟨by omega, message_eq_of_words hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2.1⟩

/-- At every spent WOTS coordinate, an exposed label must come from an honest grind
    whose chain starts no later than the submitted chain. The honest grind targets the
    carried bits of the honest level-0 sibling. -/
def WotsExposed (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : BitVec 256) : Prop :=
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
  ∀ c, extractDigitC l dig.1 dig.2 c < htW l - 1 →
    ∃ ctr, findWotsCtrF h l lf tree canonical (htTargetF h sk l tree lf) = some ctr ∧
      let g := wotsDigestNode h l lf ctr tree canonical
      extractDigitC l g.1 g.2 c ≤ extractDigitC l dig.1 dig.2 c

def WotsDigestBinding (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : BitVec 256) : Prop :=
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  ∀ ctr, findWotsCtrF h l lf tree canonical (htTargetF h sk l tree lf) = some ctr →
    wotsDigestNode h l lf s.ctr.toNat tree claim = wotsDigestNode h l lf ctr tree canonical →
    reqWotsDigest l.val lf s.ctr.toNat tree claim = reqWotsDigest l.val lf ctr tree canonical

theorem ht_layer_extract (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : BitVec 256) (within : t < HT_TOTAL_TREES)
    (cleared : carryTarget l (s.auth (authZero l)) = 0) (r : BitVec 256)
    (ok : v3VerifyHtLayerF h t l s claim = some r)
    (top : TopMatch l r (xmssRootF h sk l (htTreeAddr t l)))
    (clear : Clear h (htLayerChecks h sk t l s claim))
    (exposed : WotsExposed h sk t l s claim canonical)
    (binding : WotsDigestBinding h sk t l s claim canonical) :
    claim = canonical ∧
      v3SignHtLayerF h sk t l canonical = some (s, xmssRootF h sk l (htTreeAddr t l)) := by
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
  let A := xmssAuthF h sk l tree lf
  let target := carryTarget l (A (authZero l))
  obtain ⟨valid, auth, chains⟩ := wots_chain_fields h sk t l s claim within clear r ok top
  have splice0 : carrySplice l (s.auth (authZero l)) (payloadC l dig.1 dig.2) = A (authZero l) := by
    have h0 := congrFun auth (authZero l)
    simpa only [splicedAuth, Function.update_self] using h0
  have hpay : payloadC l dig.1 dig.2 = target := by
    have h1 := congrArg (carryTarget l) splice0
    rw [carryTarget_carrySplice] at h1
    have hlt : payloadC l dig.1 dig.2 < 2 ^ htP l := by
      simp only [wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at valid
      exact valid.1.1.2
    rw [Nat.mod_eq_of_lt hlt] at h1
    exact h1
  have acceptDig : wotsAcceptC l dig.1 dig.2 target = true := by
    simp only [wotsAcceptC, hpay, decide_true, Bool.and_true]
    exact valid
  obtain ⟨c, hc⟩ := wots_pos_chainC l dig valid
  obtain ⟨ctr, found, _⟩ := exposed c hc
  let honest := wotsDigestNode h l lf ctr tree canonical
  have fo := findCtrAux_some _ _ _ _ found
  have accepted : wotsAcceptC l honest.1 honest.2 target = true := fo.2.2.1
  have hvalid : wotsValidC l honest.1 honest.2 = true := by
    simp only [wotsAcceptC, Bool.and_eq_true] at accepted; exact accepted.1
  have hle (j : Fin (htL l)) :
      extractDigitC l honest.1 honest.2 j ≤ extractDigitC l dig.1 dig.2 j := by
    by_cases hj : extractDigitC l dig.1 dig.2 j < htW l - 1
    · obtain ⟨ctr', found', h⟩ := exposed j hj
      rw [found, Option.some.injEq] at found'
      subst ctr'
      exact h
    · have := extractDigitC_lt l honest.1 honest.2 hvalid j
      omega
  have hw : honest = dig := wots_incomparableC l target (p := honest) (q := dig) accepted acceptDig hle
  have hctr : ctr < 2 ^ 24 := Nat.lt_of_lt_of_le fo.2.1 (by fin_cases l <;> decide : 0 + (htGm l + 1) ≤ 2 ^ 24)
  have shr : 2 ^ htCtrBits l ≤ 2 ^ 24 := by fin_cases l <;> decide
  have ⟨hc', hclaim⟩ := wots_digest_input (binding ctr found hw.symm)
    (s.ctr.isLt.trans_le shr) hctr
  refine ⟨hclaim, ?_⟩
  have hauth : Function.update A (authZero l) (carryClear l (A (authZero l))) = s.auth := by
    funext k
    by_cases hk : k = authZero l
    · subst hk
      rw [Function.update_self, ← splice0, carryClear_carrySplice l _ cleared]
    · rw [Function.update_of_ne hk]
      have hk' := congrFun auth k
      simp only [splicedAuth, Function.update_of_ne hk] at hk'
      exact hk'.symm
  have hctrEq : BitVec.ofNat (htCtrBits l) ctr = s.ctr := by
    rw [← hc']
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.ctr.isLt]
  have hwots : (fun j => chainNode h sk l lf tree j (extractDigitC l honest.1 honest.2 j)) =
      s.wots := by
    rw [hw]
    exact funext fun j => (chains j).symm
  unfold v3SignHtLayerF
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  change (findWotsCtrF h l lf tree canonical target >>= _) = _
  have found' : findWotsCtrF h l lf tree canonical target = some ctr := found
  rw [found']
  change some ((⟨fun j => chainNode h sk l lf tree j (extractDigitC l honest.1 honest.2 j),
    Function.update A (authZero l) (carryClear l (A (authZero l))),
    BitVec.ofNat (htCtrBits l) ctr⟩ : HtLayerSig l), xmssRootF h sk l tree) =
    some (s, xmssRootF h sk l tree)
  rw [hwots, hauth, hctrEq]

def decipher (h : Hash) (msg : Message) (sig : Sig) : HMsgDecoded :=
  decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand msg))

def htRoot (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4) : BitVec 256 :=
  xmssRootF h sk l (htTreeAddr d.treeIdx.val l)

def htInput (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4) : BitVec 256 :=
  if hl : l.val = 0 then bgsRootF h sk (bgsTree d)
  else htRoot h sk d ⟨l.val - 1, by omega⟩

def VerifyPath (h : Hash) (sk : SecretKey) (d : HMsgDecoded) (s : Sig) (r0 r1 r2 : BitVec 256) :
    Prop :=
  let t := d.treeIdx.val
  let rb := bgsVerifyF h d s.uPath s.bgs6 s.bgs7
  v3VerifyHtLayerF h t 0 (s.ht 0) rb = some r0 ∧
  v3VerifyHtLayerF h t 1 (s.ht 1) r0 = some r1 ∧
  v3VerifyHtLayerF h t 2 (s.ht 2) r1 = some r2 ∧
  ∃ r3, v3VerifyHtLayerF h t 3 (s.ht 3) r2 = some r3 ∧ rawNode r3 = unpackNode16 (v3KeygenF h sk)

theorem verification_path (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accepted : v3VerifyStructF h msg (v3KeygenF h sk) s = true) :
    hmsgAccept (h (reqHMsg s.ctrFts.toNat s.rand msg)) = true ∧
      ∃ r0 r1 r2, VerifyPath h sk (decipher h msg s) s r0 r1 r2 := by
  let ans := h (reqHMsg s.ctrFts.toNat s.rand msg)
  let d := decipher h msg s
  let rb := bgsVerifyF h d s.uPath s.bgs6 s.bgs7
  have ha : hmsgAccept ans = true := by
    by_contra hn
    have hn' : hmsgAccept ans = false := Bool.eq_false_of_not_eq_true hn
    unfold v3VerifyStructF at accepted
    change (if !hmsgAccept ans then false else _) = true at accepted
    rw [hn'] at accepted
    cases accepted
  refine ⟨ha, ?_⟩
  unfold v3VerifyStructF at accepted
  change (if !hmsgAccept ans then false else _) = true at accepted
  rw [ha] at accepted
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
  change (match v3VerifyHtLayerF h d.treeIdx.val 0 (s.ht 0) rb with
    | none => false
    | some a =>
      match v3VerifyHtLayerF h d.treeIdx.val 1 (s.ht 1) a with
      | none => false
      | some b =>
        match v3VerifyHtLayerF h d.treeIdx.val 2 (s.ht 2) b with
        | none => false
        | some c =>
          match v3VerifyHtLayerF h d.treeIdx.val 3 (s.ht 3) c with
          | none => false
          | some e => decide (rawNode e = unpackNode16 (v3KeygenF h sk))) = true at accepted
  split at accepted
  · cases accepted
  next r0 h0 =>
    split at accepted
    · cases accepted
    next r1 h1 =>
      split at accepted
      · cases accepted
      next r2 h2 =>
        split at accepted
        · cases accepted
        next r3 h3 =>
          exact ⟨r0, r1, r2, h0, h1, h2, r3, h3, of_decide_eq_true accepted⟩

structure LayerAudit (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4)
    (s : HtLayerSig l) (claim : BitVec 256) : Prop where
  clear : Clear h (htLayerChecks h sk d.treeIdx.val l s claim)
  exposed : WotsExposed h sk d.treeIdx.val l s claim (htInput h sk d l)
  binding : WotsDigestBinding h sk d.treeIdx.val l s claim (htInput h sk d l)

structure VerificationAudit (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig) : Prop where
  bgs : Clear h (bgsChecks h (skSeedOf sk) (decipher h msg s) s.uPath s.bgs6 s.bgs7)
  layers : let d := decipher h msg s
    ∀ a b c, VerifyPath h sk d s a b c →
      LayerAudit h (skSeedOf sk) d 0 (s.ht 0) (bgsVerifyF h d s.uPath s.bgs6 s.bgs7) ∧
      LayerAudit h (skSeedOf sk) d 1 (s.ht 1) a ∧
      LayerAudit h (skSeedOf sk) d 2 (s.ht 2) b ∧
      LayerAudit h (skSeedOf sk) d 3 (s.ht 3) c

theorem ht_top_tree (d : HMsgDecoded) : htTreeAddr d.treeIdx.val (3 : Fin 4) = 0#64 := by
  have h : d.treeIdx.val / 2 ^ 37 = 0 := Nat.div_eq_of_lt
    (d.treeIdx.isLt.trans_le (by decide : HT_TOTAL_TREES ≤ 2 ^ 37))
  change BitVec.ofNat 64 (d.treeIdx.val / 2 ^ 37) = 0#64
  rw [h]

theorem accepted_fields (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : v3VerifyStructF h msg (v3KeygenF h sk) s = true)
    (cleared : CarryCleared s)
    (audit : VerificationAudit h sk msg s) :
    let d := decipher h msg s
    s.uPath = bgsSignUPathF h (skSeedOf sk) (bgsTree d) d.uIdx.val ∧
    s.bgs6 = honestRound6 h (skSeedOf sk) d ∧
    s.bgs7 = honestRound5 h (skSeedOf sk) d ∧
    ∀ l, v3SignHtLayerF h (skSeedOf sk) d.treeIdx.val l (htInput h (skSeedOf sk) d l) =
      some (s.ht l, htRoot h (skSeedOf sk) d l) := by
  let d := decipher h msg s
  let ss := skSeedOf sk
  let b := bgsVerifyF h d s.uPath s.bgs6 s.bgs7
  let root := htRoot h ss d
  let input := htInput h ss d
  obtain ⟨_, a, x, c, path⟩ := verification_path h sk msg s accept
  obtain ⟨a0, a1, a2, a3⟩ := audit.layers a x c path
  obtain ⟨ha, hx, hc, r3, top, pk⟩ := path
  have htop : TopMatch 3 r3 (root 3) := by
    show rawNode r3 = rawNode (root 3)
    rw [pk]
    unfold v3KeygenF root htRoot
    rw [unpackNode16_packNode16, ht_top_tree]
    rfl
  have pull (l : Fin 4) (q : BitVec 256) (prec : LayerAudit h ss d l (s.ht l) q) (r : BitVec 256)
      (step : v3VerifyHtLayerF h d.treeIdx.val l (s.ht l) q = some r) (m : TopMatch l r (root l)) :
      q = input l ∧ v3SignHtLayerF h ss d.treeIdx.val l (input l) = some (s.ht l, root l) :=
    ht_layer_extract h ss d.treeIdx.val l (s.ht l) q (input l) d.treeIdx.isLt (cleared l) r step m
      prec.clear prec.exposed prec.binding
  obtain ⟨ec, s3⟩ := pull 3 c a3 r3 top htop
  change c = root 2 at ec
  rw [ec] at hc
  obtain ⟨ex, s2⟩ := pull 2 x a2 (root 2) hc (TopMatch.of_eq _ rfl)
  change x = root 1 at ex
  rw [ex] at hx
  obtain ⟨ea, s1⟩ := pull 1 a a1 (root 1) hx (TopMatch.of_eq _ rfl)
  change a = root 0 at ea
  rw [ea] at ha
  obtain ⟨eb, s0⟩ := pull 0 b a0 (root 0) ha (TopMatch.of_eq _ rfl)
  obtain ⟨u, rounds6, round7⟩ := bgs_extract h ss d s.uPath s.bgs6 s.bgs7 audit.bgs eb
  refine ⟨u, rounds6, round7, fun l => ?_⟩
  fin_cases l
  · exact s0
  · exact s1
  · exact s2
  · exact s3

theorem signing_of_extracted_fields (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accept : v3VerifyStructF h msg (v3KeygenF h sk) s = true)
    (cleared : CarryCleared s)
    (audit : VerificationAudit h sk msg s)
    (pos : Nat)
    (rand : s.rand = foldSalt (saltNode (h (reqPrfMsg (skPrfOf sk) msg))) pos)
    (field : s.ctrFts.toNat = saltCtr (h (reqPrfMsg (skPrfOf sk) msg)))
    (counter : findFtsCtrF h (saltNode (h (reqPrfMsg (skPrfOf sk) msg)))
      (saltCtr (h (reqPrfMsg (skPrfOf sk) msg))) msg = some pos) :
    v3SignStructF h sk msg = some s := by
  let d := decipher h msg s
  let ss := skSeedOf sk
  let root := htRoot h ss d
  let input := htInput h ss d
  obtain ⟨u, rounds6, round7, layers⟩ := accepted_fields h sk msg s accept cleared audit
  unfold v3SignStructF
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  rw [counter]
  dsimp only
  rw [← rand, ← field]
  change ((v3SignHtLayerF h ss d.treeIdx.val 0 (input 0)).bind fun
    | (l0, r0) => (v3SignHtLayerF h ss d.treeIdx.val 1 r0).bind fun
      | (l1, r1) => (v3SignHtLayerF h ss d.treeIdx.val 2 r1).bind fun
        | (l2, r2) => (v3SignHtLayerF h ss d.treeIdx.val 3 r2).bind fun
          | (l3, _) => some ({
              rand := s.rand
              uPath := bgsSignUPathF h ss (bgsTree d) d.uIdx.val
              bgs6 := honestRound6 h ss d
              bgs7 := honestRound5 h ss d
              ht := fun l => match l with
                | ⟨0, _⟩ => l0
                | ⟨1, _⟩ => l1
                | ⟨2, _⟩ => l2
                | ⟨3, _⟩ => l3
              ctrFts := BitVec.ofNat 17 s.ctrFts.toNat } : Sig)) = some s
  have l0 := layers 0
  have l1 := layers 1
  have l2 := layers 2
  have l3 := layers 3
  change v3SignHtLayerF h ss d.treeIdx.val 0 (input 0) = some (s.ht 0, root 0) at l0
  change v3SignHtLayerF h ss d.treeIdx.val 1 (root 0) = some (s.ht 1, root 1) at l1
  change v3SignHtLayerF h ss d.treeIdx.val 2 (root 1) = some (s.ht 2, root 2) at l2
  change v3SignHtLayerF h ss d.treeIdx.val 3 (root 2) = some (s.ht 3, root 3) at l3
  rw [l0]
  simp only [Option.bind]
  rw [l1]
  simp only
  rw [l2]
  simp only
  rw [l3]
  simp only
  have hctr : BitVec.ofNat 17 s.ctrFts.toNat = s.ctrFts := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.ctrFts.isLt]
  have htEq : (fun l : Fin 4 => match l with
    | ⟨0, _⟩ => s.ht 0
    | ⟨1, _⟩ => s.ht 1
    | ⟨2, _⟩ => s.ht 2
    | ⟨3, _⟩ => s.ht 3) = s.ht := by
    funext l
    fin_cases l <;> rfl
  change some (⟨s.rand, _, _, _, _, _⟩ : Sig) = some s
  rw [← u, ← rounds6, ← round7, htEq, hctr]

/-- The guard is used as the first chain input, or as the leaf input at its terminal step. -/
def GuardUse (tree : BitVec 64) (ri ow lf step : Nat) (x : Node129) (q : Query) : Prop :=
  q = reqBgsGuard ri ow lf step tree x ∨
    (step = bgsCAt ri (bgsDepth ri) ∧ ∃ child, q = reqBgsLeaf ri ow lf tree x child)

/-- The sibling is used as the first chain input, or directly in the merge at its cap. -/
def EdgeUse (tree : BitVec 64) (ri ow : Nat) (d : Nat) (idx step : Nat)
    (x : Node129) (q : Query) : Prop :=
  q = reqBgsEdge ri ow d idx step tree x ∨
    (step = bgsCAt ri d ∧ ∃ other, q = mergeRequest129 (w0BgsMerge ri ow d (idx / 2)) tree
      (ordered idx x other))

private theorem xor_one_div_two (i : Nat) : (i ^^^ 1) / 2 = i / 2 := by
  by_cases hp : i % 2 = 0
  · rw [sibling_even hp]
    omega
  · rw [sibling_odd (by omega : i % 2 = 1)]
    omega

private theorem ordered_swap (i : Nat) (a b : Node129) :
    ordered i a b = ordered (i ^^^ 1) b a := by
  by_cases hp : i % 2 = 0
  · rw [sibling_even hp, ordered, ordered, if_pos hp, if_neg (by omega)]
  · rw [sibling_odd (by omega : i % 2 = 1), ordered, ordered, if_neg hp, if_pos (by omega)]

theorem bgs_round_guard_use6 (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 7640) (sg : BgsRound6Sig) (child : Node129) :
    ∃ p ∈ bgsRoundChecks6 h sk tree ri ow lf cw sg child,
      GuardUse tree ri.val ow lf (11 - unrankCw6 cw ⟨6, by decide⟩) sg.guard p.1 := by
  let e := unrankCw6 cw ⟨6, by decide⟩
  let req := chainRequest (w0BgsGuard ri.val ow lf) tree
  let start := bgsSkLeafF h sk tree ri.val ow lf
  let honest := chain h req start 0 (11 - e)
  by_cases he : e = 0
  · let p := (reqBgsLeaf ri.val ow lf tree (chain h req sg.guard (11 - e) e) child,
      reqBgsLeaf ri.val ow lf tree (chain h req start 0 11) (bgsNextRootsF h sk tree ri.val lf))
    refine ⟨p, List.mem_cons_self .., Or.inr ⟨?_, child, ?_⟩⟩
    · have cap : bgsCAt ri.val (bgsDepth ri.val) = 11 := by
        rw [bgsDepth_six ri]
        exact bgsCAt_six ri ⟨6, by decide⟩
      change 11 - e = _
      rw [cap]
      rw [he, Nat.sub_zero]
    · dsimp only [p]
      rw [he]
      rfl
  · let p := (req (11 - e) sg.guard, req (11 - e) honest)
    have mem : p ∈ chainChecks h req sg.guard honest (11 - e) e :=
      chainChecks_first h req sg.guard honest (11 - e) e (Nat.pos_of_ne_zero he)
    exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ mem), Or.inl rfl⟩

theorem bgs_round_edge_use6 (h : Hash) (sk : Node) (tree : BitVec 64) (ri : Fin 7) (ow lf : Nat)
    (cw : Fin 7640) (sg : BgsRound6Sig) (child : Node129) (k : Fin 6) :
    let d : Fin 7 := ⟨5 - k.val, by omega⟩
    ∃ p ∈ bgsRoundChecks6 h sk tree ri ow lf cw sg child,
      EdgeUse tree ri.val ow d.val ((lf / 2 ^ k.val) ^^^ 1) (bgsC6 d - unrankCw6 cw d) (sg.edges k) p.1 := by
  let d : Fin 7 := ⟨5 - k.val, by omega⟩
  let c := bgsC6 d
  let e := unrankCw6 cw d
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsOwnerNodeF h sk tree ri.val ow (bgsNextRootsF h sk tree ri.val) (d.val + 1)
  let re := chainRequest (w0BgsEdge ri.val ow d.val sib) tree
  let v := sg.edges k
  let honest := chain h re (raw sib) 0 (c - e)
  let base := unrankCw6 cw ⟨6, by decide⟩
  let leaf := reqBgsLeaf ri.val ow lf tree
    (chain h (chainRequest (w0BgsGuard ri.val ow lf) tree) sg.guard (11 - base) base) child
  let cur := bgsVerifyClimbEdge6F h tree ri ow lf (unrankCw6 cw) sg (loNode129 (h leaf)) k.val
  have add {p : Query × Query} (mem : p ∈ bgsLevelChecks6 h sk tree ri ow lf cw sg cur k) :
      p ∈ bgsRoundChecks6 h sk tree ri ow lf cw sg child :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, mem⟩))
  by_cases he : e = 0
  · let req := mergeRequest129 (w0BgsMerge ri.val ow d.val (i / 2)) tree
    let path := chain h (chainRequest (w0BgsEdge ri.val ow d.val i) tree) cur 0 c
    let path' := chain h (chainRequest (w0BgsEdge ri.val ow d.val i) tree) (raw i) 0 c
    let other := chain h re (raw sib) 0 c
    let p := (req (ordered i path (chain h re v (c - e) e)), req (ordered i path' other))
    refine ⟨p, add (List.mem_cons_self ..), Or.inr ⟨?_, path, ?_⟩⟩
    · change c - e = _
      rw [show bgsCAt ri.val d.val = c from bgsCAt_six ri d]
      rw [he, Nat.sub_zero]
    · dsimp only [p]
      rw [he, chain, ordered_swap, xor_one_div_two]
  · let p := (re (c - e) v, re (c - e) honest)
    have mem : p ∈ chainChecks h re v honest (c - e) e :=
      chainChecks_first h re v honest (c - e) e (Nat.pos_of_ne_zero he)
    exact ⟨p, add (List.mem_cons_of_mem _ (List.mem_append_right _ mem)), Or.inl rfl⟩

theorem bgs_round_guard_use5 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3150) (sg : BgsRound5Sig) (child : Node129) :
    ∃ p ∈ bgsRoundChecks5 h sk tree ow lf cw sg child,
      GuardUse tree 7 ow lf (13 - unrankCw5 cw ⟨5, by decide⟩) sg.guard p.1 := by
  let e := unrankCw5 cw ⟨5, by decide⟩
  let req := chainRequest (w0BgsGuard 7 ow lf) tree
  let start := bgsSkLeafF h sk tree 7 ow lf
  let honest := chain h req start 0 (13 - e)
  by_cases he : e = 0
  · let p := (reqBgsLeaf 7 ow lf tree (chain h req sg.guard (13 - e) e) child,
      reqBgsLeaf 7 ow lf tree (chain h req start 0 13) (bgsNextRootsF h sk tree 7 lf))
    refine ⟨p, List.mem_cons_self .., Or.inr ⟨?_, child, ?_⟩⟩
    · have cap : bgsCAt 7 (bgsDepth 7) = 13 := by
        rw [bgsDepth_five]
        exact bgsCAt_five ⟨5, by decide⟩
      change 13 - e = _
      rw [cap]
      rw [he, Nat.sub_zero]
    · dsimp only [p]
      rw [he]
      rfl
  · let p := (req (13 - e) sg.guard, req (13 - e) honest)
    have mem : p ∈ chainChecks h req sg.guard honest (13 - e) e :=
      chainChecks_first h req sg.guard honest (13 - e) e (Nat.pos_of_ne_zero he)
    exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ mem), Or.inl rfl⟩

theorem bgs_round_edge_use5 (h : Hash) (sk : Node) (tree : BitVec 64) (ow lf : Nat)
    (cw : Fin 3150) (sg : BgsRound5Sig) (child : Node129) (k : Fin 5) :
    let d : Fin 6 := ⟨4 - k.val, by omega⟩
    ∃ p ∈ bgsRoundChecks5 h sk tree ow lf cw sg child,
      EdgeUse tree 7 ow d.val ((lf / 2 ^ k.val) ^^^ 1) (bgsC5 d - unrankCw5 cw d) (sg.edges k) p.1 := by
  let d : Fin 6 := ⟨4 - k.val, by omega⟩
  let c := bgsC5 d
  let e := unrankCw5 cw d
  let i := lf / 2 ^ k.val
  let sib := i ^^^ 1
  let raw := bgsOwnerNodeF h sk tree 7 ow (bgsNextRootsF h sk tree 7) (d.val + 1)
  let re := chainRequest (w0BgsEdge 7 ow d.val sib) tree
  let v := sg.edges k
  let honest := chain h re (raw sib) 0 (c - e)
  let base := unrankCw5 cw ⟨5, by decide⟩
  let leaf := reqBgsLeaf 7 ow lf tree
    (chain h (chainRequest (w0BgsGuard 7 ow lf) tree) sg.guard (13 - base) base) child
  let cur := bgsVerifyClimbEdge5F h tree ow lf (unrankCw5 cw) sg (loNode129 (h leaf)) k.val
  have add {p : Query × Query} (mem : p ∈ bgsLevelChecks5 h sk tree ow lf cw sg cur k) :
      p ∈ bgsRoundChecks5 h sk tree ow lf cw sg child :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, mem⟩))
  by_cases he : e = 0
  · let req := mergeRequest129 (w0BgsMerge 7 ow d.val (i / 2)) tree
    let path := chain h (chainRequest (w0BgsEdge 7 ow d.val i) tree) cur 0 c
    let path' := chain h (chainRequest (w0BgsEdge 7 ow d.val i) tree) (raw i) 0 c
    let other := chain h re (raw sib) 0 c
    let p := (req (ordered i path (chain h re v (c - e) e)), req (ordered i path' other))
    refine ⟨p, add (List.mem_cons_self ..), Or.inr ⟨?_, path, ?_⟩⟩
    · change c - e = _
      rw [show bgsCAt 7 d.val = c from bgsCAt_five d]
      rw [he, Nat.sub_zero]
    · dsimp only [p]
      rw [he, chain, ordered_swap, xor_one_div_two]
  · let p := (re (c - e) v, re (c - e) honest)
    have mem : p ∈ chainChecks h re v honest (c - e) e :=
      chainChecks_first h re v honest (c - e) e (Nat.pos_of_ne_zero he)
    exact ⟨p, add (List.mem_cons_of_mem _ (List.mem_append_right _ mem)), Or.inl rfl⟩

theorem wots_chain_use (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim : BitVec 256) (c : Fin (htL l))
    (short : let dig := wotsDigestNode h l (htLeafIdx t l) s.ctr.toNat (htTreeAddr t l) claim
      extractDigitC l dig.1 dig.2 c < htW l - 1) :
    let lf := htLeafIdx t l
    let tree := htTreeAddr t l
    let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
    let step := extractDigitC l dig.1 dig.2 c
    ∃ p ∈ htLayerChecks h sk t l s claim,
      p.1 = reqWotsStep l.val lf c.val step tree (s.wots c) := by
  let lf := htLeafIdx t l
  let tree := htTreeAddr t l
  let dig := wotsDigestNode h l lf s.ctr.toNat tree claim
  let step := extractDigitC l dig.1 dig.2 c
  let req := chainRequest (w0WotsStep l.val lf c.val) tree
  let canon := chainNode h sk l lf tree c step
  have hs : 0 < htW l - 1 - step := Nat.sub_pos_of_lt short
  have mem := chainChecks_first h req (s.wots c) canon step (htW l - 1 - step) hs
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, mem⟩)), rfl⟩

def SameOwner (cand src : HMsgDecoded) (ri : Fin 8) : Prop :=
  src.treeIdx = cand.treeIdx ∧ bgsOwnerOf src ri = bgsOwnerOf cand ri

def GuardExposure6 (hist : List HMsgDecoded) (cand : HMsgDecoded) (ri : Fin 7) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src ⟨ri.val, by omega⟩ ∧ src.leaves6 ri = cand.leaves6 ri ∧
    11 - unrankCw6 (src.cws6 ri) 6 ≤ step

def GuardExposure5 (hist : List HMsgDecoded) (cand : HMsgDecoded) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src 7 ∧ src.leaf7 = cand.leaf7 ∧ 13 - unrankCw5 src.cw7 5 ≤ step

def EdgeExposure6 (hist : List HMsgDecoded) (cand : HMsgDecoded) (ri : Fin 7)
    (d : Fin 7) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src ⟨ri.val, by omega⟩ ∧
    let shift := 2 ^ (5 - d.val)
    (src.leaves6 ri).val / shift = (cand.leaves6 ri).val / shift ∧
      bgsC6 d - unrankCw6 (src.cws6 ri) d ≤ step ∨
    (src.leaves6 ri).val / shift = ((cand.leaves6 ri).val / shift) ^^^ 1

def EdgeExposure5 (hist : List HMsgDecoded) (cand : HMsgDecoded) (d : Fin 6) (step : Nat) : Prop :=
  ∃ src ∈ hist, SameOwner cand src 7 ∧
    let shift := 2 ^ (4 - d.val)
    src.leaf7.val / shift = cand.leaf7.val / shift ∧ bgsC5 d - unrankCw5 src.cw7 d ≤ step ∨
    src.leaf7.val / shift = (cand.leaf7.val / shift) ^^^ 1

structure BgsExposureAudit (h : Hash) (sk : Node) (hist : List HMsgDecoded)
    (cand : HMsgDecoded) (s : Sig) : Prop where
  guard6 : ∀ (ri : Fin 7) (p : Query × Query), p ∈ bgsChecks h sk cand s.uPath s.bgs6 s.bgs7 →
    let step := 11 - unrankCw6 (cand.cws6 ri) 6
    GuardUse (bgsTree cand) ri.val (roundOwner cand ri) (cand.leaves6 ri).val step (s.bgs6 ri).guard p.1 →
      GuardExposure6 hist cand ri step
  edge6 : ∀ (ri : Fin 7) (k : Fin 6) (p : Query × Query), p ∈ bgsChecks h sk cand s.uPath s.bgs6 s.bgs7 →
    let d : Fin 7 := ⟨5 - k.val, by omega⟩
    let step := bgsC6 d - unrankCw6 (cand.cws6 ri) d
    EdgeUse (bgsTree cand) ri.val (roundOwner cand ri) d.val
        (((cand.leaves6 ri).val / 2 ^ k.val) ^^^ 1) step ((s.bgs6 ri).edges k) p.1 →
      EdgeExposure6 hist cand ri d step
  guard5 : ∀ (p : Query × Query), p ∈ bgsChecks h sk cand s.uPath s.bgs6 s.bgs7 →
    let step := 13 - unrankCw5 cand.cw7 5
    GuardUse (bgsTree cand) 7 (cand.leaves6 6).val cand.leaf7.val step s.bgs7.guard p.1 →
      GuardExposure5 hist cand step
  edge5 : ∀ (k : Fin 5) (p : Query × Query), p ∈ bgsChecks h sk cand s.uPath s.bgs6 s.bgs7 →
    let d : Fin 6 := ⟨4 - k.val, by omega⟩
    let step := bgsC5 d - unrankCw5 cand.cw7 d
    EdgeUse (bgsTree cand) 7 (cand.leaves6 6).val d.val
        ((cand.leaf7.val / 2 ^ k.val) ^^^ 1) step (s.bgs7.edges k) p.1 →
      EdgeExposure5 hist cand d step

theorem bgs_covered_of_exposures (h : Hash) (sk : Node) (hist : List HMsgDecoded)
    (cand : HMsgDecoded) (s : Sig) (audit : BgsExposureAudit h sk hist cand s) :
    bgsCovered hist cand := by
  constructor
  · intro ri j
    let r := s.bgs6 ri
    let child := bgsVerifyRoundsF h cand s.bgs6 s.bgs7 (7 - ri.val)
    have extend {p : Query × Query}
        (mem : p ∈ bgsRoundChecks6 h sk (bgsTree cand) ri (roundOwner cand ri)
          (cand.leaves6 ri).val (cand.cws6 ri) r child) :
        p ∈ bgsChecks h sk cand s.uPath s.bgs6 s.bgs7 :=
      List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨ri, List.mem_finRange ri, mem⟩))
    have cert (src : HMsgDecoded) (hs : src ∈ hist) (ho : SameOwner cand src ⟨ri.val, by omega⟩)
        (hc : bgsCoord6CoveredBy (cand.leaves6 ri) (cand.cws6 ri) j (src.leaves6 ri) (src.cws6 ri)) :
        ∃ p ∈ (hist.filter (fun d => decide (d.treeIdx = cand.treeIdx ∧
            bgsOwnerOf d ⟨ri.val, by omega⟩ = bgsOwnerOf cand ⟨ri.val, by omega⟩))).map
            (fun d => (d.leaves6 ri, d.cws6 ri)),
          bgsCoord6CoveredBy (cand.leaves6 ri) (cand.cws6 ri) j p.1 p.2 := by
      exact ⟨_, List.mem_map.mpr ⟨src, List.mem_filter.mpr ⟨hs, decide_eq_true ho⟩, rfl⟩, hc⟩
    by_cases hj : j.val = 6
    · have eq : j = 6 := Fin.ext hj
      obtain ⟨p, hp, read⟩ := bgs_round_guard_use6 h sk (bgsTree cand) ri (roundOwner cand ri)
        (cand.leaves6 ri).val (cand.cws6 ri) r child
      obtain ⟨src, hs, ho, lf, le⟩ := audit.guard6 ri p (extend hp) read
      apply cert src hs ho
      have hc : unrankCw6 (cand.cws6 ri) 6 ≤ 11 := unrankCw6_bounds _ _
      have hl : unrankCw6 (cand.cws6 ri) j ≤ unrankCw6 (src.cws6 ri) j := by rw [eq]; omega
      simpa only [bgsCoord6CoveredBy, hj, if_true] using And.intro lf hl
    · let k : Fin 6 := ⟨5 - j.val, by omega⟩
      have eq : (⟨5 - k.val, by omega⟩ : Fin 7) = j := Fin.ext (by dsimp [k]; omega)
      obtain ⟨p, hp, read⟩ := bgs_round_edge_use6 h sk (bgsTree cand) ri (roundOwner cand ri)
        (cand.leaves6 ri).val (cand.cws6 ri) r child k
      have exp := audit.edge6 ri k p (extend hp) read
      rw [eq] at exp
      obtain ⟨src, hs, ho, edge⟩ := exp
      apply cert src hs ho
      simp only [bgsCoord6CoveredBy, hj, if_false]
      rcases edge with ⟨same, le⟩ | sib
      · have cap := unrankCw6_bounds (cand.cws6 ri) j
        exact Or.inl ⟨same, by omega⟩
      · exact Or.inr sib
  · intro j
    let child := bgsVerifyRoundsF h cand s.bgs6 s.bgs7 0
    have extend {p : Query × Query}
        (mem : p ∈ bgsRoundChecks5 h sk (bgsTree cand) (cand.leaves6 6).val
          cand.leaf7.val cand.cw7 s.bgs7 child) :
        p ∈ bgsChecks h sk cand s.uPath s.bgs6 s.bgs7 :=
      List.mem_append_right _ (List.mem_append_left _ mem)
    have cert (src : HMsgDecoded) (hs : src ∈ hist) (ho : SameOwner cand src 7)
        (hc : bgsCoord5CoveredBy cand.leaf7 cand.cw7 j src.leaf7 src.cw7) :
        ∃ p ∈ (hist.filter (fun d => decide (d.treeIdx = cand.treeIdx ∧
            bgsOwnerOf d 7 = bgsOwnerOf cand 7))).map (fun d => (d.leaf7, d.cw7)),
          bgsCoord5CoveredBy cand.leaf7 cand.cw7 j p.1 p.2 := by
      exact ⟨_, List.mem_map.mpr ⟨src, List.mem_filter.mpr ⟨hs, decide_eq_true ho⟩, rfl⟩, hc⟩
    by_cases hj : j.val = 5
    · have eq : j = 5 := Fin.ext hj
      obtain ⟨p, hp, read⟩ := bgs_round_guard_use5 h sk (bgsTree cand) (cand.leaves6 6).val
        cand.leaf7.val cand.cw7 s.bgs7 child
      obtain ⟨src, hs, ho, lf, le⟩ := audit.guard5 p (extend hp) read
      apply cert src hs ho
      have hc : unrankCw5 cand.cw7 5 ≤ 13 := unrankCw5_bounds _ _
      have hl : unrankCw5 cand.cw7 j ≤ unrankCw5 src.cw7 j := by rw [eq]; omega
      simpa only [bgsCoord5CoveredBy, hj, if_true] using And.intro lf hl
    · let k : Fin 5 := ⟨4 - j.val, by omega⟩
      have eq : (⟨4 - k.val, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp [k]; omega)
      obtain ⟨p, hp, read⟩ := bgs_round_edge_use5 h sk (bgsTree cand) (cand.leaves6 6).val
        cand.leaf7.val cand.cw7 s.bgs7 child k
      have exp := audit.edge5 k p (extend hp) read
      rw [eq] at exp
      obtain ⟨src, hs, ho, edge⟩ := exp
      apply cert src hs ho
      simp only [bgsCoord5CoveredBy, hj, if_false]
      rcases edge with ⟨same, le⟩ | sib
      · have cap := unrankCw5_bounds cand.cw7 j
        exact Or.inl ⟨same, by omega⟩
      · exact Or.inr sib

end ShrincsGolfCandidate.R2a.Extraction
