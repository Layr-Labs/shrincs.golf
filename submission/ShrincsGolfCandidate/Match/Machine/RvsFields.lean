-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Machine.SignTop
import ShrincsGolfCandidate.Match.Bind2Wire

/-!
# Signature field assembly (`RvsFields.lean`)

Assembles `Encodable (mkSig r gd.pos f os)`, the Merkle range bound on
`sentNodes f os`, and `PackMem s (mkSig r gd.pos f os) (sentNodes f os)`
from `Limits`, `FtsInMem`, `LayerInMem`, salt, and top-carry facts.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

private theorem getD_in {P : Node → Prop} (h0 : P 0) {L : List Node}
    (hL : ∀ x ∈ L, P x) (i : Nat) : P (L.getD i 0) := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hL _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0

private theorem block_getD {α : Type} (z : α) (E : List α) (c : Nat → List α)
    (off len : Nat → Nat) (h0 : E.length = off 0)
    (hs : ∀ l < 4, off (l + 1) = off l + len l) (hc : ∀ l < 4, (c l).length = len l)
    {l : Nat} (hl : l < 4) {j : Nat} (hj : j < len l) :
    (E ++ c 0 ++ c 1 ++ c 2 ++ c 3).getD (off l + j) z = (c l).getD j z := by
  have s0 := hs 0 (by decide); have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide); have s3 := hs 3 (by decide)
  have c0 := hc 0 (by decide); have c1 := hc 1 (by decide)
  have c2 := hc 2 (by decide); have c3 := hc 3 (by decide)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  have right {A B : List α} {n j : Nat} (hA : A.length = n) :
      (A ++ B).getD (n + j) z = B.getD j z := by
    rw [List.getD_append_right _ _ _ _ (by omega), hA, Nat.add_sub_cancel_left]
  interval_cases l
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, right h0,
      List.getD_append _ _ _ _ (by omega)]
  · rw [List.append_assoc, List.append_assoc,
      right (n := off 1) (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by omega)]
  · rw [List.append_assoc,
      right (n := off 2) (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ (by omega)]
  · rw [right (n := off 3) (by simp only [List.length_append]; omega)]

private def blk (os : Nat → LayerOut) (l : Nat) : List Node :=
  if l = 3 then ((os 3).path.drop 1).dropLast else (os l).path.drop 1

private theorem sent_eq (f : FtsOut) (os : Nat → LayerOut) :
    sentNodes f os = f.path ++ blk os 0 ++ blk os 1 ++ blk os 2 ++ blk os 3 := rfl

private theorem laySlot_four (p : HTPos) : laySlot p 4 = N_MERKLE := by
  rw [← Bind2.slotBits_length p]
  simp only [slotBits, List.length_append, List.length_map, List.length_range, List.length_flatMap,
    laySlot, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

private theorem blk_len {gd : GoodDigest} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {l : Nat} (hl : l < 4) : (blk os l).length = layLen gd.pos l := by
  have e := lim.lengths l hl
  unfold blk layLen
  split_ifs with h3
  · subst h3; rw [List.length_dropLast, List.length_drop, e]
  · rw [List.length_drop, e]; omega

private theorem blk_getD {gd : GoodDigest} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) :
    (blk os l).getD j 0 = (os l).path.getD (j + 1) 0 := by
  have e := blk_len lim hl
  have e2 : (blk os l).getD j 0 = ((os l).path.drop 1).getD j 0 := by
    unfold blk at e ⊢
    split_ifs at e ⊢ with h3
    · subst h3
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast, List.getD_eq_getElem]
    · rfl
  rw [e2]
  simp [List.getD_eq_getElem?_getD]

private theorem sent_lay {gd : GoodDigest} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) :
    (sentNodes f os).getD (laySlot gd.pos l + j) 0 = (os l).path.getD (j + 1) 0 := by
  rw [sent_eq, block_getD 0 _ (blk os) (laySlot gd.pos) (layLen gd.pos) lim.path.1
    (fun _ _ => rfl) (fun l hl => blk_len lim hl) hl hj, blk_getD lim hl hj]

private theorem sent_fts {gd : GoodDigest} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) {j : Nat} (hj : j < gd.pos.uLog) :
    (sentNodes f os).getD j 0 = f.path.getD j 0 := by
  rw [sent_eq]; simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [lim.path.1]; exact hj)

private theorem sig_edge {gd : GoodDigest} {f : FtsOut} {os : Nat → LayerOut}
    (r : MRVal) (lim : Limits gd f os) {i : Nat} (hi : i < 46) :
    (mkSig r gd.pos f os).chainLike (1 + i) = f.edges.getD i 0 := by
  have hn : i < N_CHAINS := hi.trans (by decide)
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [Nat.add_sub_cancel_left]
  simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [lim.edges.1]; exact hi)

private theorem sig_chain {gd : GoodDigest} {f : FtsOut} {os : Nat → LayerOut}
    (r : MRVal) (lim : Limits gd f os) {l : Nat} (hl : l < 4) {c : Nat} (hc : c < htL l) :
    (mkSig r gd.pos f os).chainLike (1 + htChainOff l + c) = (os l).chains.getD c 0 := by
  have hoff : ∀ l < 4, htChainOff l + htL l ≤ N_CHAINS := by decide
  have hn : htChainOff l + c < N_CHAINS := lt_of_lt_of_le (Nat.add_lt_add_left hc _) (hoff l hl)
  have e := block_getD 0 f.edges (fun l => (os l).chains) htChainOff htL lim.edges.1
    (fun _ _ => rfl) (fun l hl => (lim.chains l hl).1) hl hc
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [show 1 + htChainOff l + c - 1 = htChainOff l + c by omega]
  exact e

private theorem sent_in {gd : GoodDigest} {f : FtsOut} {os : Nat → LayerOut}
    (lim : Limits gd f os) : ∀ x ∈ sentNodes f os, InMerkle x := by
  intro x hx
  have hb : ∀ l < 4, ∀ x ∈ blk os l, InMerkle x := fun l hl x hx => by
    unfold blk at hx
    split_ifs at hx with h3
    · exact lim.values 3 (by decide) x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
    · exact lim.values l hl x (List.mem_of_mem_drop hx)
  rw [sent_eq] at hx
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  exacts [lim.path.2 x hx, hb 0 (by decide) x hx, hb 1 (by decide) x hx,
    hb 2 (by decide) x hx, hb 3 (by decide) x hx]

private theorem auth0_rem {l : Nat} (hl : l < 4) {x : Node} (hx : InMerkle x) :
    (auth0Strip l x).1 < htAuth0HiRadix l * 2 ^ AUTH0_LO := by
  have h : ∀ l < 4, MERKLE_RADIX ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ AUTH0_LO) := by
    intro l hl; interval_cases l <;> decide
  unfold auth0Strip
  dsimp only
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx (h l hl))

private theorem sig_encodable {gd : GoodDigest} {f : FtsOut} {os : Nat → LayerOut} {r : MRVal}
    (lim : Limits gd f os) (hr : r.toNat < SALT_P) : Encodable (mkSig r gd.pos f os) := by
  have hT : InMerkle ((os 3).path.getLastD 0) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD]
    exact getD_in (by decide) (lim.values 3 (by decide)) _
  refine ⟨fun l => ?_, fun t => ?_, authTopStripR5_rem hT, fun l => ?_, lim.guard, fun i => ?_,
    fun j => ?_, hr⟩
  · change (os l.val).ctr < htMaxCtr l.val
    rw [lim.ctr l.val l.isLt]
    exact Nat.one_pos
  · change (if t.val < 4 then (os t.val).nonce else f.nonce) < mNonce t.val
    split_ifs with ht
    · exact lim.nonces t.val ht
    · rw [show t.val = 4 by omega]; exact lim.nonce
  · exact auth0_rem l.isLt (getD_in (by decide) (lim.values l.val l.isLt) 0)
  · refine getD_in (by decide : InChain 0) (fun x hx => ?_) _
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    exacts [lim.edges.2 x hx, (lim.chains 0 (by decide)).2 x hx, (lim.chains 1 (by decide)).2 x hx,
      (lim.chains 2 (by decide)).2 x hx, (lim.chains 3 (by decide)).2 x hx]
  · exact Bind2.highOf_lt gd.pos (sentNodes f os) j (getD_in (by decide) (sent_in lim) _)

private theorem chain_cases {i : Nat} (hi : i < 132) :
    i < 46 ∨ ∃ l < 4, ∃ c < htL l, i = htChainOff l + c := by
  by_cases h0 : i < 46
  · exact Or.inl h0
  refine Or.inr ?_
  by_cases h1 : i < 67
  · exact ⟨0, by decide, i - 46, by change _ < 21; omega, by change i = 46 + _; omega⟩
  by_cases h2 : i < 89
  · exact ⟨1, by decide, i - 67, by change _ < 22; omega, by change i = 67 + _; omega⟩
  by_cases h3 : i < 110
  · exact ⟨2, by decide, i - 89, by change _ < 21; omega, by change i = 89 + _; omega⟩
  · exact ⟨3, by decide, i - 110, by change _ < 22; omega, by change i = 110 + _; omega⟩

private theorem node_cases (p : HTPos) {j : Nat} (hj : j < 36) :
    j < p.uLog ∨ ∃ l < 4, ∃ i < layLen p l, j = laySlot p l + i := by
  have h4 : laySlot p 4 = 36 := laySlot_four p
  by_cases h0 : j < laySlot p 0
  · exact Or.inl h0
  refine Or.inr ?_
  simp only [laySlot] at h4 h0
  by_cases h1 : j < laySlot p 1
  · exact ⟨0, by decide, j - laySlot p 0, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩
  by_cases h2 : j < laySlot p 2
  · exact ⟨1, by decide, j - laySlot p 1, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩
  by_cases h3 : j < laySlot p 3
  · exact ⟨2, by decide, j - laySlot p 2, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩
  · exact ⟨3, by decide, j - laySlot p 3, by simp only [laySlot] at *; omega,
      by simp only [laySlot] at *; omega⟩

private theorem sig_packMem {gd : GoodDigest} {f : FtsOut} {os : Nat → LayerOut} {r : MRVal}
    {s : MachineState} (lim : Limits gd f os) (hf : FtsInMem s gd f)
    (hl : ∀ l < 4, LayerInMem s gd.pos l (os l))
    (hr0 : s.getMem ADDR_R97 = r.extractLsb' 0 64)
    (hr1 : s.getMem (ADDR_R97 + 8) = (r.extractLsb' 64 SALT_HI).setWidth 64)
    (htop : W2At s ADDR_CARRY (authTopStrip ((os 3).path.getLastD 0)).1) :
    PackMem s (mkSig r gd.pos f os) (sentNodes f os) where
  r0 := hr0
  r1 := hr1
  ctr l h := by rw [dif_pos h]; exact (hl l h).ctr
  top := htop
  carried l h := by unfold ParsedSig.carried; rw [dif_pos h]; exact (hl l h).rem
  chains i hi := by
    cases i with
    | zero => exact hf.guard
    | succ i =>
      rw [Nat.add_comm i 1]
      rcases chain_cases (by omega : i < 132) with h | ⟨l, hl', c, hc, h⟩
      · rw [sig_edge r lim h]; exact hf.edges i h
      · rw [h, ← Nat.add_assoc, sig_chain r lim hl' hc]; exact (hl l hl').chains c hc
  nonce t ht := by
    have e : (mkSig r gd.pos f os).non t = if t < 4 then (os t).nonce else f.nonce := by
      unfold ParsedSig.non; rw [dif_pos ht]; rfl
    rw [e]; split_ifs with h
    · exact (hl t h).nonce
    · rw [show t = 4 by omega]; exact hf.nonce
  nodes j hj := by
    rcases node_cases gd.pos hj with h | ⟨l, hl', i, hi, h⟩
    · rw [sent_fts lim h]; exact hf.path j h
    · rw [h, sent_lay lim hl' hi]; exact (hl l hl').path i (by unfold layLen at hi; omega)

theorem fields : FieldsSpec := fun lim hr hf hl hr0 hr1 htop =>
  ⟨sig_encodable lim hr, sent_in lim, sig_packMem lim hf hl hr0 hr1 htop⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
